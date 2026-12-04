import OMAReductions.R_oeis_a247975_R1

/-!
Finite divisibility certificates through index 800.
Reduction by @goldjoshua81-dev, open-math-agents, Apache-2.0.
Witness primes were computed independently.
-/

namespace PrimeDiv800

open OMA.S_oeis_a247975

private def Rough (ps : List ℕ) (m : ℕ) : Prop :=
  ∀ p ∈ ps, ¬ p ∣ m

private noncomputable def roughSet
    (ps : List ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 x).filter (Rough ps)

private theorem mem_roughSet
    {ps : List ℕ} {x m : ℕ} :
    m ∈ roughSet ps x ↔
      1 ≤ m ∧ m ≤ x ∧ Rough ps m := by
  classical
  simp [roughSet, and_assoc]

private theorem rough_cons
    (p : ℕ) (ps : List ℕ) (m : ℕ) :
    Rough (p :: ps) m ↔ ¬ p ∣ m ∧ Rough ps m := by
  simp [Rough]

private def Good (ps : List ℕ) : Prop :=
  ps.Pairwise (fun p q => q < p) ∧
  (∀ p ∈ ps, p.Prime) ∧
  (∀ p ∈ ps, ∀ q : ℕ, q.Prime → q ≤ p → q ∈ ps)

private theorem goodTail
    {p : ℕ} {ps : List ℕ}
    (h : Good (p :: ps)) : Good ps := by
  have hs := List.pairwise_cons.mp h.1
  refine ⟨hs.2, ?_, ?_⟩
  · intro q hq
    exact h.2.1 q (by simp [hq])
  · intro v hv q hq hqv
    have hm := h.2.2 v (by simp [hv]) q hq hqv
    rcases List.mem_cons.mp hm with heq | hmem
    · subst q
      exact False.elim ((not_le_of_gt (hs.1 v hv)) hqv)
    · exact hmem

private theorem rough_mul
    {p m : ℕ} {ps : List ℕ}
    (hp : p.Prime)
    (hs : ∀ q ∈ ps, q.Prime ∧ q ≠ p) :
    Rough ps (p * m) ↔ Rough ps m := by
  constructor
  · intro h q hq hd
    exact h q hq ((hs q hq).1.dvd_mul.mpr (Or.inr hd))
  · intro h q hq hd
    rcases (hs q hq).1.dvd_mul.mp hd with hd | hd
    · exact (hs q hq).2
        ((Nat.prime_dvd_prime_iff_eq (hs q hq).1 hp).mp hd)
    · exact h q hq hd

private theorem rough_step
    (p : ℕ) (ps : List ℕ) (x : ℕ)
    (hp : p.Prime)
    (hs : ∀ q ∈ ps, q.Prime ∧ q ≠ p) :
    (roughSet (p :: ps) x).card =
      (roughSet ps x).card -
        (roughSet ps (x / p)).card := by
  classical
  let s := roughSet ps x
  let t := s.filter (fun m => p ∣ m)
  have ht : t ⊆ s := by
    intro m hm
    exact (Finset.mem_filter.mp hm).1
  have heq : roughSet (p :: ps) x = s \ t := by
    ext m
    simp only [Finset.mem_sdiff, t, Finset.mem_filter,
      s, mem_roughSet, rough_cons]
    tauto
  have hc : (roughSet ps (x / p)).card = t.card := by
    apply Finset.card_bij (fun m _ => p * m)
    · intro m hm
      obtain ⟨hm1, hm2, hm3⟩ := mem_roughSet.mp hm
      change p * m ∈ (roughSet ps x).filter (fun y => p ∣ y)
      apply Finset.mem_filter.mpr
      refine ⟨mem_roughSet.mpr ⟨?_, ?_,
        (rough_mul hp hs).mpr hm3⟩, dvd_mul_right p m⟩
      · exact Nat.mul_pos hp.pos (by omega)
      · have hh := (Nat.le_div_iff_mul_le hp.pos).mp hm2
        simpa [Nat.mul_comm] using hh
    · intro a ha b hb hab
      exact Nat.eq_of_mul_eq_mul_left hp.pos hab
    · intro b hb
      change b ∈ (roughSet ps x).filter (fun y => p ∣ y) at hb
      obtain ⟨hb0, hd⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb1, hb2, hb3⟩ := mem_roughSet.mp hb0
      obtain ⟨m, rfl⟩ := hd
      refine ⟨m, mem_roughSet.mpr ⟨?_, ?_,
        (rough_mul hp hs).mp hb3⟩, rfl⟩
      · by_contra h
        have hm : m = 0 := by omega
        simp [hm] at hb1
      · apply (Nat.le_div_iff_mul_le hp.pos).mpr
        simpa [Nat.mul_comm] using hb2
  rw [heq, Finset.card_sdiff_of_subset ht, hc]

private def advance (p : ℕ) (f : ℕ → ℕ) (x v : ℕ) :=
  if x = 0 then 0 else if x ≤ p then 1 else v - f (x / p)

private def step (p : ℕ) (f : ℕ → ℕ) (x : ℕ) := advance p f x (f x)

private def phi : List ℕ → (ℕ → ℕ)
  | [] => id
  | p :: ps => step p (phi ps)

private theorem phi_correct
    (ps : List ℕ) (x : ℕ)
    (hg : Good ps) :
    phi ps x = (roughSet ps x).card := by
  classical
  induction ps generalizing x with
  | nil =>
      have ht : ∀ n, Rough [] n := by simp [Rough]
      simp [phi, roughSet, ht, Nat.card_Icc]
  | cons p ps ih =>
      have hp : p.Prime := hg.2.1 p (by simp)
      have htail := goodTail hg
      have hsmall : ∀ q ∈ ps, q.Prime ∧ q ≠ p := by
        intro q hq
        exact ⟨htail.2.1 q hq,
          ne_of_lt ((List.pairwise_cons.mp hg.1).1 q hq)⟩
      by_cases hx : x = 0
      · subst x
        simp [phi, step, advance, roughSet]
      by_cases hxp : x ≤ p
      · have hs : roughSet (p :: ps) x = {1} := by
          ext m
          rw [mem_roughSet, Finset.mem_singleton]
          constructor
          · rintro ⟨hm1, hm2, hmr⟩
            by_contra hne
            obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hne
            have hqm := Nat.le_of_dvd (by omega : 0 < m) hd
            exact hmr q
              (hg.2.2 p (by simp) q hq (by omega)) hd
          · intro hm
            subst m
            refine ⟨by decide, by omega, ?_⟩
            intro q hq
            exact (hg.2.1 q hq).not_dvd_one
        simp [phi, step, advance, hx, hxp, hs]
      · rw [phi, step, advance, if_neg hx, if_neg hxp,
          ih x htail, ih (x / p) htail]
        exact (rough_step p ps x hp hsmall).symm

private def smallPs : List ℕ :=
  ((List.range 3181).filter
    (fun p => decide (Nat.Prime p))).reverse

private theorem small_mem (p : ℕ) :
    p ∈ smallPs ↔ p.Prime ∧ p ≤ 3180 := by
  simp only [smallPs, List.mem_reverse, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  grind

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem smallGood : Good smallPs := by
  refine ⟨?_, ?_, ?_⟩
  · exact List.pairwise_reverse.mpr (List.pairwise_lt_range.filter _)
  · intro p hp
    exact (small_mem p).mp hp |>.1
  · intro p hp q hq hqp
    exact (small_mem q).mpr
      ⟨hq, hqp.trans ((small_mem p).mp hp).2⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem small_length :
    smallPs.length = Nat.count Nat.Prime 3181 := by
  simp [smallPs, Nat.count, List.countP_eq_length_filter]

private theorem rough_large_iff
    {t : ℕ} (ht1 : 2 ≤ t)
    (ht2 : t < 10118761) :
    Rough smallPs t ↔ t.Prime ∧ 3181 ≤ t := by
  constructor
  · intro h
    have hp : t.Prime := by
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self
        (by omega : 0 < t) hnp
      have hle : t.minFac ≤ 3180 := by
        by_contra hh
        have hb : 3181 ≤ t.minFac := by omega
        have hm := Nat.mul_le_mul hb hb
        rw [pow_two] at hsq
        omega
      exact h t.minFac
        ((small_mem _).mpr
          ⟨Nat.minFac_prime (by omega), hle⟩)
        (Nat.minFac_dvd t)
    refine ⟨hp, ?_⟩
    by_contra hh
    exact h t ((small_mem t).mpr ⟨hp, by omega⟩) (dvd_refl t)
  · rintro ⟨hp, ht⟩ q hq hd
    obtain ⟨hqp, hql⟩ := (small_mem q).mp hq
    have heq := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hd
    omega

private def fastCount (x : ℕ) : ℕ :=
  if x ≤ 3181 then Nat.count Nat.Prime x
  else phi smallPs (x - 1) + smallPs.length - 1

private theorem fastCount_correct
    (x : ℕ) (hx : x ≤ 10118761) :
    fastCount x = Nat.count Nat.Prime x := by
  classical
  by_cases h : x ≤ 3181
  · simp [fastCount, h]
  let sm := (Finset.range 3181).filter Nat.Prime
  let big := (Finset.range x).filter
    (fun t => t.Prime ∧ 3181 ≤ t)
  have hr : roughSet smallPs (x - 1) = insert 1 big := by
    ext t
    rw [mem_roughSet, Finset.mem_insert]
    simp only [big, Finset.mem_filter, Finset.mem_range]
    by_cases ht : t = 1
    · subst t
      have hrough : Rough smallPs 1 := by
        intro p hp
        exact ((small_mem p).mp hp).1.not_dvd_one
      simp [hrough, show 1 ≤ x - 1 by omega]
    · simp only [ht, false_or]
      constructor
      · rintro ⟨ht1, ht2, ht3⟩
        have hlarge :=
          (rough_large_iff (by omega : 2 ≤ t)
            (by omega : t < 10118761)).mp ht3
        exact ⟨by omega, hlarge⟩
      · rintro ⟨htx, hp, hlarge⟩
        exact ⟨by omega, by omega,
          (rough_large_iff (by omega : 2 ≤ t)
            (by omega : t < 10118761)).mpr ⟨hp, hlarge⟩⟩
  have hn : 1 ∉ big := by simp [big]
  have hu : (Finset.range x).filter Nat.Prime = sm ∪ big := by
    ext t
    simp only [sm, big, Finset.mem_union, Finset.mem_filter,
      Finset.mem_range]
    by_cases hp : t.Prime <;> simp [hp]; omega
  have hd : Disjoint sm big := by
    rw [Finset.disjoint_left]
    intro t ht hb
    simp only [sm, Finset.mem_filter, Finset.mem_range] at ht
    simp only [big, Finset.mem_filter, Finset.mem_range] at hb
    omega
  have hsm : smallPs.length = sm.card := by
    rw [small_length, Nat.count_eq_card_filter_range]
  rw [fastCount, if_neg h, phi_correct _ _ smallGood, hr,
    Finset.card_insert_of_notMem hn, hsm,
    Nat.count_eq_card_filter_range, hu,
    Finset.card_union_of_disjoint hd]
  omega

private def row0 : ℕ → ℕ := id
private def row1 := step 2 row0
private def row2 := step 3 row1
private def row3 := step 5 row2
private def row4 := step 7 row3
private def row5 := step 11 row4
private def row6 := step 13 row5
private def row7 := step 17 row6
private def row8 := step 19 row7
private def row9 := step 23 row8
private def row10 := step 29 row9
private def row11 := step 31 row10
private def row12 := step 37 row11
private def row13 := step 41 row12
private def row14 := step 43 row13
private def row15 := step 47 row14
private def row16 := step 53 row15
private def row17 := step 59 row16
private def row18 := step 61 row17
private def row19 := step 67 row18
private def row20 := step 71 row19
private def row21 := step 73 row20
private def row22 := step 79 row21
private def row23 := step 83 row22
private def row24 := step 89 row23
private def row25 := step 97 row24
private def row26 := step 101 row25
private def row27 := step 103 row26
private def row28 := step 107 row27
private def row29 := step 109 row28
private def row30 := step 113 row29
private def row31 := step 127 row30
private def row32 := step 131 row31
private def row33 := step 137 row32
private def row34 := step 139 row33
private def row35 := step 149 row34
private def row36 := step 151 row35
private def row37 := step 157 row36
private def row38 := step 163 row37
private def row39 := step 167 row38
private def row40 := step 173 row39
private def row41 := step 179 row40
private def row42 := step 181 row41
private def row43 := step 191 row42
private def row44 := step 193 row43
private def row45 := step 197 row44
private def row46 := step 199 row45
private def row47 := step 211 row46
private def row48 := step 223 row47
private def row49 := step 227 row48
private def row50 := step 229 row49
private def row51 := step 233 row50
private def row52 := step 239 row51
private def row53 := step 241 row52
private def row54 := step 251 row53
private def row55 := step 257 row54
private def row56 := step 263 row55
private def row57 := step 269 row56
private def row58 := step 271 row57
private def row59 := step 277 row58
private def row60 := step 281 row59
private def row61 := step 283 row60
private def row62 := step 293 row61
private def row63 := step 307 row62
private def row64 := step 311 row63
private def row65 := step 313 row64
private def row66 := step 317 row65
private def row67 := step 331 row66
private def row68 := step 337 row67
private def row69 := step 347 row68
private def row70 := step 349 row69
private def row71 := step 353 row70
private def row72 := step 359 row71
private def row73 := step 367 row72
private def row74 := step 373 row73
private def row75 := step 379 row74
private def row76 := step 383 row75
private def row77 := step 389 row76
private def row78 := step 397 row77
private def row79 := step 401 row78
private def row80 := step 409 row79
private def row81 := step 419 row80
private def row82 := step 421 row81
private def row83 := step 431 row82
private def row84 := step 433 row83
private def row85 := step 439 row84
private def row86 := step 443 row85
private def row87 := step 449 row86
private def row88 := step 457 row87
private def row89 := step 461 row88
private def row90 := step 463 row89
private def row91 := step 467 row90
private def row92 := step 479 row91
private def row93 := step 487 row92
private def row94 := step 491 row93
private def row95 := step 499 row94
private def row96 := step 503 row95
private def row97 := step 509 row96
private def row98 := step 521 row97
private def row99 := step 523 row98
private def row100 := step 541 row99
private def row101 := step 547 row100
private def row102 := step 557 row101
private def row103 := step 563 row102
private def row104 := step 569 row103
private def row105 := step 571 row104
private def row106 := step 577 row105
private def row107 := step 587 row106
private def row108 := step 593 row107
private def row109 := step 599 row108
private def row110 := step 601 row109
private def row111 := step 607 row110
private def row112 := step 613 row111
private def row113 := step 617 row112
private def row114 := step 619 row113
private def row115 := step 631 row114
private def row116 := step 641 row115
private def row117 := step 643 row116
private def row118 := step 647 row117
private def row119 := step 653 row118
private def row120 := step 659 row119
private def row121 := step 661 row120
private def row122 := step 673 row121
private def row123 := step 677 row122
private def row124 := step 683 row123
private def row125 := step 691 row124
private def row126 := step 701 row125
private def row127 := step 709 row126
private def row128 := step 719 row127
private def row129 := step 727 row128
private def row130 := step 733 row129
private def row131 := step 739 row130
private def row132 := step 743 row131
private def row133 := step 751 row132
private def row134 := step 757 row133
private def row135 := step 761 row134
private def row136 := step 769 row135
private def row137 := step 773 row136
private def row138 := step 787 row137
private def row139 := step 797 row138
private def row140 := step 809 row139
private def row141 := step 811 row140
private def row142 := step 821 row141
private def row143 := step 823 row142
private def row144 := step 827 row143
private def row145 := step 829 row144
private def row146 := step 839 row145
private def row147 := step 853 row146
private def row148 := step 857 row147
private def row149 := step 859 row148
private def row150 := step 863 row149
private def row151 := step 877 row150
private def row152 := step 881 row151
private def row153 := step 883 row152
private def row154 := step 887 row153
private def row155 := step 907 row154
private def row156 := step 911 row155
private def row157 := step 919 row156
private def row158 := step 929 row157
private def row159 := step 937 row158
private def row160 := step 941 row159
private def row161 := step 947 row160
private def row162 := step 953 row161
private def row163 := step 967 row162
private def row164 := step 971 row163
private def row165 := step 977 row164
private def row166 := step 983 row165
private def row167 := step 991 row166
private def row168 := step 997 row167
private def row169 := step 1009 row168
private def row170 := step 1013 row169
private def row171 := step 1019 row170
private def row172 := step 1021 row171
private def row173 := step 1031 row172
private def row174 := step 1033 row173
private def row175 := step 1039 row174
private def row176 := step 1049 row175
private def row177 := step 1051 row176
private def row178 := step 1061 row177
private def row179 := step 1063 row178
private def row180 := step 1069 row179
private def row181 := step 1087 row180
private def row182 := step 1091 row181
private def row183 := step 1093 row182
private def row184 := step 1097 row183
private def row185 := step 1103 row184
private def row186 := step 1109 row185
private def row187 := step 1117 row186
private def row188 := step 1123 row187
private def row189 := step 1129 row188
private def row190 := step 1151 row189
private def row191 := step 1153 row190
private def row192 := step 1163 row191
private def row193 := step 1171 row192
private def row194 := step 1181 row193
private def row195 := step 1187 row194
private def row196 := step 1193 row195
private def row197 := step 1201 row196
private def row198 := step 1213 row197
private def row199 := step 1217 row198
private def row200 := step 1223 row199
private def row201 := step 1229 row200
private def row202 := step 1231 row201
private def row203 := step 1237 row202
private def row204 := step 1249 row203
private def row205 := step 1259 row204
private def row206 := step 1277 row205
private def row207 := step 1279 row206
private def row208 := step 1283 row207
private def row209 := step 1289 row208
private def row210 := step 1291 row209
private def row211 := step 1297 row210
private def row212 := step 1301 row211
private def row213 := step 1303 row212
private def row214 := step 1307 row213
private def row215 := step 1319 row214
private def row216 := step 1321 row215
private def row217 := step 1327 row216
private def row218 := step 1361 row217
private def row219 := step 1367 row218
private def row220 := step 1373 row219
private def row221 := step 1381 row220
private def row222 := step 1399 row221
private def row223 := step 1409 row222
private def row224 := step 1423 row223
private def row225 := step 1427 row224
private def row226 := step 1429 row225
private def row227 := step 1433 row226
private def row228 := step 1439 row227
private def row229 := step 1447 row228
private def row230 := step 1451 row229
private def row231 := step 1453 row230
private def row232 := step 1459 row231
private def row233 := step 1471 row232
private def row234 := step 1481 row233
private def row235 := step 1483 row234
private def row236 := step 1487 row235
private def row237 := step 1489 row236
private def row238 := step 1493 row237
private def row239 := step 1499 row238
private def row240 := step 1511 row239
private def row241 := step 1523 row240
private def row242 := step 1531 row241
private def row243 := step 1543 row242
private def row244 := step 1549 row243
private def row245 := step 1553 row244
private def row246 := step 1559 row245
private def row247 := step 1567 row246
private def row248 := step 1571 row247
private def row249 := step 1579 row248
private def row250 := step 1583 row249
private def row251 := step 1597 row250
private def row252 := step 1601 row251
private def row253 := step 1607 row252
private def row254 := step 1609 row253
private def row255 := step 1613 row254
private def row256 := step 1619 row255
private def row257 := step 1621 row256
private def row258 := step 1627 row257
private def row259 := step 1637 row258
private def row260 := step 1657 row259
private def row261 := step 1663 row260
private def row262 := step 1667 row261
private def row263 := step 1669 row262
private def row264 := step 1693 row263
private def row265 := step 1697 row264
private def row266 := step 1699 row265
private def row267 := step 1709 row266
private def row268 := step 1721 row267
private def row269 := step 1723 row268
private def row270 := step 1733 row269
private def row271 := step 1741 row270
private def row272 := step 1747 row271
private def row273 := step 1753 row272
private def row274 := step 1759 row273
private def row275 := step 1777 row274
private def row276 := step 1783 row275
private def row277 := step 1787 row276
private def row278 := step 1789 row277
private def row279 := step 1801 row278
private def row280 := step 1811 row279
private def row281 := step 1823 row280
private def row282 := step 1831 row281
private def row283 := step 1847 row282
private def row284 := step 1861 row283
private def row285 := step 1867 row284
private def row286 := step 1871 row285
private def row287 := step 1873 row286
private def row288 := step 1877 row287
private def row289 := step 1879 row288
private def row290 := step 1889 row289
private def row291 := step 1901 row290
private def row292 := step 1907 row291
private def row293 := step 1913 row292
private def row294 := step 1931 row293
private def row295 := step 1933 row294
private def row296 := step 1949 row295
private def row297 := step 1951 row296
private def row298 := step 1973 row297
private def row299 := step 1979 row298
private def row300 := step 1987 row299
private def row301 := step 1993 row300
private def row302 := step 1997 row301
private def row303 := step 1999 row302
private def row304 := step 2003 row303
private def row305 := step 2011 row304
private def row306 := step 2017 row305
private def row307 := step 2027 row306
private def row308 := step 2029 row307
private def row309 := step 2039 row308
private def row310 := step 2053 row309
private def row311 := step 2063 row310
private def row312 := step 2069 row311
private def row313 := step 2081 row312
private def row314 := step 2083 row313
private def row315 := step 2087 row314
private def row316 := step 2089 row315
private def row317 := step 2099 row316
private def row318 := step 2111 row317
private def row319 := step 2113 row318
private def row320 := step 2129 row319
private def row321 := step 2131 row320
private def row322 := step 2137 row321
private def row323 := step 2141 row322
private def row324 := step 2143 row323
private def row325 := step 2153 row324
private def row326 := step 2161 row325
private def row327 := step 2179 row326
private def row328 := step 2203 row327
private def row329 := step 2207 row328
private def row330 := step 2213 row329
private def row331 := step 2221 row330
private def row332 := step 2237 row331
private def row333 := step 2239 row332
private def row334 := step 2243 row333
private def row335 := step 2251 row334
private def row336 := step 2267 row335
private def row337 := step 2269 row336
private def row338 := step 2273 row337
private def row339 := step 2281 row338
private def row340 := step 2287 row339
private def row341 := step 2293 row340
private def row342 := step 2297 row341
private def row343 := step 2309 row342
private def row344 := step 2311 row343
private def row345 := step 2333 row344
private def row346 := step 2339 row345
private def row347 := step 2341 row346
private def row348 := step 2347 row347
private def row349 := step 2351 row348
private def row350 := step 2357 row349
private def row351 := step 2371 row350
private def row352 := step 2377 row351
private def row353 := step 2381 row352
private def row354 := step 2383 row353
private def row355 := step 2389 row354
private def row356 := step 2393 row355
private def row357 := step 2399 row356
private def row358 := step 2411 row357
private def row359 := step 2417 row358
private def row360 := step 2423 row359
private def row361 := step 2437 row360
private def row362 := step 2441 row361
private def row363 := step 2447 row362
private def row364 := step 2459 row363
private def row365 := step 2467 row364
private def row366 := step 2473 row365
private def row367 := step 2477 row366
private def row368 := step 2503 row367
private def row369 := step 2521 row368
private def row370 := step 2531 row369
private def row371 := step 2539 row370
private def row372 := step 2543 row371
private def row373 := step 2549 row372
private def row374 := step 2551 row373
private def row375 := step 2557 row374
private def row376 := step 2579 row375
private def row377 := step 2591 row376
private def row378 := step 2593 row377
private def row379 := step 2609 row378
private def row380 := step 2617 row379
private def row381 := step 2621 row380
private def row382 := step 2633 row381
private def row383 := step 2647 row382
private def row384 := step 2657 row383
private def row385 := step 2659 row384
private def row386 := step 2663 row385
private def row387 := step 2671 row386
private def row388 := step 2677 row387
private def row389 := step 2683 row388
private def row390 := step 2687 row389
private def row391 := step 2689 row390
private def row392 := step 2693 row391
private def row393 := step 2699 row392
private def row394 := step 2707 row393
private def row395 := step 2711 row394
private def row396 := step 2713 row395
private def row397 := step 2719 row396
private def row398 := step 2729 row397
private def row399 := step 2731 row398
private def row400 := step 2741 row399
private def row401 := step 2749 row400
private def row402 := step 2753 row401
private def row403 := step 2767 row402
private def row404 := step 2777 row403
private def row405 := step 2789 row404
private def row406 := step 2791 row405
private def row407 := step 2797 row406
private def row408 := step 2801 row407
private def row409 := step 2803 row408
private def row410 := step 2819 row409
private def row411 := step 2833 row410
private def row412 := step 2837 row411
private def row413 := step 2843 row412
private def row414 := step 2851 row413
private def row415 := step 2857 row414
private def row416 := step 2861 row415
private def row417 := step 2879 row416
private def row418 := step 2887 row417
private def row419 := step 2897 row418
private def row420 := step 2903 row419
private def row421 := step 2909 row420
private def row422 := step 2917 row421
private def row423 := step 2927 row422
private def row424 := step 2939 row423
private def row425 := step 2953 row424
private def row426 := step 2957 row425
private def row427 := step 2963 row426
private def row428 := step 2969 row427
private def row429 := step 2971 row428
private def row430 := step 2999 row429
private def row431 := step 3001 row430
private def row432 := step 3011 row431
private def row433 := step 3019 row432
private def row434 := step 3023 row433
private def row435 := step 3037 row434
private def row436 := step 3041 row435
private def row437 := step 3049 row436
private def row438 := step 3061 row437
private def row439 := step 3067 row438
private def row440 := step 3079 row439
private def row441 := step 3083 row440
private def row442 := step 3089 row441
private def row443 := step 3109 row442
private def row444 := step 3119 row443
private def row445 := step 3121 row444
private def row446 := step 3137 row445
private def row447 := step 3163 row446
private def row448 := step 3167 row447
private def row449 := step 3169 row448

private def sievingPrimes : List ℕ := [3169, 3167, 3163, 3137, 3121, 3119, 3109, 3089, 3083, 3079, 3067, 3061, 3049, 3041, 3037, 3023, 3019, 3011, 3001, 2999, 2971, 2969, 2963, 2957, 2953, 2939, 2927, 2917, 2909, 2903, 2897, 2887, 2879, 2861, 2857, 2851, 2843, 2837, 2833, 2819, 2803, 2801, 2797, 2791, 2789, 2777, 2767, 2753, 2749, 2741, 2731, 2729, 2719, 2713, 2711, 2707, 2699, 2693, 2689, 2687, 2683, 2677, 2671, 2663, 2659, 2657, 2647, 2633, 2621, 2617, 2609, 2593, 2591, 2579, 2557, 2551, 2549, 2543, 2539, 2531, 2521, 2503, 2477, 2473, 2467, 2459, 2447, 2441, 2437, 2423, 2417, 2411, 2399, 2393, 2389, 2383, 2381, 2377, 2371, 2357, 2351, 2347, 2341, 2339, 2333, 2311, 2309, 2297, 2293, 2287, 2281, 2273, 2269, 2267, 2251, 2243, 2239, 2237, 2221, 2213, 2207, 2203, 2179, 2161, 2153, 2143, 2141, 2137, 2131, 2129, 2113, 2111, 2099, 2089, 2087, 2083, 2081, 2069, 2063, 2053, 2039, 2029, 2027, 2017, 2011, 2003, 1999, 1997, 1993, 1987, 1979, 1973, 1951, 1949, 1933, 1931, 1913, 1907, 1901, 1889, 1879, 1877, 1873, 1871, 1867, 1861, 1847, 1831, 1823, 1811, 1801, 1789, 1787, 1783, 1777, 1759, 1753, 1747, 1741, 1733, 1723, 1721, 1709, 1699, 1697, 1693, 1669, 1667, 1663, 1657, 1637, 1627, 1621, 1619, 1613, 1609, 1607, 1601, 1597, 1583, 1579, 1571, 1567, 1559, 1553, 1549, 1543, 1531, 1523, 1511, 1499, 1493, 1489, 1487, 1483, 1481, 1471, 1459, 1453, 1451, 1447, 1439, 1433, 1429, 1427, 1423, 1409, 1399, 1381, 1373, 1367, 1361, 1327, 1321, 1319, 1307, 1303, 1301, 1297, 1291, 1289, 1283, 1279, 1277, 1259, 1249, 1237, 1231, 1229, 1223, 1217, 1213, 1201, 1193, 1187, 1181, 1171, 1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103, 1097, 1093, 1091, 1087, 1069, 1063, 1061, 1051, 1049, 1039, 1033, 1031, 1021, 1019, 1013, 1009, 997, 991, 983, 977, 971, 967, 953, 947, 941, 937, 929, 919, 911, 907, 887, 883, 881, 877, 863, 859, 857, 853, 839, 829, 827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]

private def trial (x : ℕ) := decide (2 ≤ x) &&
  (List.range 57).all (fun d => decide (d < 2 ∨ d = x ∨ ¬ d ∣ x))

private theorem trial_iff (x : ℕ) (hx : x < 3181) : trial x = true ↔ x.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨h, test⟩
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hn
    have hb : x.minFac < 57 := by
      by_contra! hlarge
      have := Nat.mul_le_mul hlarge hlarge
      rw [sq] at hs
      omega
    have hp := Nat.minFac_prime (by omega : x ≠ 1)
    rcases test x.minFac hb with hlt | he | hd
    · have := hp.two_le
      omega
    · exact hn (he ▸ hp)
    · exact hd (Nat.minFac_dvd x)
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_cases hd : d ∣ x
    · rcases (Nat.dvd_prime hp).mp hd with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr hd)

private def primesIn (s n : ℕ) := ((List.range' s n).filter trial).reverse

private theorem primesIn_join (s m n : ℕ) :
    primesIn s (m+n) = primesIn (s+m) n ++ primesIn s m := by
  simp only [primesIn, ← List.range'_append_1, List.filter_append, List.reverse_append]

private def interval0_49 : List ℕ := [47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]
private theorem interval0_49_eq : primesIn 0 49 = interval0_49 := by decide +kernel
private def interval49_50 : List ℕ := [97, 89, 83, 79, 73, 71, 67, 61, 59, 53]
private theorem interval49_50_eq : primesIn 49 50 = interval49_50 := by decide +kernel
private def interval0_99 := interval49_50 ++ interval0_49
private theorem interval0_99_eq : primesIn 0 99 = interval0_99 :=
  (primesIn_join 0 49 50).trans (congrArg₂ List.append interval49_50_eq interval0_49_eq)
private def interval99_49 : List ℕ := [139, 137, 131, 127, 113, 109, 107, 103, 101]
private theorem interval99_49_eq : primesIn 99 49 = interval99_49 := by decide +kernel
private def interval148_50 : List ℕ := [197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149]
private theorem interval148_50_eq : primesIn 148 50 = interval148_50 := by decide +kernel
private def interval99_99 := interval148_50 ++ interval99_49
private theorem interval99_99_eq : primesIn 99 99 = interval99_99 :=
  (primesIn_join 99 49 50).trans (congrArg₂ List.append interval148_50_eq interval99_49_eq)
private def interval0_198 := interval99_99 ++ interval0_99
private theorem interval0_198_eq : primesIn 0 198 = interval0_198 :=
  (primesIn_join 0 99 99).trans (congrArg₂ List.append interval99_99_eq interval0_99_eq)
private def interval198_49 : List ℕ := [241, 239, 233, 229, 227, 223, 211, 199]
private theorem interval198_49_eq : primesIn 198 49 = interval198_49 := by decide +kernel
private def interval247_50 : List ℕ := [293, 283, 281, 277, 271, 269, 263, 257, 251]
private theorem interval247_50_eq : primesIn 247 50 = interval247_50 := by decide +kernel
private def interval198_99 := interval247_50 ++ interval198_49
private theorem interval198_99_eq : primesIn 198 99 = interval198_99 :=
  (primesIn_join 198 49 50).trans (congrArg₂ List.append interval247_50_eq interval198_49_eq)
private def interval297_50 : List ℕ := [337, 331, 317, 313, 311, 307]
private theorem interval297_50_eq : primesIn 297 50 = interval297_50 := by decide +kernel
private def interval347_50 : List ℕ := [389, 383, 379, 373, 367, 359, 353, 349, 347]
private theorem interval347_50_eq : primesIn 347 50 = interval347_50 := by decide +kernel
private def interval297_100 := interval347_50 ++ interval297_50
private theorem interval297_100_eq : primesIn 297 100 = interval297_100 :=
  (primesIn_join 297 50 50).trans (congrArg₂ List.append interval347_50_eq interval297_50_eq)
private def interval198_199 := interval297_100 ++ interval198_99
private theorem interval198_199_eq : primesIn 198 199 = interval198_199 :=
  (primesIn_join 198 99 100).trans (congrArg₂ List.append interval297_100_eq interval198_99_eq)
private def interval0_397 := interval198_199 ++ interval0_198
private theorem interval0_397_eq : primesIn 0 397 = interval0_397 :=
  (primesIn_join 0 198 199).trans (congrArg₂ List.append interval198_199_eq interval0_198_eq)
private def interval397_49 : List ℕ := [443, 439, 433, 431, 421, 419, 409, 401, 397]
private theorem interval397_49_eq : primesIn 397 49 = interval397_49 := by decide +kernel
private def interval446_50 : List ℕ := [491, 487, 479, 467, 463, 461, 457, 449]
private theorem interval446_50_eq : primesIn 446 50 = interval446_50 := by decide +kernel
private def interval397_99 := interval446_50 ++ interval397_49
private theorem interval397_99_eq : primesIn 397 99 = interval397_99 :=
  (primesIn_join 397 49 50).trans (congrArg₂ List.append interval446_50_eq interval397_49_eq)
private def interval496_50 : List ℕ := [541, 523, 521, 509, 503, 499]
private theorem interval496_50_eq : primesIn 496 50 = interval496_50 := by decide +kernel
private def interval546_50 : List ℕ := [593, 587, 577, 571, 569, 563, 557, 547]
private theorem interval546_50_eq : primesIn 546 50 = interval546_50 := by decide +kernel
private def interval496_100 := interval546_50 ++ interval496_50
private theorem interval496_100_eq : primesIn 496 100 = interval496_100 :=
  (primesIn_join 496 50 50).trans (congrArg₂ List.append interval546_50_eq interval496_50_eq)
private def interval397_199 := interval496_100 ++ interval397_99
private theorem interval397_199_eq : primesIn 397 199 = interval397_199 :=
  (primesIn_join 397 99 100).trans (congrArg₂ List.append interval496_100_eq interval397_99_eq)
private def interval596_49 : List ℕ := [643, 641, 631, 619, 617, 613, 607, 601, 599]
private theorem interval596_49_eq : primesIn 596 49 = interval596_49 := by decide +kernel
private def interval645_50 : List ℕ := [691, 683, 677, 673, 661, 659, 653, 647]
private theorem interval645_50_eq : primesIn 645 50 = interval645_50 := by decide +kernel
private def interval596_99 := interval645_50 ++ interval596_49
private theorem interval596_99_eq : primesIn 596 99 = interval596_99 :=
  (primesIn_join 596 49 50).trans (congrArg₂ List.append interval645_50_eq interval596_49_eq)
private def interval695_50 : List ℕ := [743, 739, 733, 727, 719, 709, 701]
private theorem interval695_50_eq : primesIn 695 50 = interval695_50 := by decide +kernel
private def interval745_50 : List ℕ := [787, 773, 769, 761, 757, 751]
private theorem interval745_50_eq : primesIn 745 50 = interval745_50 := by decide +kernel
private def interval695_100 := interval745_50 ++ interval695_50
private theorem interval695_100_eq : primesIn 695 100 = interval695_100 :=
  (primesIn_join 695 50 50).trans (congrArg₂ List.append interval745_50_eq interval695_50_eq)
private def interval596_199 := interval695_100 ++ interval596_99
private theorem interval596_199_eq : primesIn 596 199 = interval596_199 :=
  (primesIn_join 596 99 100).trans (congrArg₂ List.append interval695_100_eq interval596_99_eq)
private def interval397_398 := interval596_199 ++ interval397_199
private theorem interval397_398_eq : primesIn 397 398 = interval397_398 :=
  (primesIn_join 397 199 199).trans (congrArg₂ List.append interval596_199_eq interval397_199_eq)
private def interval0_795 := interval397_398 ++ interval0_397
private theorem interval0_795_eq : primesIn 0 795 = interval0_795 :=
  (primesIn_join 0 397 398).trans (congrArg₂ List.append interval397_398_eq interval0_397_eq)
private def interval795_49 : List ℕ := [839, 829, 827, 823, 821, 811, 809, 797]
private theorem interval795_49_eq : primesIn 795 49 = interval795_49 := by decide +kernel
private def interval844_50 : List ℕ := [887, 883, 881, 877, 863, 859, 857, 853]
private theorem interval844_50_eq : primesIn 844 50 = interval844_50 := by decide +kernel
private def interval795_99 := interval844_50 ++ interval795_49
private theorem interval795_99_eq : primesIn 795 99 = interval795_99 :=
  (primesIn_join 795 49 50).trans (congrArg₂ List.append interval844_50_eq interval795_49_eq)
private def interval894_49 : List ℕ := [941, 937, 929, 919, 911, 907]
private theorem interval894_49_eq : primesIn 894 49 = interval894_49 := by decide +kernel
private def interval943_50 : List ℕ := [991, 983, 977, 971, 967, 953, 947]
private theorem interval943_50_eq : primesIn 943 50 = interval943_50 := by decide +kernel
private def interval894_99 := interval943_50 ++ interval894_49
private theorem interval894_99_eq : primesIn 894 99 = interval894_99 :=
  (primesIn_join 894 49 50).trans (congrArg₂ List.append interval943_50_eq interval894_49_eq)
private def interval795_198 := interval894_99 ++ interval795_99
private theorem interval795_198_eq : primesIn 795 198 = interval795_198 :=
  (primesIn_join 795 99 99).trans (congrArg₂ List.append interval894_99_eq interval795_99_eq)
private def interval993_49 : List ℕ := [1039, 1033, 1031, 1021, 1019, 1013, 1009, 997]
private theorem interval993_49_eq : primesIn 993 49 = interval993_49 := by decide +kernel
private def interval1042_50 : List ℕ := [1091, 1087, 1069, 1063, 1061, 1051, 1049]
private theorem interval1042_50_eq : primesIn 1042 50 = interval1042_50 := by decide +kernel
private def interval993_99 := interval1042_50 ++ interval993_49
private theorem interval993_99_eq : primesIn 993 99 = interval993_99 :=
  (primesIn_join 993 49 50).trans (congrArg₂ List.append interval1042_50_eq interval993_49_eq)
private def interval1092_50 : List ℕ := [1129, 1123, 1117, 1109, 1103, 1097, 1093]
private theorem interval1092_50_eq : primesIn 1092 50 = interval1092_50 := by decide +kernel
private def interval1142_50 : List ℕ := [1187, 1181, 1171, 1163, 1153, 1151]
private theorem interval1142_50_eq : primesIn 1142 50 = interval1142_50 := by decide +kernel
private def interval1092_100 := interval1142_50 ++ interval1092_50
private theorem interval1092_100_eq : primesIn 1092 100 = interval1092_100 :=
  (primesIn_join 1092 50 50).trans (congrArg₂ List.append interval1142_50_eq interval1092_50_eq)
private def interval993_199 := interval1092_100 ++ interval993_99
private theorem interval993_199_eq : primesIn 993 199 = interval993_199 :=
  (primesIn_join 993 99 100).trans (congrArg₂ List.append interval1092_100_eq interval993_99_eq)
private def interval795_397 := interval993_199 ++ interval795_198
private theorem interval795_397_eq : primesIn 795 397 = interval795_397 :=
  (primesIn_join 795 198 199).trans (congrArg₂ List.append interval993_199_eq interval795_198_eq)
private def interval1192_49 : List ℕ := [1237, 1231, 1229, 1223, 1217, 1213, 1201, 1193]
private theorem interval1192_49_eq : primesIn 1192 49 = interval1192_49 := by decide +kernel
private def interval1241_50 : List ℕ := [1289, 1283, 1279, 1277, 1259, 1249]
private theorem interval1241_50_eq : primesIn 1241 50 = interval1241_50 := by decide +kernel
private def interval1192_99 := interval1241_50 ++ interval1192_49
private theorem interval1192_99_eq : primesIn 1192 99 = interval1192_99 :=
  (primesIn_join 1192 49 50).trans (congrArg₂ List.append interval1241_50_eq interval1192_49_eq)
private def interval1291_50 : List ℕ := [1327, 1321, 1319, 1307, 1303, 1301, 1297, 1291]
private theorem interval1291_50_eq : primesIn 1291 50 = interval1291_50 := by decide +kernel
private def interval1341_50 : List ℕ := [1381, 1373, 1367, 1361]
private theorem interval1341_50_eq : primesIn 1341 50 = interval1341_50 := by decide +kernel
private def interval1291_100 := interval1341_50 ++ interval1291_50
private theorem interval1291_100_eq : primesIn 1291 100 = interval1291_100 :=
  (primesIn_join 1291 50 50).trans (congrArg₂ List.append interval1341_50_eq interval1291_50_eq)
private def interval1192_199 := interval1291_100 ++ interval1192_99
private theorem interval1192_199_eq : primesIn 1192 199 = interval1192_199 :=
  (primesIn_join 1192 99 100).trans (congrArg₂ List.append interval1291_100_eq interval1192_99_eq)
private def interval1391_49 : List ℕ := [1439, 1433, 1429, 1427, 1423, 1409, 1399]
private theorem interval1391_49_eq : primesIn 1391 49 = interval1391_49 := by decide +kernel
private def interval1440_50 : List ℕ := [1489, 1487, 1483, 1481, 1471, 1459, 1453, 1451, 1447]
private theorem interval1440_50_eq : primesIn 1440 50 = interval1440_50 := by decide +kernel
private def interval1391_99 := interval1440_50 ++ interval1391_49
private theorem interval1391_99_eq : primesIn 1391 99 = interval1391_99 :=
  (primesIn_join 1391 49 50).trans (congrArg₂ List.append interval1440_50_eq interval1391_49_eq)
private def interval1490_50 : List ℕ := [1531, 1523, 1511, 1499, 1493]
private theorem interval1490_50_eq : primesIn 1490 50 = interval1490_50 := by decide +kernel
private def interval1540_50 : List ℕ := [1583, 1579, 1571, 1567, 1559, 1553, 1549, 1543]
private theorem interval1540_50_eq : primesIn 1540 50 = interval1540_50 := by decide +kernel
private def interval1490_100 := interval1540_50 ++ interval1490_50
private theorem interval1490_100_eq : primesIn 1490 100 = interval1490_100 :=
  (primesIn_join 1490 50 50).trans (congrArg₂ List.append interval1540_50_eq interval1490_50_eq)
private def interval1391_199 := interval1490_100 ++ interval1391_99
private theorem interval1391_199_eq : primesIn 1391 199 = interval1391_199 :=
  (primesIn_join 1391 99 100).trans (congrArg₂ List.append interval1490_100_eq interval1391_99_eq)
private def interval1192_398 := interval1391_199 ++ interval1192_199
private theorem interval1192_398_eq : primesIn 1192 398 = interval1192_398 :=
  (primesIn_join 1192 199 199).trans (congrArg₂ List.append interval1391_199_eq interval1192_199_eq)
private def interval795_795 := interval1192_398 ++ interval795_397
private theorem interval795_795_eq : primesIn 795 795 = interval795_795 :=
  (primesIn_join 795 397 398).trans (congrArg₂ List.append interval1192_398_eq interval795_397_eq)
private def interval0_1590 := interval795_795 ++ interval0_795
private theorem interval0_1590_eq : primesIn 0 1590 = interval0_1590 :=
  (primesIn_join 0 795 795).trans (congrArg₂ List.append interval795_795_eq interval0_795_eq)
private def interval1590_49 : List ℕ := [1637, 1627, 1621, 1619, 1613, 1609, 1607, 1601, 1597]
private theorem interval1590_49_eq : primesIn 1590 49 = interval1590_49 := by decide +kernel
private def interval1639_50 : List ℕ := [1669, 1667, 1663, 1657]
private theorem interval1639_50_eq : primesIn 1639 50 = interval1639_50 := by decide +kernel
private def interval1590_99 := interval1639_50 ++ interval1590_49
private theorem interval1590_99_eq : primesIn 1590 99 = interval1590_99 :=
  (primesIn_join 1590 49 50).trans (congrArg₂ List.append interval1639_50_eq interval1590_49_eq)
private def interval1689_49 : List ℕ := [1733, 1723, 1721, 1709, 1699, 1697, 1693]
private theorem interval1689_49_eq : primesIn 1689 49 = interval1689_49 := by decide +kernel
private def interval1738_50 : List ℕ := [1787, 1783, 1777, 1759, 1753, 1747, 1741]
private theorem interval1738_50_eq : primesIn 1738 50 = interval1738_50 := by decide +kernel
private def interval1689_99 := interval1738_50 ++ interval1689_49
private theorem interval1689_99_eq : primesIn 1689 99 = interval1689_99 :=
  (primesIn_join 1689 49 50).trans (congrArg₂ List.append interval1738_50_eq interval1689_49_eq)
private def interval1590_198 := interval1689_99 ++ interval1590_99
private theorem interval1590_198_eq : primesIn 1590 198 = interval1590_198 :=
  (primesIn_join 1590 99 99).trans (congrArg₂ List.append interval1689_99_eq interval1590_99_eq)
private def interval1788_49 : List ℕ := [1831, 1823, 1811, 1801, 1789]
private theorem interval1788_49_eq : primesIn 1788 49 = interval1788_49 := by decide +kernel
private def interval1837_50 : List ℕ := [1879, 1877, 1873, 1871, 1867, 1861, 1847]
private theorem interval1837_50_eq : primesIn 1837 50 = interval1837_50 := by decide +kernel
private def interval1788_99 := interval1837_50 ++ interval1788_49
private theorem interval1788_99_eq : primesIn 1788 99 = interval1788_99 :=
  (primesIn_join 1788 49 50).trans (congrArg₂ List.append interval1837_50_eq interval1788_49_eq)
private def interval1887_50 : List ℕ := [1933, 1931, 1913, 1907, 1901, 1889]
private theorem interval1887_50_eq : primesIn 1887 50 = interval1887_50 := by decide +kernel
private def interval1937_50 : List ℕ := [1979, 1973, 1951, 1949]
private theorem interval1937_50_eq : primesIn 1937 50 = interval1937_50 := by decide +kernel
private def interval1887_100 := interval1937_50 ++ interval1887_50
private theorem interval1887_100_eq : primesIn 1887 100 = interval1887_100 :=
  (primesIn_join 1887 50 50).trans (congrArg₂ List.append interval1937_50_eq interval1887_50_eq)
private def interval1788_199 := interval1887_100 ++ interval1788_99
private theorem interval1788_199_eq : primesIn 1788 199 = interval1788_199 :=
  (primesIn_join 1788 99 100).trans (congrArg₂ List.append interval1887_100_eq interval1788_99_eq)
private def interval1590_397 := interval1788_199 ++ interval1590_198
private theorem interval1590_397_eq : primesIn 1590 397 = interval1590_397 :=
  (primesIn_join 1590 198 199).trans (congrArg₂ List.append interval1788_199_eq interval1590_198_eq)
private def interval1987_49 : List ℕ := [2029, 2027, 2017, 2011, 2003, 1999, 1997, 1993, 1987]
private theorem interval1987_49_eq : primesIn 1987 49 = interval1987_49 := by decide +kernel
private def interval2036_50 : List ℕ := [2083, 2081, 2069, 2063, 2053, 2039]
private theorem interval2036_50_eq : primesIn 2036 50 = interval2036_50 := by decide +kernel
private def interval1987_99 := interval2036_50 ++ interval1987_49
private theorem interval1987_99_eq : primesIn 1987 99 = interval1987_99 :=
  (primesIn_join 1987 49 50).trans (congrArg₂ List.append interval2036_50_eq interval1987_49_eq)
private def interval2086_50 : List ℕ := [2131, 2129, 2113, 2111, 2099, 2089, 2087]
private theorem interval2086_50_eq : primesIn 2086 50 = interval2086_50 := by decide +kernel
private def interval2136_50 : List ℕ := [2179, 2161, 2153, 2143, 2141, 2137]
private theorem interval2136_50_eq : primesIn 2136 50 = interval2136_50 := by decide +kernel
private def interval2086_100 := interval2136_50 ++ interval2086_50
private theorem interval2086_100_eq : primesIn 2086 100 = interval2086_100 :=
  (primesIn_join 2086 50 50).trans (congrArg₂ List.append interval2136_50_eq interval2086_50_eq)
private def interval1987_199 := interval2086_100 ++ interval1987_99
private theorem interval1987_199_eq : primesIn 1987 199 = interval1987_199 :=
  (primesIn_join 1987 99 100).trans (congrArg₂ List.append interval2086_100_eq interval1987_99_eq)
private def interval2186_49 : List ℕ := [2221, 2213, 2207, 2203]
private theorem interval2186_49_eq : primesIn 2186 49 = interval2186_49 := by decide +kernel
private def interval2235_50 : List ℕ := [2281, 2273, 2269, 2267, 2251, 2243, 2239, 2237]
private theorem interval2235_50_eq : primesIn 2235 50 = interval2235_50 := by decide +kernel
private def interval2186_99 := interval2235_50 ++ interval2186_49
private theorem interval2186_99_eq : primesIn 2186 99 = interval2186_99 :=
  (primesIn_join 2186 49 50).trans (congrArg₂ List.append interval2235_50_eq interval2186_49_eq)
private def interval2285_50 : List ℕ := [2333, 2311, 2309, 2297, 2293, 2287]
private theorem interval2285_50_eq : primesIn 2285 50 = interval2285_50 := by decide +kernel
private def interval2335_50 : List ℕ := [2383, 2381, 2377, 2371, 2357, 2351, 2347, 2341, 2339]
private theorem interval2335_50_eq : primesIn 2335 50 = interval2335_50 := by decide +kernel
private def interval2285_100 := interval2335_50 ++ interval2285_50
private theorem interval2285_100_eq : primesIn 2285 100 = interval2285_100 :=
  (primesIn_join 2285 50 50).trans (congrArg₂ List.append interval2335_50_eq interval2285_50_eq)
private def interval2186_199 := interval2285_100 ++ interval2186_99
private theorem interval2186_199_eq : primesIn 2186 199 = interval2186_199 :=
  (primesIn_join 2186 99 100).trans (congrArg₂ List.append interval2285_100_eq interval2186_99_eq)
private def interval1987_398 := interval2186_199 ++ interval1987_199
private theorem interval1987_398_eq : primesIn 1987 398 = interval1987_398 :=
  (primesIn_join 1987 199 199).trans (congrArg₂ List.append interval2186_199_eq interval1987_199_eq)
private def interval1590_795 := interval1987_398 ++ interval1590_397
private theorem interval1590_795_eq : primesIn 1590 795 = interval1590_795 :=
  (primesIn_join 1590 397 398).trans (congrArg₂ List.append interval1987_398_eq interval1590_397_eq)
private def interval2385_49 : List ℕ := [2423, 2417, 2411, 2399, 2393, 2389]
private theorem interval2385_49_eq : primesIn 2385 49 = interval2385_49 := by decide +kernel
private def interval2434_50 : List ℕ := [2477, 2473, 2467, 2459, 2447, 2441, 2437]
private theorem interval2434_50_eq : primesIn 2434 50 = interval2434_50 := by decide +kernel
private def interval2385_99 := interval2434_50 ++ interval2385_49
private theorem interval2385_99_eq : primesIn 2385 99 = interval2385_99 :=
  (primesIn_join 2385 49 50).trans (congrArg₂ List.append interval2434_50_eq interval2385_49_eq)
private def interval2484_50 : List ℕ := [2531, 2521, 2503]
private theorem interval2484_50_eq : primesIn 2484 50 = interval2484_50 := by decide +kernel
private def interval2534_50 : List ℕ := [2579, 2557, 2551, 2549, 2543, 2539]
private theorem interval2534_50_eq : primesIn 2534 50 = interval2534_50 := by decide +kernel
private def interval2484_100 := interval2534_50 ++ interval2484_50
private theorem interval2484_100_eq : primesIn 2484 100 = interval2484_100 :=
  (primesIn_join 2484 50 50).trans (congrArg₂ List.append interval2534_50_eq interval2484_50_eq)
private def interval2385_199 := interval2484_100 ++ interval2385_99
private theorem interval2385_199_eq : primesIn 2385 199 = interval2385_199 :=
  (primesIn_join 2385 99 100).trans (congrArg₂ List.append interval2484_100_eq interval2385_99_eq)
private def interval2584_49 : List ℕ := [2621, 2617, 2609, 2593, 2591]
private theorem interval2584_49_eq : primesIn 2584 49 = interval2584_49 := by decide +kernel
private def interval2633_50 : List ℕ := [2677, 2671, 2663, 2659, 2657, 2647, 2633]
private theorem interval2633_50_eq : primesIn 2633 50 = interval2633_50 := by decide +kernel
private def interval2584_99 := interval2633_50 ++ interval2584_49
private theorem interval2584_99_eq : primesIn 2584 99 = interval2584_99 :=
  (primesIn_join 2584 49 50).trans (congrArg₂ List.append interval2633_50_eq interval2584_49_eq)
private def interval2683_50 : List ℕ := [2731, 2729, 2719, 2713, 2711, 2707, 2699, 2693, 2689, 2687, 2683]
private theorem interval2683_50_eq : primesIn 2683 50 = interval2683_50 := by decide +kernel
private def interval2733_50 : List ℕ := [2777, 2767, 2753, 2749, 2741]
private theorem interval2733_50_eq : primesIn 2733 50 = interval2733_50 := by decide +kernel
private def interval2683_100 := interval2733_50 ++ interval2683_50
private theorem interval2683_100_eq : primesIn 2683 100 = interval2683_100 :=
  (primesIn_join 2683 50 50).trans (congrArg₂ List.append interval2733_50_eq interval2683_50_eq)
private def interval2584_199 := interval2683_100 ++ interval2584_99
private theorem interval2584_199_eq : primesIn 2584 199 = interval2584_199 :=
  (primesIn_join 2584 99 100).trans (congrArg₂ List.append interval2683_100_eq interval2584_99_eq)
private def interval2385_398 := interval2584_199 ++ interval2385_199
private theorem interval2385_398_eq : primesIn 2385 398 = interval2385_398 :=
  (primesIn_join 2385 199 199).trans (congrArg₂ List.append interval2584_199_eq interval2385_199_eq)
private def interval2783_49 : List ℕ := [2819, 2803, 2801, 2797, 2791, 2789]
private theorem interval2783_49_eq : primesIn 2783 49 = interval2783_49 := by decide +kernel
private def interval2832_50 : List ℕ := [2879, 2861, 2857, 2851, 2843, 2837, 2833]
private theorem interval2832_50_eq : primesIn 2832 50 = interval2832_50 := by decide +kernel
private def interval2783_99 := interval2832_50 ++ interval2783_49
private theorem interval2783_99_eq : primesIn 2783 99 = interval2783_99 :=
  (primesIn_join 2783 49 50).trans (congrArg₂ List.append interval2832_50_eq interval2783_49_eq)
private def interval2882_50 : List ℕ := [2927, 2917, 2909, 2903, 2897, 2887]
private theorem interval2882_50_eq : primesIn 2882 50 = interval2882_50 := by decide +kernel
private def interval2932_50 : List ℕ := [2971, 2969, 2963, 2957, 2953, 2939]
private theorem interval2932_50_eq : primesIn 2932 50 = interval2932_50 := by decide +kernel
private def interval2882_100 := interval2932_50 ++ interval2882_50
private theorem interval2882_100_eq : primesIn 2882 100 = interval2882_100 :=
  (primesIn_join 2882 50 50).trans (congrArg₂ List.append interval2932_50_eq interval2882_50_eq)
private def interval2783_199 := interval2882_100 ++ interval2783_99
private theorem interval2783_199_eq : primesIn 2783 199 = interval2783_199 :=
  (primesIn_join 2783 99 100).trans (congrArg₂ List.append interval2882_100_eq interval2783_99_eq)
private def interval2982_49 : List ℕ := [3023, 3019, 3011, 3001, 2999]
private theorem interval2982_49_eq : primesIn 2982 49 = interval2982_49 := by decide +kernel
private def interval3031_50 : List ℕ := [3079, 3067, 3061, 3049, 3041, 3037]
private theorem interval3031_50_eq : primesIn 3031 50 = interval3031_50 := by decide +kernel
private def interval2982_99 := interval3031_50 ++ interval2982_49
private theorem interval2982_99_eq : primesIn 2982 99 = interval2982_99 :=
  (primesIn_join 2982 49 50).trans (congrArg₂ List.append interval3031_50_eq interval2982_49_eq)
private def interval3081_50 : List ℕ := [3121, 3119, 3109, 3089, 3083]
private theorem interval3081_50_eq : primesIn 3081 50 = interval3081_50 := by decide +kernel
private def interval3131_50 : List ℕ := [3169, 3167, 3163, 3137]
private theorem interval3131_50_eq : primesIn 3131 50 = interval3131_50 := by decide +kernel
private def interval3081_100 := interval3131_50 ++ interval3081_50
private theorem interval3081_100_eq : primesIn 3081 100 = interval3081_100 :=
  (primesIn_join 3081 50 50).trans (congrArg₂ List.append interval3131_50_eq interval3081_50_eq)
private def interval2982_199 := interval3081_100 ++ interval2982_99
private theorem interval2982_199_eq : primesIn 2982 199 = interval2982_199 :=
  (primesIn_join 2982 99 100).trans (congrArg₂ List.append interval3081_100_eq interval2982_99_eq)
private def interval2783_398 := interval2982_199 ++ interval2783_199
private theorem interval2783_398_eq : primesIn 2783 398 = interval2783_398 :=
  (primesIn_join 2783 199 199).trans (congrArg₂ List.append interval2982_199_eq interval2783_199_eq)
private def interval2385_796 := interval2783_398 ++ interval2385_398
private theorem interval2385_796_eq : primesIn 2385 796 = interval2385_796 :=
  (primesIn_join 2385 398 398).trans (congrArg₂ List.append interval2783_398_eq interval2385_398_eq)
private def interval1590_1591 := interval2385_796 ++ interval1590_795
private theorem interval1590_1591_eq : primesIn 1590 1591 = interval1590_1591 :=
  (primesIn_join 1590 795 796).trans (congrArg₂ List.append interval2385_796_eq interval1590_795_eq)
private def interval0_3181 := interval1590_1591 ++ interval0_1590
private theorem interval0_3181_eq : primesIn 0 3181 = interval0_3181 :=
  (primesIn_join 0 1590 1591).trans (congrArg₂ List.append interval1590_1591_eq interval0_1590_eq)

set_option maxRecDepth 8192 in
private theorem sieve_eq : sievingPrimes = smallPs := by
  have h : smallPs = primesIn 0 3181 := by
    unfold smallPs primesIn
    rw [← List.range_eq_range']
    apply congrArg List.reverse
    apply List.filter_congr
    intro k hk
    have he := trial_iff k (List.mem_range.mp hk)
    cases h : trial k <;> simp_all
  rw [h, interval0_3181_eq]
  rfl

set_option maxRecDepth 8192 in
private theorem row_eq : phi sievingPrimes = row449 := by rfl

private def rank (x : ℕ) :=
  if x ≤ 3181 then (sievingPrimes.filter (fun p => p < x)).length
  else row449 (x - 1) + 448

private theorem rank_correct (x : ℕ) (hx : x ≤ 10118761) :
    rank x = Nat.count Nat.Prime x := by
  by_cases hb : x ≤ 3181
  · have hn : smallPs.Nodup := List.nodup_reverse.mpr (List.nodup_range.filter _)
    rw [rank, if_pos hb, sieve_eq, ← List.toFinset_card_of_nodup (hn.filter _),
      Nat.count_eq_card_filter_range]
    apply congrArg Finset.card
    ext k
    simp only [List.mem_toFinset, List.mem_filter, small_mem, decide_eq_true_eq,
      Finset.mem_filter, Finset.mem_range]
    grind
  · have hl : sievingPrimes.length = 449 := by decide +kernel
    rw [sieve_eq] at hl
    rw [← fastCount_correct x hx, fastCount, if_neg hb, rank, if_neg hb,
      ← row_eq, sieve_eq, hl]
    omega

private def primeTest (x : ℕ) :=
  if x < 3181 then sievingPrimes.contains x
  else sievingPrimes.all (fun p => decide (¬p ∣ x))

private theorem primeTest_sound {x : ℕ} (hx : x < 10118761) (h : primeTest x) : x.Prime := by
  unfold primeTest at h
  rw [sieve_eq] at h
  split at h
  · exact ((small_mem x).mp (List.contains_iff_mem.mp h)).1
  · exact ((rough_large_iff (by omega) hx).mp (by simpa [Rough] using h)).1

-- Block certificates isolate successive stretches of the Legendre recurrence.
private def block24 (x v : ℕ) :=
  advance 89 row23 x (advance 83 row22 x (advance 79 row21 x (advance 73 row20 x (advance 71 row19 x (advance 67 row18 x (advance 61 row17 x (advance 59 row16 x (advance 53 row15 x (advance 47 row14 x (advance 43 row13 x (advance 41 row12 x (advance 37 row11 x (advance 31 row10 x (advance 29 row9 x (advance 23 row8 x (advance 19 row7 x (advance 17 row6 x (advance 13 row5 x (advance 11 row4 x (advance 7 row3 x (advance 5 row2 x (advance 3 row1 x (advance 2 row0 x (v))))))))))))))))))))))))
private theorem extend24 {x u v : ℕ} (h : row0 x = u) (k : block24 x u = v) :
    row24 x = v := (congrArg (block24 x) h).trans k

private def block48 (x v : ℕ) :=
  advance 223 row47 x (advance 211 row46 x (advance 199 row45 x (advance 197 row44 x (advance 193 row43 x (advance 191 row42 x (advance 181 row41 x (advance 179 row40 x (advance 173 row39 x (advance 167 row38 x (advance 163 row37 x (advance 157 row36 x (advance 151 row35 x (advance 149 row34 x (advance 139 row33 x (advance 137 row32 x (advance 131 row31 x (advance 127 row30 x (advance 113 row29 x (advance 109 row28 x (advance 107 row27 x (advance 103 row26 x (advance 101 row25 x (advance 97 row24 x (v))))))))))))))))))))))))
private theorem extend48 {x u v : ℕ} (h : row24 x = u) (k : block48 x u = v) :
    row48 x = v := (congrArg (block48 x) h).trans k

private def block72 (x v : ℕ) :=
  advance 359 row71 x (advance 353 row70 x (advance 349 row69 x (advance 347 row68 x (advance 337 row67 x (advance 331 row66 x (advance 317 row65 x (advance 313 row64 x (advance 311 row63 x (advance 307 row62 x (advance 293 row61 x (advance 283 row60 x (advance 281 row59 x (advance 277 row58 x (advance 271 row57 x (advance 269 row56 x (advance 263 row55 x (advance 257 row54 x (advance 251 row53 x (advance 241 row52 x (advance 239 row51 x (advance 233 row50 x (advance 229 row49 x (advance 227 row48 x (v))))))))))))))))))))))))
private theorem extend72 {x u v : ℕ} (h : row48 x = u) (k : block72 x u = v) :
    row72 x = v := (congrArg (block72 x) h).trans k

private def block96 (x v : ℕ) :=
  advance 503 row95 x (advance 499 row94 x (advance 491 row93 x (advance 487 row92 x (advance 479 row91 x (advance 467 row90 x (advance 463 row89 x (advance 461 row88 x (advance 457 row87 x (advance 449 row86 x (advance 443 row85 x (advance 439 row84 x (advance 433 row83 x (advance 431 row82 x (advance 421 row81 x (advance 419 row80 x (advance 409 row79 x (advance 401 row78 x (advance 397 row77 x (advance 389 row76 x (advance 383 row75 x (advance 379 row74 x (advance 373 row73 x (advance 367 row72 x (v))))))))))))))))))))))))
private theorem extend96 {x u v : ℕ} (h : row72 x = u) (k : block96 x u = v) :
    row96 x = v := (congrArg (block96 x) h).trans k

private def block120 (x v : ℕ) :=
  advance 659 row119 x (advance 653 row118 x (advance 647 row117 x (advance 643 row116 x (advance 641 row115 x (advance 631 row114 x (advance 619 row113 x (advance 617 row112 x (advance 613 row111 x (advance 607 row110 x (advance 601 row109 x (advance 599 row108 x (advance 593 row107 x (advance 587 row106 x (advance 577 row105 x (advance 571 row104 x (advance 569 row103 x (advance 563 row102 x (advance 557 row101 x (advance 547 row100 x (advance 541 row99 x (advance 523 row98 x (advance 521 row97 x (advance 509 row96 x (v))))))))))))))))))))))))
private theorem extend120 {x u v : ℕ} (h : row96 x = u) (k : block120 x u = v) :
    row120 x = v := (congrArg (block120 x) h).trans k

private def block144 (x v : ℕ) :=
  advance 827 row143 x (advance 823 row142 x (advance 821 row141 x (advance 811 row140 x (advance 809 row139 x (advance 797 row138 x (advance 787 row137 x (advance 773 row136 x (advance 769 row135 x (advance 761 row134 x (advance 757 row133 x (advance 751 row132 x (advance 743 row131 x (advance 739 row130 x (advance 733 row129 x (advance 727 row128 x (advance 719 row127 x (advance 709 row126 x (advance 701 row125 x (advance 691 row124 x (advance 683 row123 x (advance 677 row122 x (advance 673 row121 x (advance 661 row120 x (v))))))))))))))))))))))))
private theorem extend144 {x u v : ℕ} (h : row120 x = u) (k : block144 x u = v) :
    row144 x = v := (congrArg (block144 x) h).trans k

private def block168 (x v : ℕ) :=
  advance 997 row167 x (advance 991 row166 x (advance 983 row165 x (advance 977 row164 x (advance 971 row163 x (advance 967 row162 x (advance 953 row161 x (advance 947 row160 x (advance 941 row159 x (advance 937 row158 x (advance 929 row157 x (advance 919 row156 x (advance 911 row155 x (advance 907 row154 x (advance 887 row153 x (advance 883 row152 x (advance 881 row151 x (advance 877 row150 x (advance 863 row149 x (advance 859 row148 x (advance 857 row147 x (advance 853 row146 x (advance 839 row145 x (advance 829 row144 x (v))))))))))))))))))))))))
private theorem extend168 {x u v : ℕ} (h : row144 x = u) (k : block168 x u = v) :
    row168 x = v := (congrArg (block168 x) h).trans k

private def block192 (x v : ℕ) :=
  advance 1163 row191 x (advance 1153 row190 x (advance 1151 row189 x (advance 1129 row188 x (advance 1123 row187 x (advance 1117 row186 x (advance 1109 row185 x (advance 1103 row184 x (advance 1097 row183 x (advance 1093 row182 x (advance 1091 row181 x (advance 1087 row180 x (advance 1069 row179 x (advance 1063 row178 x (advance 1061 row177 x (advance 1051 row176 x (advance 1049 row175 x (advance 1039 row174 x (advance 1033 row173 x (advance 1031 row172 x (advance 1021 row171 x (advance 1019 row170 x (advance 1013 row169 x (advance 1009 row168 x (v))))))))))))))))))))))))
private theorem extend192 {x u v : ℕ} (h : row168 x = u) (k : block192 x u = v) :
    row192 x = v := (congrArg (block192 x) h).trans k

private def block216 (x v : ℕ) :=
  advance 1321 row215 x (advance 1319 row214 x (advance 1307 row213 x (advance 1303 row212 x (advance 1301 row211 x (advance 1297 row210 x (advance 1291 row209 x (advance 1289 row208 x (advance 1283 row207 x (advance 1279 row206 x (advance 1277 row205 x (advance 1259 row204 x (advance 1249 row203 x (advance 1237 row202 x (advance 1231 row201 x (advance 1229 row200 x (advance 1223 row199 x (advance 1217 row198 x (advance 1213 row197 x (advance 1201 row196 x (advance 1193 row195 x (advance 1187 row194 x (advance 1181 row193 x (advance 1171 row192 x (v))))))))))))))))))))))))
private theorem extend216 {x u v : ℕ} (h : row192 x = u) (k : block216 x u = v) :
    row216 x = v := (congrArg (block216 x) h).trans k

private def block240 (x v : ℕ) :=
  advance 1511 row239 x (advance 1499 row238 x (advance 1493 row237 x (advance 1489 row236 x (advance 1487 row235 x (advance 1483 row234 x (advance 1481 row233 x (advance 1471 row232 x (advance 1459 row231 x (advance 1453 row230 x (advance 1451 row229 x (advance 1447 row228 x (advance 1439 row227 x (advance 1433 row226 x (advance 1429 row225 x (advance 1427 row224 x (advance 1423 row223 x (advance 1409 row222 x (advance 1399 row221 x (advance 1381 row220 x (advance 1373 row219 x (advance 1367 row218 x (advance 1361 row217 x (advance 1327 row216 x (v))))))))))))))))))))))))
private theorem extend240 {x u v : ℕ} (h : row216 x = u) (k : block240 x u = v) :
    row240 x = v := (congrArg (block240 x) h).trans k

private def block264 (x v : ℕ) :=
  advance 1693 row263 x (advance 1669 row262 x (advance 1667 row261 x (advance 1663 row260 x (advance 1657 row259 x (advance 1637 row258 x (advance 1627 row257 x (advance 1621 row256 x (advance 1619 row255 x (advance 1613 row254 x (advance 1609 row253 x (advance 1607 row252 x (advance 1601 row251 x (advance 1597 row250 x (advance 1583 row249 x (advance 1579 row248 x (advance 1571 row247 x (advance 1567 row246 x (advance 1559 row245 x (advance 1553 row244 x (advance 1549 row243 x (advance 1543 row242 x (advance 1531 row241 x (advance 1523 row240 x (v))))))))))))))))))))))))
private theorem extend264 {x u v : ℕ} (h : row240 x = u) (k : block264 x u = v) :
    row264 x = v := (congrArg (block264 x) h).trans k

private def block288 (x v : ℕ) :=
  advance 1877 row287 x (advance 1873 row286 x (advance 1871 row285 x (advance 1867 row284 x (advance 1861 row283 x (advance 1847 row282 x (advance 1831 row281 x (advance 1823 row280 x (advance 1811 row279 x (advance 1801 row278 x (advance 1789 row277 x (advance 1787 row276 x (advance 1783 row275 x (advance 1777 row274 x (advance 1759 row273 x (advance 1753 row272 x (advance 1747 row271 x (advance 1741 row270 x (advance 1733 row269 x (advance 1723 row268 x (advance 1721 row267 x (advance 1709 row266 x (advance 1699 row265 x (advance 1697 row264 x (v))))))))))))))))))))))))
private theorem extend288 {x u v : ℕ} (h : row264 x = u) (k : block288 x u = v) :
    row288 x = v := (congrArg (block288 x) h).trans k

private def block312 (x v : ℕ) :=
  advance 2069 row311 x (advance 2063 row310 x (advance 2053 row309 x (advance 2039 row308 x (advance 2029 row307 x (advance 2027 row306 x (advance 2017 row305 x (advance 2011 row304 x (advance 2003 row303 x (advance 1999 row302 x (advance 1997 row301 x (advance 1993 row300 x (advance 1987 row299 x (advance 1979 row298 x (advance 1973 row297 x (advance 1951 row296 x (advance 1949 row295 x (advance 1933 row294 x (advance 1931 row293 x (advance 1913 row292 x (advance 1907 row291 x (advance 1901 row290 x (advance 1889 row289 x (advance 1879 row288 x (v))))))))))))))))))))))))
private theorem extend312 {x u v : ℕ} (h : row288 x = u) (k : block312 x u = v) :
    row312 x = v := (congrArg (block312 x) h).trans k

private def block336 (x v : ℕ) :=
  advance 2267 row335 x (advance 2251 row334 x (advance 2243 row333 x (advance 2239 row332 x (advance 2237 row331 x (advance 2221 row330 x (advance 2213 row329 x (advance 2207 row328 x (advance 2203 row327 x (advance 2179 row326 x (advance 2161 row325 x (advance 2153 row324 x (advance 2143 row323 x (advance 2141 row322 x (advance 2137 row321 x (advance 2131 row320 x (advance 2129 row319 x (advance 2113 row318 x (advance 2111 row317 x (advance 2099 row316 x (advance 2089 row315 x (advance 2087 row314 x (advance 2083 row313 x (advance 2081 row312 x (v))))))))))))))))))))))))
private theorem extend336 {x u v : ℕ} (h : row312 x = u) (k : block336 x u = v) :
    row336 x = v := (congrArg (block336 x) h).trans k

private def block360 (x v : ℕ) :=
  advance 2423 row359 x (advance 2417 row358 x (advance 2411 row357 x (advance 2399 row356 x (advance 2393 row355 x (advance 2389 row354 x (advance 2383 row353 x (advance 2381 row352 x (advance 2377 row351 x (advance 2371 row350 x (advance 2357 row349 x (advance 2351 row348 x (advance 2347 row347 x (advance 2341 row346 x (advance 2339 row345 x (advance 2333 row344 x (advance 2311 row343 x (advance 2309 row342 x (advance 2297 row341 x (advance 2293 row340 x (advance 2287 row339 x (advance 2281 row338 x (advance 2273 row337 x (advance 2269 row336 x (v))))))))))))))))))))))))
private theorem extend360 {x u v : ℕ} (h : row336 x = u) (k : block360 x u = v) :
    row360 x = v := (congrArg (block360 x) h).trans k

private def block384 (x v : ℕ) :=
  advance 2657 row383 x (advance 2647 row382 x (advance 2633 row381 x (advance 2621 row380 x (advance 2617 row379 x (advance 2609 row378 x (advance 2593 row377 x (advance 2591 row376 x (advance 2579 row375 x (advance 2557 row374 x (advance 2551 row373 x (advance 2549 row372 x (advance 2543 row371 x (advance 2539 row370 x (advance 2531 row369 x (advance 2521 row368 x (advance 2503 row367 x (advance 2477 row366 x (advance 2473 row365 x (advance 2467 row364 x (advance 2459 row363 x (advance 2447 row362 x (advance 2441 row361 x (advance 2437 row360 x (v))))))))))))))))))))))))
private theorem extend384 {x u v : ℕ} (h : row360 x = u) (k : block384 x u = v) :
    row384 x = v := (congrArg (block384 x) h).trans k

private def block408 (x v : ℕ) :=
  advance 2801 row407 x (advance 2797 row406 x (advance 2791 row405 x (advance 2789 row404 x (advance 2777 row403 x (advance 2767 row402 x (advance 2753 row401 x (advance 2749 row400 x (advance 2741 row399 x (advance 2731 row398 x (advance 2729 row397 x (advance 2719 row396 x (advance 2713 row395 x (advance 2711 row394 x (advance 2707 row393 x (advance 2699 row392 x (advance 2693 row391 x (advance 2689 row390 x (advance 2687 row389 x (advance 2683 row388 x (advance 2677 row387 x (advance 2671 row386 x (advance 2663 row385 x (advance 2659 row384 x (v))))))))))))))))))))))))
private theorem extend408 {x u v : ℕ} (h : row384 x = u) (k : block408 x u = v) :
    row408 x = v := (congrArg (block408 x) h).trans k

private def block432 (x v : ℕ) :=
  advance 3011 row431 x (advance 3001 row430 x (advance 2999 row429 x (advance 2971 row428 x (advance 2969 row427 x (advance 2963 row426 x (advance 2957 row425 x (advance 2953 row424 x (advance 2939 row423 x (advance 2927 row422 x (advance 2917 row421 x (advance 2909 row420 x (advance 2903 row419 x (advance 2897 row418 x (advance 2887 row417 x (advance 2879 row416 x (advance 2861 row415 x (advance 2857 row414 x (advance 2851 row413 x (advance 2843 row412 x (advance 2837 row411 x (advance 2833 row410 x (advance 2819 row409 x (advance 2803 row408 x (v))))))))))))))))))))))))
private theorem extend432 {x u v : ℕ} (h : row408 x = u) (k : block432 x u = v) :
    row432 x = v := (congrArg (block432 x) h).trans k

private def block449 (x v : ℕ) :=
  advance 3169 row448 x (advance 3167 row447 x (advance 3163 row446 x (advance 3137 row445 x (advance 3121 row444 x (advance 3119 row443 x (advance 3109 row442 x (advance 3089 row441 x (advance 3083 row440 x (advance 3079 row439 x (advance 3067 row438 x (advance 3061 row437 x (advance 3049 row436 x (advance 3041 row435 x (advance 3037 row434 x (advance 3023 row433 x (advance 3019 row432 x (v)))))))))))))))))
private theorem extend449 {x u v : ℕ} (h : row432 x = u) (k : block449 x u = v) :
    row449 x = v := (congrArg (block449 x) h).trans k


private theorem rank_large {x v : ℕ} (hx : 3181 < x) (h : row449 (x-1) = v) :
    rank x = v+448 := by simp [rank, Nat.not_le_of_gt hx, h]

private abbrev HasWitness (n : ℕ) := ∃ m : ℕ, 0 < m ∧ m+n ∣ prime m ^ 2 + prime n ^ 2

private theorem certify (n m p q : ℕ)
    (h : 0 < m ∧ p < 10118761 ∧ q < 10118761 ∧ primeTest p = true ∧ primeTest q = true ∧
      rank p = n-1 ∧ m+n ∣ q^2 + p^2) (hq : rank q = m-1) : HasWitness n := by
  obtain ⟨hm, hpB, hqB, hp, hpq, hpn, hd⟩ := h
  have a : prime n = p := by
    rw [prime, ← hpn, rank_correct _ hpB.le]
    exact Nat.nth_count (primeTest_sound hpB hp)
  have b : prime m = q := by
    rw [prime, ← hq, rank_correct _ hqB.le]
    exact Nat.nth_count (primeTest_sound hqB hpq)
  exact ⟨m, hm, by rwa [a, b]⟩

private def Covers (a b : ℕ) := ∀ n, a ≤ n → n < b → HasWitness n

private theorem empty (a : ℕ) : Covers a a := by
  intro n h₁ h₂
  omega

private theorem cons {a b : ℕ} (ha : HasWitness a) (ht : Covers (a+1) b) : Covers a b := by
  intro n hn hb
  rcases Nat.eq_or_lt_of_le hn with e | h
  · exact e ▸ ha
  · exact ht n h hb

private theorem join {a b c : ℕ} (hl : Covers a b) (hr : Covers b c) : Covers a c := by
  intro n ha hc
  by_cases hn : n < b
  · exact hl n ha hn
  · exact hr n (by omega) hc

set_option maxHeartbeats 3000000 in
private theorem count203857 : row449 203856 = 17842 := by
  have h24 : row24 203856 = 24663 := by decide +kernel
  have h48 : row48 203856 = 20109 := extend48 (x := 203856) (u := 24663) h24 (by decide +kernel)
  have h72 : row72 203856 = 18450 := extend72 (x := 203856) (u := 20109) h48 (by decide +kernel)
  have h96 : row96 203856 = 18195 := extend96 (x := 203856) (u := 18450) h72 (by decide +kernel)
  have h120 : row120 203856 = 18171 := extend120 (x := 203856) (u := 18195) h96 (by decide +kernel)
  have h144 : row144 203856 = 18147 := extend144 (x := 203856) (u := 18171) h120 (by decide +kernel)
  have h168 : row168 203856 = 18123 := extend168 (x := 203856) (u := 18147) h144 (by decide +kernel)
  have h192 : row192 203856 = 18099 := extend192 (x := 203856) (u := 18123) h168 (by decide +kernel)
  have h216 : row216 203856 = 18075 := extend216 (x := 203856) (u := 18099) h192 (by decide +kernel)
  have h240 : row240 203856 = 18051 := extend240 (x := 203856) (u := 18075) h216 (by decide +kernel)
  have h264 : row264 203856 = 18027 := extend264 (x := 203856) (u := 18051) h240 (by decide +kernel)
  have h288 : row288 203856 = 18003 := extend288 (x := 203856) (u := 18027) h264 (by decide +kernel)
  have h312 : row312 203856 = 17979 := extend312 (x := 203856) (u := 18003) h288 (by decide +kernel)
  have h336 : row336 203856 = 17955 := extend336 (x := 203856) (u := 17979) h312 (by decide +kernel)
  have h360 : row360 203856 = 17931 := extend360 (x := 203856) (u := 17955) h336 (by decide +kernel)
  have h384 : row384 203856 = 17907 := extend384 (x := 203856) (u := 17931) h360 (by decide +kernel)
  have h408 : row408 203856 = 17883 := extend408 (x := 203856) (u := 17907) h384 (by decide +kernel)
  have h432 : row432 203856 = 17859 := extend432 (x := 203856) (u := 17883) h408 (by decide +kernel)
  have h449 : row449 203856 = 17842 := extend449 (x := 203856) (u := 17859) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count212593 : row449 212592 = 18569 := by
  have h24 : row24 212592 = 25739 := by decide +kernel
  have h48 : row48 212592 = 20995 := extend48 (x := 212592) (u := 25739) h24 (by decide +kernel)
  have h72 : row72 212592 = 19227 := extend72 (x := 212592) (u := 20995) h48 (by decide +kernel)
  have h96 : row96 212592 = 18922 := extend96 (x := 212592) (u := 19227) h72 (by decide +kernel)
  have h120 : row120 212592 = 18898 := extend120 (x := 212592) (u := 18922) h96 (by decide +kernel)
  have h144 : row144 212592 = 18874 := extend144 (x := 212592) (u := 18898) h120 (by decide +kernel)
  have h168 : row168 212592 = 18850 := extend168 (x := 212592) (u := 18874) h144 (by decide +kernel)
  have h192 : row192 212592 = 18826 := extend192 (x := 212592) (u := 18850) h168 (by decide +kernel)
  have h216 : row216 212592 = 18802 := extend216 (x := 212592) (u := 18826) h192 (by decide +kernel)
  have h240 : row240 212592 = 18778 := extend240 (x := 212592) (u := 18802) h216 (by decide +kernel)
  have h264 : row264 212592 = 18754 := extend264 (x := 212592) (u := 18778) h240 (by decide +kernel)
  have h288 : row288 212592 = 18730 := extend288 (x := 212592) (u := 18754) h264 (by decide +kernel)
  have h312 : row312 212592 = 18706 := extend312 (x := 212592) (u := 18730) h288 (by decide +kernel)
  have h336 : row336 212592 = 18682 := extend336 (x := 212592) (u := 18706) h312 (by decide +kernel)
  have h360 : row360 212592 = 18658 := extend360 (x := 212592) (u := 18682) h336 (by decide +kernel)
  have h384 : row384 212592 = 18634 := extend384 (x := 212592) (u := 18658) h360 (by decide +kernel)
  have h408 : row408 212592 = 18610 := extend408 (x := 212592) (u := 18634) h384 (by decide +kernel)
  have h432 : row432 212592 = 18586 := extend432 (x := 212592) (u := 18610) h408 (by decide +kernel)
  have h449 : row449 212592 = 18569 := extend449 (x := 212592) (u := 18586) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count218941 : row449 218940 = 19071 := by
  have h24 : row24 218940 = 26511 := by decide +kernel
  have h48 : row48 218940 = 21618 := extend48 (x := 218940) (u := 26511) h24 (by decide +kernel)
  have h72 : row72 218940 = 19769 := extend72 (x := 218940) (u := 21618) h48 (by decide +kernel)
  have h96 : row96 218940 = 19424 := extend96 (x := 218940) (u := 19769) h72 (by decide +kernel)
  have h120 : row120 218940 = 19400 := extend120 (x := 218940) (u := 19424) h96 (by decide +kernel)
  have h144 : row144 218940 = 19376 := extend144 (x := 218940) (u := 19400) h120 (by decide +kernel)
  have h168 : row168 218940 = 19352 := extend168 (x := 218940) (u := 19376) h144 (by decide +kernel)
  have h192 : row192 218940 = 19328 := extend192 (x := 218940) (u := 19352) h168 (by decide +kernel)
  have h216 : row216 218940 = 19304 := extend216 (x := 218940) (u := 19328) h192 (by decide +kernel)
  have h240 : row240 218940 = 19280 := extend240 (x := 218940) (u := 19304) h216 (by decide +kernel)
  have h264 : row264 218940 = 19256 := extend264 (x := 218940) (u := 19280) h240 (by decide +kernel)
  have h288 : row288 218940 = 19232 := extend288 (x := 218940) (u := 19256) h264 (by decide +kernel)
  have h312 : row312 218940 = 19208 := extend312 (x := 218940) (u := 19232) h288 (by decide +kernel)
  have h336 : row336 218940 = 19184 := extend336 (x := 218940) (u := 19208) h312 (by decide +kernel)
  have h360 : row360 218940 = 19160 := extend360 (x := 218940) (u := 19184) h336 (by decide +kernel)
  have h384 : row384 218940 = 19136 := extend384 (x := 218940) (u := 19160) h360 (by decide +kernel)
  have h408 : row408 218940 = 19112 := extend408 (x := 218940) (u := 19136) h384 (by decide +kernel)
  have h432 : row432 218940 = 19088 := extend432 (x := 218940) (u := 19112) h408 (by decide +kernel)
  have h449 : row449 218940 = 19071 := extend449 (x := 218940) (u := 19088) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count239611 : row449 239610 = 20742 := by
  have h24 : row24 239610 = 29043 := by decide +kernel
  have h48 : row48 239610 = 23693 := extend48 (x := 239610) (u := 29043) h24 (by decide +kernel)
  have h72 : row72 239610 = 21584 := extend72 (x := 239610) (u := 23693) h48 (by decide +kernel)
  have h96 : row96 239610 = 21095 := extend96 (x := 239610) (u := 21584) h72 (by decide +kernel)
  have h120 : row120 239610 = 21071 := extend120 (x := 239610) (u := 21095) h96 (by decide +kernel)
  have h144 : row144 239610 = 21047 := extend144 (x := 239610) (u := 21071) h120 (by decide +kernel)
  have h168 : row168 239610 = 21023 := extend168 (x := 239610) (u := 21047) h144 (by decide +kernel)
  have h192 : row192 239610 = 20999 := extend192 (x := 239610) (u := 21023) h168 (by decide +kernel)
  have h216 : row216 239610 = 20975 := extend216 (x := 239610) (u := 20999) h192 (by decide +kernel)
  have h240 : row240 239610 = 20951 := extend240 (x := 239610) (u := 20975) h216 (by decide +kernel)
  have h264 : row264 239610 = 20927 := extend264 (x := 239610) (u := 20951) h240 (by decide +kernel)
  have h288 : row288 239610 = 20903 := extend288 (x := 239610) (u := 20927) h264 (by decide +kernel)
  have h312 : row312 239610 = 20879 := extend312 (x := 239610) (u := 20903) h288 (by decide +kernel)
  have h336 : row336 239610 = 20855 := extend336 (x := 239610) (u := 20879) h312 (by decide +kernel)
  have h360 : row360 239610 = 20831 := extend360 (x := 239610) (u := 20855) h336 (by decide +kernel)
  have h384 : row384 239610 = 20807 := extend384 (x := 239610) (u := 20831) h360 (by decide +kernel)
  have h408 : row408 239610 = 20783 := extend408 (x := 239610) (u := 20807) h384 (by decide +kernel)
  have h432 : row432 239610 = 20759 := extend432 (x := 239610) (u := 20783) h408 (by decide +kernel)
  have h449 : row449 239610 = 20742 := extend449 (x := 239610) (u := 20759) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count241771 : row449 241770 = 20918 := by
  have h24 : row24 241770 = 29310 := by decide +kernel
  have h48 : row48 241770 = 23917 := extend48 (x := 241770) (u := 29310) h24 (by decide +kernel)
  have h72 : row72 241770 = 21781 := extend72 (x := 241770) (u := 23917) h48 (by decide +kernel)
  have h96 : row96 241770 = 21271 := extend96 (x := 241770) (u := 21781) h72 (by decide +kernel)
  have h120 : row120 241770 = 21247 := extend120 (x := 241770) (u := 21271) h96 (by decide +kernel)
  have h144 : row144 241770 = 21223 := extend144 (x := 241770) (u := 21247) h120 (by decide +kernel)
  have h168 : row168 241770 = 21199 := extend168 (x := 241770) (u := 21223) h144 (by decide +kernel)
  have h192 : row192 241770 = 21175 := extend192 (x := 241770) (u := 21199) h168 (by decide +kernel)
  have h216 : row216 241770 = 21151 := extend216 (x := 241770) (u := 21175) h192 (by decide +kernel)
  have h240 : row240 241770 = 21127 := extend240 (x := 241770) (u := 21151) h216 (by decide +kernel)
  have h264 : row264 241770 = 21103 := extend264 (x := 241770) (u := 21127) h240 (by decide +kernel)
  have h288 : row288 241770 = 21079 := extend288 (x := 241770) (u := 21103) h264 (by decide +kernel)
  have h312 : row312 241770 = 21055 := extend312 (x := 241770) (u := 21079) h288 (by decide +kernel)
  have h336 : row336 241770 = 21031 := extend336 (x := 241770) (u := 21055) h312 (by decide +kernel)
  have h360 : row360 241770 = 21007 := extend360 (x := 241770) (u := 21031) h336 (by decide +kernel)
  have h384 : row384 241770 = 20983 := extend384 (x := 241770) (u := 21007) h360 (by decide +kernel)
  have h408 : row408 241770 = 20959 := extend408 (x := 241770) (u := 20983) h384 (by decide +kernel)
  have h432 : row432 241770 = 20935 := extend432 (x := 241770) (u := 20959) h408 (by decide +kernel)
  have h449 : row449 241770 = 20918 := extend449 (x := 241770) (u := 20935) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count243769 : row449 243768 = 21079 := by
  have h24 : row24 243768 = 29553 := by decide +kernel
  have h48 : row48 243768 = 24115 := extend48 (x := 243768) (u := 29553) h24 (by decide +kernel)
  have h72 : row72 243768 = 21957 := extend72 (x := 243768) (u := 24115) h48 (by decide +kernel)
  have h96 : row96 243768 = 21432 := extend96 (x := 243768) (u := 21957) h72 (by decide +kernel)
  have h120 : row120 243768 = 21408 := extend120 (x := 243768) (u := 21432) h96 (by decide +kernel)
  have h144 : row144 243768 = 21384 := extend144 (x := 243768) (u := 21408) h120 (by decide +kernel)
  have h168 : row168 243768 = 21360 := extend168 (x := 243768) (u := 21384) h144 (by decide +kernel)
  have h192 : row192 243768 = 21336 := extend192 (x := 243768) (u := 21360) h168 (by decide +kernel)
  have h216 : row216 243768 = 21312 := extend216 (x := 243768) (u := 21336) h192 (by decide +kernel)
  have h240 : row240 243768 = 21288 := extend240 (x := 243768) (u := 21312) h216 (by decide +kernel)
  have h264 : row264 243768 = 21264 := extend264 (x := 243768) (u := 21288) h240 (by decide +kernel)
  have h288 : row288 243768 = 21240 := extend288 (x := 243768) (u := 21264) h264 (by decide +kernel)
  have h312 : row312 243768 = 21216 := extend312 (x := 243768) (u := 21240) h288 (by decide +kernel)
  have h336 : row336 243768 = 21192 := extend336 (x := 243768) (u := 21216) h312 (by decide +kernel)
  have h360 : row360 243768 = 21168 := extend360 (x := 243768) (u := 21192) h336 (by decide +kernel)
  have h384 : row384 243768 = 21144 := extend384 (x := 243768) (u := 21168) h360 (by decide +kernel)
  have h408 : row408 243768 = 21120 := extend408 (x := 243768) (u := 21144) h384 (by decide +kernel)
  have h432 : row432 243768 = 21096 := extend432 (x := 243768) (u := 21120) h408 (by decide +kernel)
  have h449 : row449 243768 = 21079 := extend449 (x := 243768) (u := 21096) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count257497 : row449 257496 = 22189 := by
  have h24 : row24 257496 = 31240 := by decide +kernel
  have h48 : row48 257496 = 25505 := extend48 (x := 257496) (u := 31240) h24 (by decide +kernel)
  have h72 : row72 257496 = 23179 := extend72 (x := 257496) (u := 25505) h48 (by decide +kernel)
  have h96 : row96 257496 = 22542 := extend96 (x := 257496) (u := 23179) h72 (by decide +kernel)
  have h120 : row120 257496 = 22518 := extend120 (x := 257496) (u := 22542) h96 (by decide +kernel)
  have h144 : row144 257496 = 22494 := extend144 (x := 257496) (u := 22518) h120 (by decide +kernel)
  have h168 : row168 257496 = 22470 := extend168 (x := 257496) (u := 22494) h144 (by decide +kernel)
  have h192 : row192 257496 = 22446 := extend192 (x := 257496) (u := 22470) h168 (by decide +kernel)
  have h216 : row216 257496 = 22422 := extend216 (x := 257496) (u := 22446) h192 (by decide +kernel)
  have h240 : row240 257496 = 22398 := extend240 (x := 257496) (u := 22422) h216 (by decide +kernel)
  have h264 : row264 257496 = 22374 := extend264 (x := 257496) (u := 22398) h240 (by decide +kernel)
  have h288 : row288 257496 = 22350 := extend288 (x := 257496) (u := 22374) h264 (by decide +kernel)
  have h312 : row312 257496 = 22326 := extend312 (x := 257496) (u := 22350) h288 (by decide +kernel)
  have h336 : row336 257496 = 22302 := extend336 (x := 257496) (u := 22326) h312 (by decide +kernel)
  have h360 : row360 257496 = 22278 := extend360 (x := 257496) (u := 22302) h336 (by decide +kernel)
  have h384 : row384 257496 = 22254 := extend384 (x := 257496) (u := 22278) h360 (by decide +kernel)
  have h408 : row408 257496 = 22230 := extend408 (x := 257496) (u := 22254) h384 (by decide +kernel)
  have h432 : row432 257496 = 22206 := extend432 (x := 257496) (u := 22230) h408 (by decide +kernel)
  have h449 : row449 257496 = 22189 := extend449 (x := 257496) (u := 22206) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count282143 : row449 282142 = 24168 := by
  have h24 : row24 282142 = 34265 := by decide +kernel
  have h48 : row48 282142 = 27997 := extend48 (x := 282142) (u := 34265) h24 (by decide +kernel)
  have h72 : row72 282142 = 25378 := extend72 (x := 282142) (u := 27997) h48 (by decide +kernel)
  have h96 : row96 282142 = 24530 := extend96 (x := 282142) (u := 25378) h72 (by decide +kernel)
  have h120 : row120 282142 = 24497 := extend120 (x := 282142) (u := 24530) h96 (by decide +kernel)
  have h144 : row144 282142 = 24473 := extend144 (x := 282142) (u := 24497) h120 (by decide +kernel)
  have h168 : row168 282142 = 24449 := extend168 (x := 282142) (u := 24473) h144 (by decide +kernel)
  have h192 : row192 282142 = 24425 := extend192 (x := 282142) (u := 24449) h168 (by decide +kernel)
  have h216 : row216 282142 = 24401 := extend216 (x := 282142) (u := 24425) h192 (by decide +kernel)
  have h240 : row240 282142 = 24377 := extend240 (x := 282142) (u := 24401) h216 (by decide +kernel)
  have h264 : row264 282142 = 24353 := extend264 (x := 282142) (u := 24377) h240 (by decide +kernel)
  have h288 : row288 282142 = 24329 := extend288 (x := 282142) (u := 24353) h264 (by decide +kernel)
  have h312 : row312 282142 = 24305 := extend312 (x := 282142) (u := 24329) h288 (by decide +kernel)
  have h336 : row336 282142 = 24281 := extend336 (x := 282142) (u := 24305) h312 (by decide +kernel)
  have h360 : row360 282142 = 24257 := extend360 (x := 282142) (u := 24281) h336 (by decide +kernel)
  have h384 : row384 282142 = 24233 := extend384 (x := 282142) (u := 24257) h360 (by decide +kernel)
  have h408 : row408 282142 = 24209 := extend408 (x := 282142) (u := 24233) h384 (by decide +kernel)
  have h432 : row432 282142 = 24185 := extend432 (x := 282142) (u := 24209) h408 (by decide +kernel)
  have h449 : row449 282142 = 24168 := extend449 (x := 282142) (u := 24185) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count296129 : row449 296128 = 25252 := by
  have h24 : row24 296128 = 35968 := by decide +kernel
  have h48 : row48 296128 = 29392 := extend48 (x := 296128) (u := 35968) h24 (by decide +kernel)
  have h72 : row72 296128 = 26600 := extend72 (x := 296128) (u := 29392) h48 (by decide +kernel)
  have h96 : row96 296128 = 25628 := extend96 (x := 296128) (u := 26600) h72 (by decide +kernel)
  have h120 : row120 296128 = 25581 := extend120 (x := 296128) (u := 25628) h96 (by decide +kernel)
  have h144 : row144 296128 = 25557 := extend144 (x := 296128) (u := 25581) h120 (by decide +kernel)
  have h168 : row168 296128 = 25533 := extend168 (x := 296128) (u := 25557) h144 (by decide +kernel)
  have h192 : row192 296128 = 25509 := extend192 (x := 296128) (u := 25533) h168 (by decide +kernel)
  have h216 : row216 296128 = 25485 := extend216 (x := 296128) (u := 25509) h192 (by decide +kernel)
  have h240 : row240 296128 = 25461 := extend240 (x := 296128) (u := 25485) h216 (by decide +kernel)
  have h264 : row264 296128 = 25437 := extend264 (x := 296128) (u := 25461) h240 (by decide +kernel)
  have h288 : row288 296128 = 25413 := extend288 (x := 296128) (u := 25437) h264 (by decide +kernel)
  have h312 : row312 296128 = 25389 := extend312 (x := 296128) (u := 25413) h288 (by decide +kernel)
  have h336 : row336 296128 = 25365 := extend336 (x := 296128) (u := 25389) h312 (by decide +kernel)
  have h360 : row360 296128 = 25341 := extend360 (x := 296128) (u := 25365) h336 (by decide +kernel)
  have h384 : row384 296128 = 25317 := extend384 (x := 296128) (u := 25341) h360 (by decide +kernel)
  have h408 : row408 296128 = 25293 := extend408 (x := 296128) (u := 25317) h384 (by decide +kernel)
  have h432 : row432 296128 = 25269 := extend432 (x := 296128) (u := 25293) h408 (by decide +kernel)
  have h449 : row449 296128 = 25252 := extend449 (x := 296128) (u := 25269) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count301933 : row449 301932 = 25709 := by
  have h24 : row24 301932 = 36673 := by decide +kernel
  have h48 : row48 301932 = 29978 := extend48 (x := 301932) (u := 36673) h24 (by decide +kernel)
  have h72 : row72 301932 = 27113 := extend72 (x := 301932) (u := 29978) h48 (by decide +kernel)
  have h96 : row96 301932 = 26095 := extend96 (x := 301932) (u := 27113) h72 (by decide +kernel)
  have h120 : row120 301932 = 26038 := extend120 (x := 301932) (u := 26095) h96 (by decide +kernel)
  have h144 : row144 301932 = 26014 := extend144 (x := 301932) (u := 26038) h120 (by decide +kernel)
  have h168 : row168 301932 = 25990 := extend168 (x := 301932) (u := 26014) h144 (by decide +kernel)
  have h192 : row192 301932 = 25966 := extend192 (x := 301932) (u := 25990) h168 (by decide +kernel)
  have h216 : row216 301932 = 25942 := extend216 (x := 301932) (u := 25966) h192 (by decide +kernel)
  have h240 : row240 301932 = 25918 := extend240 (x := 301932) (u := 25942) h216 (by decide +kernel)
  have h264 : row264 301932 = 25894 := extend264 (x := 301932) (u := 25918) h240 (by decide +kernel)
  have h288 : row288 301932 = 25870 := extend288 (x := 301932) (u := 25894) h264 (by decide +kernel)
  have h312 : row312 301932 = 25846 := extend312 (x := 301932) (u := 25870) h288 (by decide +kernel)
  have h336 : row336 301932 = 25822 := extend336 (x := 301932) (u := 25846) h312 (by decide +kernel)
  have h360 : row360 301932 = 25798 := extend360 (x := 301932) (u := 25822) h336 (by decide +kernel)
  have h384 : row384 301932 = 25774 := extend384 (x := 301932) (u := 25798) h360 (by decide +kernel)
  have h408 : row408 301932 = 25750 := extend408 (x := 301932) (u := 25774) h384 (by decide +kernel)
  have h432 : row432 301932 = 25726 := extend432 (x := 301932) (u := 25750) h408 (by decide +kernel)
  have h449 : row449 301932 = 25709 := extend449 (x := 301932) (u := 25726) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count307969 : row449 307968 = 26195 := by
  have h24 : row24 307968 = 37422 := by decide +kernel
  have h48 : row48 307968 = 30597 := extend48 (x := 307968) (u := 37422) h24 (by decide +kernel)
  have h72 : row72 307968 = 27662 := extend72 (x := 307968) (u := 30597) h48 (by decide +kernel)
  have h96 : row96 307968 = 26589 := extend96 (x := 307968) (u := 27662) h72 (by decide +kernel)
  have h120 : row120 307968 = 26524 := extend120 (x := 307968) (u := 26589) h96 (by decide +kernel)
  have h144 : row144 307968 = 26500 := extend144 (x := 307968) (u := 26524) h120 (by decide +kernel)
  have h168 : row168 307968 = 26476 := extend168 (x := 307968) (u := 26500) h144 (by decide +kernel)
  have h192 : row192 307968 = 26452 := extend192 (x := 307968) (u := 26476) h168 (by decide +kernel)
  have h216 : row216 307968 = 26428 := extend216 (x := 307968) (u := 26452) h192 (by decide +kernel)
  have h240 : row240 307968 = 26404 := extend240 (x := 307968) (u := 26428) h216 (by decide +kernel)
  have h264 : row264 307968 = 26380 := extend264 (x := 307968) (u := 26404) h240 (by decide +kernel)
  have h288 : row288 307968 = 26356 := extend288 (x := 307968) (u := 26380) h264 (by decide +kernel)
  have h312 : row312 307968 = 26332 := extend312 (x := 307968) (u := 26356) h288 (by decide +kernel)
  have h336 : row336 307968 = 26308 := extend336 (x := 307968) (u := 26332) h312 (by decide +kernel)
  have h360 : row360 307968 = 26284 := extend360 (x := 307968) (u := 26308) h336 (by decide +kernel)
  have h384 : row384 307968 = 26260 := extend384 (x := 307968) (u := 26284) h360 (by decide +kernel)
  have h408 : row408 307968 = 26236 := extend408 (x := 307968) (u := 26260) h384 (by decide +kernel)
  have h432 : row432 307968 = 26212 := extend432 (x := 307968) (u := 26236) h408 (by decide +kernel)
  have h449 : row449 307968 = 26195 := extend449 (x := 307968) (u := 26212) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count311183 : row449 311182 = 26443 := by
  have h24 : row24 311182 = 37808 := by decide +kernel
  have h48 : row48 311182 = 30915 := extend48 (x := 311182) (u := 37808) h24 (by decide +kernel)
  have h72 : row72 311182 = 27939 := extend72 (x := 311182) (u := 30915) h48 (by decide +kernel)
  have h96 : row96 311182 = 26842 := extend96 (x := 311182) (u := 27939) h72 (by decide +kernel)
  have h120 : row120 311182 = 26772 := extend120 (x := 311182) (u := 26842) h96 (by decide +kernel)
  have h144 : row144 311182 = 26748 := extend144 (x := 311182) (u := 26772) h120 (by decide +kernel)
  have h168 : row168 311182 = 26724 := extend168 (x := 311182) (u := 26748) h144 (by decide +kernel)
  have h192 : row192 311182 = 26700 := extend192 (x := 311182) (u := 26724) h168 (by decide +kernel)
  have h216 : row216 311182 = 26676 := extend216 (x := 311182) (u := 26700) h192 (by decide +kernel)
  have h240 : row240 311182 = 26652 := extend240 (x := 311182) (u := 26676) h216 (by decide +kernel)
  have h264 : row264 311182 = 26628 := extend264 (x := 311182) (u := 26652) h240 (by decide +kernel)
  have h288 : row288 311182 = 26604 := extend288 (x := 311182) (u := 26628) h264 (by decide +kernel)
  have h312 : row312 311182 = 26580 := extend312 (x := 311182) (u := 26604) h288 (by decide +kernel)
  have h336 : row336 311182 = 26556 := extend336 (x := 311182) (u := 26580) h312 (by decide +kernel)
  have h360 : row360 311182 = 26532 := extend360 (x := 311182) (u := 26556) h336 (by decide +kernel)
  have h384 : row384 311182 = 26508 := extend384 (x := 311182) (u := 26532) h360 (by decide +kernel)
  have h408 : row408 311182 = 26484 := extend408 (x := 311182) (u := 26508) h384 (by decide +kernel)
  have h432 : row432 311182 = 26460 := extend432 (x := 311182) (u := 26484) h408 (by decide +kernel)
  have h449 : row449 311182 = 26443 := extend449 (x := 311182) (u := 26460) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count315011 : row449 315010 = 26748 := by
  have h24 : row24 315010 = 38280 := by decide +kernel
  have h48 : row48 315010 = 31303 := extend48 (x := 315010) (u := 38280) h24 (by decide +kernel)
  have h72 : row72 315010 = 28286 := extend72 (x := 315010) (u := 31303) h48 (by decide +kernel)
  have h96 : row96 315010 = 27157 := extend96 (x := 315010) (u := 28286) h72 (by decide +kernel)
  have h120 : row120 315010 = 27077 := extend120 (x := 315010) (u := 27157) h96 (by decide +kernel)
  have h144 : row144 315010 = 27053 := extend144 (x := 315010) (u := 27077) h120 (by decide +kernel)
  have h168 : row168 315010 = 27029 := extend168 (x := 315010) (u := 27053) h144 (by decide +kernel)
  have h192 : row192 315010 = 27005 := extend192 (x := 315010) (u := 27029) h168 (by decide +kernel)
  have h216 : row216 315010 = 26981 := extend216 (x := 315010) (u := 27005) h192 (by decide +kernel)
  have h240 : row240 315010 = 26957 := extend240 (x := 315010) (u := 26981) h216 (by decide +kernel)
  have h264 : row264 315010 = 26933 := extend264 (x := 315010) (u := 26957) h240 (by decide +kernel)
  have h288 : row288 315010 = 26909 := extend288 (x := 315010) (u := 26933) h264 (by decide +kernel)
  have h312 : row312 315010 = 26885 := extend312 (x := 315010) (u := 26909) h288 (by decide +kernel)
  have h336 : row336 315010 = 26861 := extend336 (x := 315010) (u := 26885) h312 (by decide +kernel)
  have h360 : row360 315010 = 26837 := extend360 (x := 315010) (u := 26861) h336 (by decide +kernel)
  have h384 : row384 315010 = 26813 := extend384 (x := 315010) (u := 26837) h360 (by decide +kernel)
  have h408 : row408 315010 = 26789 := extend408 (x := 315010) (u := 26813) h384 (by decide +kernel)
  have h432 : row432 315010 = 26765 := extend432 (x := 315010) (u := 26789) h408 (by decide +kernel)
  have h449 : row449 315010 = 26748 := extend449 (x := 315010) (u := 26765) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count336689 : row449 336688 = 28482 := by
  have h24 : row24 336688 = 40941 := by decide +kernel
  have h48 : row48 336688 = 33518 := extend48 (x := 336688) (u := 40941) h24 (by decide +kernel)
  have h72 : row72 336688 = 30256 := extend72 (x := 336688) (u := 33518) h48 (by decide +kernel)
  have h96 : row96 336688 = 28949 := extend96 (x := 336688) (u := 30256) h72 (by decide +kernel)
  have h120 : row120 336688 = 28811 := extend120 (x := 336688) (u := 28949) h96 (by decide +kernel)
  have h144 : row144 336688 = 28787 := extend144 (x := 336688) (u := 28811) h120 (by decide +kernel)
  have h168 : row168 336688 = 28763 := extend168 (x := 336688) (u := 28787) h144 (by decide +kernel)
  have h192 : row192 336688 = 28739 := extend192 (x := 336688) (u := 28763) h168 (by decide +kernel)
  have h216 : row216 336688 = 28715 := extend216 (x := 336688) (u := 28739) h192 (by decide +kernel)
  have h240 : row240 336688 = 28691 := extend240 (x := 336688) (u := 28715) h216 (by decide +kernel)
  have h264 : row264 336688 = 28667 := extend264 (x := 336688) (u := 28691) h240 (by decide +kernel)
  have h288 : row288 336688 = 28643 := extend288 (x := 336688) (u := 28667) h264 (by decide +kernel)
  have h312 : row312 336688 = 28619 := extend312 (x := 336688) (u := 28643) h288 (by decide +kernel)
  have h336 : row336 336688 = 28595 := extend336 (x := 336688) (u := 28619) h312 (by decide +kernel)
  have h360 : row360 336688 = 28571 := extend360 (x := 336688) (u := 28595) h336 (by decide +kernel)
  have h384 : row384 336688 = 28547 := extend384 (x := 336688) (u := 28571) h360 (by decide +kernel)
  have h408 : row408 336688 = 28523 := extend408 (x := 336688) (u := 28547) h384 (by decide +kernel)
  have h432 : row432 336688 = 28499 := extend432 (x := 336688) (u := 28523) h408 (by decide +kernel)
  have h449 : row449 336688 = 28482 := extend449 (x := 336688) (u := 28499) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count337681 : row449 337680 = 28562 := by
  have h24 : row24 337680 = 41060 := by decide +kernel
  have h48 : row48 337680 = 33622 := extend48 (x := 337680) (u := 41060) h24 (by decide +kernel)
  have h72 : row72 337680 = 30345 := extend72 (x := 337680) (u := 33622) h48 (by decide +kernel)
  have h96 : row96 337680 = 29033 := extend96 (x := 337680) (u := 30345) h72 (by decide +kernel)
  have h120 : row120 337680 = 28891 := extend120 (x := 337680) (u := 29033) h96 (by decide +kernel)
  have h144 : row144 337680 = 28867 := extend144 (x := 337680) (u := 28891) h120 (by decide +kernel)
  have h168 : row168 337680 = 28843 := extend168 (x := 337680) (u := 28867) h144 (by decide +kernel)
  have h192 : row192 337680 = 28819 := extend192 (x := 337680) (u := 28843) h168 (by decide +kernel)
  have h216 : row216 337680 = 28795 := extend216 (x := 337680) (u := 28819) h192 (by decide +kernel)
  have h240 : row240 337680 = 28771 := extend240 (x := 337680) (u := 28795) h216 (by decide +kernel)
  have h264 : row264 337680 = 28747 := extend264 (x := 337680) (u := 28771) h240 (by decide +kernel)
  have h288 : row288 337680 = 28723 := extend288 (x := 337680) (u := 28747) h264 (by decide +kernel)
  have h312 : row312 337680 = 28699 := extend312 (x := 337680) (u := 28723) h288 (by decide +kernel)
  have h336 : row336 337680 = 28675 := extend336 (x := 337680) (u := 28699) h312 (by decide +kernel)
  have h360 : row360 337680 = 28651 := extend360 (x := 337680) (u := 28675) h336 (by decide +kernel)
  have h384 : row384 337680 = 28627 := extend384 (x := 337680) (u := 28651) h360 (by decide +kernel)
  have h408 : row408 337680 = 28603 := extend408 (x := 337680) (u := 28627) h384 (by decide +kernel)
  have h432 : row432 337680 = 28579 := extend432 (x := 337680) (u := 28603) h408 (by decide +kernel)
  have h449 : row449 337680 = 28562 := extend449 (x := 337680) (u := 28579) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count338269 : row449 338268 = 28610 := by
  have h24 : row24 338268 = 41135 := by decide +kernel
  have h48 : row48 338268 = 33682 := extend48 (x := 338268) (u := 41135) h24 (by decide +kernel)
  have h72 : row72 338268 = 30399 := extend72 (x := 338268) (u := 33682) h48 (by decide +kernel)
  have h96 : row96 338268 = 29082 := extend96 (x := 338268) (u := 30399) h72 (by decide +kernel)
  have h120 : row120 338268 = 28939 := extend120 (x := 338268) (u := 29082) h96 (by decide +kernel)
  have h144 : row144 338268 = 28915 := extend144 (x := 338268) (u := 28939) h120 (by decide +kernel)
  have h168 : row168 338268 = 28891 := extend168 (x := 338268) (u := 28915) h144 (by decide +kernel)
  have h192 : row192 338268 = 28867 := extend192 (x := 338268) (u := 28891) h168 (by decide +kernel)
  have h216 : row216 338268 = 28843 := extend216 (x := 338268) (u := 28867) h192 (by decide +kernel)
  have h240 : row240 338268 = 28819 := extend240 (x := 338268) (u := 28843) h216 (by decide +kernel)
  have h264 : row264 338268 = 28795 := extend264 (x := 338268) (u := 28819) h240 (by decide +kernel)
  have h288 : row288 338268 = 28771 := extend288 (x := 338268) (u := 28795) h264 (by decide +kernel)
  have h312 : row312 338268 = 28747 := extend312 (x := 338268) (u := 28771) h288 (by decide +kernel)
  have h336 : row336 338268 = 28723 := extend336 (x := 338268) (u := 28747) h312 (by decide +kernel)
  have h360 : row360 338268 = 28699 := extend360 (x := 338268) (u := 28723) h336 (by decide +kernel)
  have h384 : row384 338268 = 28675 := extend384 (x := 338268) (u := 28699) h360 (by decide +kernel)
  have h408 : row408 338268 = 28651 := extend408 (x := 338268) (u := 28675) h384 (by decide +kernel)
  have h432 : row432 338268 = 28627 := extend432 (x := 338268) (u := 28651) h408 (by decide +kernel)
  have h449 : row449 338268 = 28610 := extend449 (x := 338268) (u := 28627) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count355783 : row449 355782 = 29991 := by
  have h24 : row24 355782 = 43286 := by decide +kernel
  have h48 : row48 355782 = 35471 := extend48 (x := 355782) (u := 43286) h24 (by decide +kernel)
  have h72 : row72 355782 = 31976 := extend72 (x := 355782) (u := 35471) h48 (by decide +kernel)
  have h96 : row96 355782 = 30523 := extend96 (x := 355782) (u := 31976) h72 (by decide +kernel)
  have h120 : row120 355782 = 30320 := extend120 (x := 355782) (u := 30523) h96 (by decide +kernel)
  have h144 : row144 355782 = 30296 := extend144 (x := 355782) (u := 30320) h120 (by decide +kernel)
  have h168 : row168 355782 = 30272 := extend168 (x := 355782) (u := 30296) h144 (by decide +kernel)
  have h192 : row192 355782 = 30248 := extend192 (x := 355782) (u := 30272) h168 (by decide +kernel)
  have h216 : row216 355782 = 30224 := extend216 (x := 355782) (u := 30248) h192 (by decide +kernel)
  have h240 : row240 355782 = 30200 := extend240 (x := 355782) (u := 30224) h216 (by decide +kernel)
  have h264 : row264 355782 = 30176 := extend264 (x := 355782) (u := 30200) h240 (by decide +kernel)
  have h288 : row288 355782 = 30152 := extend288 (x := 355782) (u := 30176) h264 (by decide +kernel)
  have h312 : row312 355782 = 30128 := extend312 (x := 355782) (u := 30152) h288 (by decide +kernel)
  have h336 : row336 355782 = 30104 := extend336 (x := 355782) (u := 30128) h312 (by decide +kernel)
  have h360 : row360 355782 = 30080 := extend360 (x := 355782) (u := 30104) h336 (by decide +kernel)
  have h384 : row384 355782 = 30056 := extend384 (x := 355782) (u := 30080) h360 (by decide +kernel)
  have h408 : row408 355782 = 30032 := extend408 (x := 355782) (u := 30056) h384 (by decide +kernel)
  have h432 : row432 355782 = 30008 := extend432 (x := 355782) (u := 30032) h408 (by decide +kernel)
  have h449 : row449 355782 = 29991 := extend449 (x := 355782) (u := 30008) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count393557 : row449 393556 = 32912 := by
  have h24 : row24 393556 = 47910 := by decide +kernel
  have h48 : row48 393556 = 39303 := extend48 (x := 393556) (u := 47910) h24 (by decide +kernel)
  have h72 : row72 393556 = 35366 := extend72 (x := 393556) (u := 39303) h48 (by decide +kernel)
  have h96 : row96 393556 = 33611 := extend96 (x := 393556) (u := 35366) h72 (by decide +kernel)
  have h120 : row120 393556 = 33241 := extend120 (x := 393556) (u := 33611) h96 (by decide +kernel)
  have h144 : row144 393556 = 33217 := extend144 (x := 393556) (u := 33241) h120 (by decide +kernel)
  have h168 : row168 393556 = 33193 := extend168 (x := 393556) (u := 33217) h144 (by decide +kernel)
  have h192 : row192 393556 = 33169 := extend192 (x := 393556) (u := 33193) h168 (by decide +kernel)
  have h216 : row216 393556 = 33145 := extend216 (x := 393556) (u := 33169) h192 (by decide +kernel)
  have h240 : row240 393556 = 33121 := extend240 (x := 393556) (u := 33145) h216 (by decide +kernel)
  have h264 : row264 393556 = 33097 := extend264 (x := 393556) (u := 33121) h240 (by decide +kernel)
  have h288 : row288 393556 = 33073 := extend288 (x := 393556) (u := 33097) h264 (by decide +kernel)
  have h312 : row312 393556 = 33049 := extend312 (x := 393556) (u := 33073) h288 (by decide +kernel)
  have h336 : row336 393556 = 33025 := extend336 (x := 393556) (u := 33049) h312 (by decide +kernel)
  have h360 : row360 393556 = 33001 := extend360 (x := 393556) (u := 33025) h336 (by decide +kernel)
  have h384 : row384 393556 = 32977 := extend384 (x := 393556) (u := 33001) h360 (by decide +kernel)
  have h408 : row408 393556 = 32953 := extend408 (x := 393556) (u := 32977) h384 (by decide +kernel)
  have h432 : row432 393556 = 32929 := extend432 (x := 393556) (u := 32953) h408 (by decide +kernel)
  have h449 : row449 393556 = 32912 := extend449 (x := 393556) (u := 32929) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count402263 : row449 402262 = 33572 := by
  have h24 : row24 402262 = 48972 := by decide +kernel
  have h48 : row48 402262 = 40178 := extend48 (x := 402262) (u := 48972) h24 (by decide +kernel)
  have h72 : row72 402262 = 36142 := extend72 (x := 402262) (u := 40178) h48 (by decide +kernel)
  have h96 : row96 402262 = 34314 := extend96 (x := 402262) (u := 36142) h72 (by decide +kernel)
  have h120 : row120 402262 = 33901 := extend120 (x := 402262) (u := 34314) h96 (by decide +kernel)
  have h144 : row144 402262 = 33877 := extend144 (x := 402262) (u := 33901) h120 (by decide +kernel)
  have h168 : row168 402262 = 33853 := extend168 (x := 402262) (u := 33877) h144 (by decide +kernel)
  have h192 : row192 402262 = 33829 := extend192 (x := 402262) (u := 33853) h168 (by decide +kernel)
  have h216 : row216 402262 = 33805 := extend216 (x := 402262) (u := 33829) h192 (by decide +kernel)
  have h240 : row240 402262 = 33781 := extend240 (x := 402262) (u := 33805) h216 (by decide +kernel)
  have h264 : row264 402262 = 33757 := extend264 (x := 402262) (u := 33781) h240 (by decide +kernel)
  have h288 : row288 402262 = 33733 := extend288 (x := 402262) (u := 33757) h264 (by decide +kernel)
  have h312 : row312 402262 = 33709 := extend312 (x := 402262) (u := 33733) h288 (by decide +kernel)
  have h336 : row336 402262 = 33685 := extend336 (x := 402262) (u := 33709) h312 (by decide +kernel)
  have h360 : row360 402262 = 33661 := extend360 (x := 402262) (u := 33685) h336 (by decide +kernel)
  have h384 : row384 402262 = 33637 := extend384 (x := 402262) (u := 33661) h360 (by decide +kernel)
  have h408 : row408 402262 = 33613 := extend408 (x := 402262) (u := 33637) h384 (by decide +kernel)
  have h432 : row432 402262 = 33589 := extend432 (x := 402262) (u := 33613) h408 (by decide +kernel)
  have h449 : row449 402262 = 33572 := extend449 (x := 402262) (u := 33589) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count423667 : row449 423666 = 35224 := by
  have h24 : row24 423666 = 51592 := by decide +kernel
  have h48 : row48 423666 = 42356 := extend48 (x := 423666) (u := 51592) h24 (by decide +kernel)
  have h72 : row72 423666 = 38081 := extend72 (x := 423666) (u := 42356) h48 (by decide +kernel)
  have h96 : row96 423666 = 36078 := extend96 (x := 423666) (u := 38081) h72 (by decide +kernel)
  have h120 : row120 423666 = 35553 := extend120 (x := 423666) (u := 36078) h96 (by decide +kernel)
  have h144 : row144 423666 = 35529 := extend144 (x := 423666) (u := 35553) h120 (by decide +kernel)
  have h168 : row168 423666 = 35505 := extend168 (x := 423666) (u := 35529) h144 (by decide +kernel)
  have h192 : row192 423666 = 35481 := extend192 (x := 423666) (u := 35505) h168 (by decide +kernel)
  have h216 : row216 423666 = 35457 := extend216 (x := 423666) (u := 35481) h192 (by decide +kernel)
  have h240 : row240 423666 = 35433 := extend240 (x := 423666) (u := 35457) h216 (by decide +kernel)
  have h264 : row264 423666 = 35409 := extend264 (x := 423666) (u := 35433) h240 (by decide +kernel)
  have h288 : row288 423666 = 35385 := extend288 (x := 423666) (u := 35409) h264 (by decide +kernel)
  have h312 : row312 423666 = 35361 := extend312 (x := 423666) (u := 35385) h288 (by decide +kernel)
  have h336 : row336 423666 = 35337 := extend336 (x := 423666) (u := 35361) h312 (by decide +kernel)
  have h360 : row360 423666 = 35313 := extend360 (x := 423666) (u := 35337) h336 (by decide +kernel)
  have h384 : row384 423666 = 35289 := extend384 (x := 423666) (u := 35313) h360 (by decide +kernel)
  have h408 : row408 423666 = 35265 := extend408 (x := 423666) (u := 35289) h384 (by decide +kernel)
  have h432 : row432 423666 = 35241 := extend432 (x := 423666) (u := 35265) h408 (by decide +kernel)
  have h449 : row449 423666 = 35224 := extend449 (x := 423666) (u := 35241) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count434831 : row449 434830 = 36099 := by
  have h24 : row24 434830 = 52964 := by decide +kernel
  have h48 : row48 434830 = 43506 := extend48 (x := 434830) (u := 52964) h24 (by decide +kernel)
  have h72 : row72 434830 = 39106 := extend72 (x := 434830) (u := 43506) h48 (by decide +kernel)
  have h96 : row96 434830 = 37016 := extend96 (x := 434830) (u := 39106) h72 (by decide +kernel)
  have h120 : row120 434830 = 36428 := extend120 (x := 434830) (u := 37016) h96 (by decide +kernel)
  have h144 : row144 434830 = 36404 := extend144 (x := 434830) (u := 36428) h120 (by decide +kernel)
  have h168 : row168 434830 = 36380 := extend168 (x := 434830) (u := 36404) h144 (by decide +kernel)
  have h192 : row192 434830 = 36356 := extend192 (x := 434830) (u := 36380) h168 (by decide +kernel)
  have h216 : row216 434830 = 36332 := extend216 (x := 434830) (u := 36356) h192 (by decide +kernel)
  have h240 : row240 434830 = 36308 := extend240 (x := 434830) (u := 36332) h216 (by decide +kernel)
  have h264 : row264 434830 = 36284 := extend264 (x := 434830) (u := 36308) h240 (by decide +kernel)
  have h288 : row288 434830 = 36260 := extend288 (x := 434830) (u := 36284) h264 (by decide +kernel)
  have h312 : row312 434830 = 36236 := extend312 (x := 434830) (u := 36260) h288 (by decide +kernel)
  have h336 : row336 434830 = 36212 := extend336 (x := 434830) (u := 36236) h312 (by decide +kernel)
  have h360 : row360 434830 = 36188 := extend360 (x := 434830) (u := 36212) h336 (by decide +kernel)
  have h384 : row384 434830 = 36164 := extend384 (x := 434830) (u := 36188) h360 (by decide +kernel)
  have h408 : row408 434830 = 36140 := extend408 (x := 434830) (u := 36164) h384 (by decide +kernel)
  have h432 : row432 434830 = 36116 := extend432 (x := 434830) (u := 36140) h408 (by decide +kernel)
  have h449 : row449 434830 = 36099 := extend449 (x := 434830) (u := 36116) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count501821 : row449 501820 = 41230 := by
  have h24 : row24 501820 = 61168 := by decide +kernel
  have h48 : row48 501820 = 50358 := extend48 (x := 501820) (u := 61168) h24 (by decide +kernel)
  have h72 : row72 501820 = 45204 := extend72 (x := 501820) (u := 50358) h48 (by decide +kernel)
  have h96 : row96 501820 = 42581 := extend96 (x := 501820) (u := 45204) h72 (by decide +kernel)
  have h120 : row120 501820 = 41606 := extend120 (x := 501820) (u := 42581) h96 (by decide +kernel)
  have h144 : row144 501820 = 41535 := extend144 (x := 501820) (u := 41606) h120 (by decide +kernel)
  have h168 : row168 501820 = 41511 := extend168 (x := 501820) (u := 41535) h144 (by decide +kernel)
  have h192 : row192 501820 = 41487 := extend192 (x := 501820) (u := 41511) h168 (by decide +kernel)
  have h216 : row216 501820 = 41463 := extend216 (x := 501820) (u := 41487) h192 (by decide +kernel)
  have h240 : row240 501820 = 41439 := extend240 (x := 501820) (u := 41463) h216 (by decide +kernel)
  have h264 : row264 501820 = 41415 := extend264 (x := 501820) (u := 41439) h240 (by decide +kernel)
  have h288 : row288 501820 = 41391 := extend288 (x := 501820) (u := 41415) h264 (by decide +kernel)
  have h312 : row312 501820 = 41367 := extend312 (x := 501820) (u := 41391) h288 (by decide +kernel)
  have h336 : row336 501820 = 41343 := extend336 (x := 501820) (u := 41367) h312 (by decide +kernel)
  have h360 : row360 501820 = 41319 := extend360 (x := 501820) (u := 41343) h336 (by decide +kernel)
  have h384 : row384 501820 = 41295 := extend384 (x := 501820) (u := 41319) h360 (by decide +kernel)
  have h408 : row408 501820 = 41271 := extend408 (x := 501820) (u := 41295) h384 (by decide +kernel)
  have h432 : row432 501820 = 41247 := extend432 (x := 501820) (u := 41271) h408 (by decide +kernel)
  have h449 : row449 501820 = 41230 := extend449 (x := 501820) (u := 41247) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count509947 : row449 509946 = 41839 := by
  have h24 : row24 509946 = 62154 := by decide +kernel
  have h48 : row48 509946 = 51185 := extend48 (x := 509946) (u := 62154) h24 (by decide +kernel)
  have h72 : row72 509946 = 45938 := extend72 (x := 509946) (u := 51185) h48 (by decide +kernel)
  have h96 : row96 509946 = 43254 := extend96 (x := 509946) (u := 45938) h72 (by decide +kernel)
  have h120 : row120 509946 = 42229 := extend120 (x := 509946) (u := 43254) h96 (by decide +kernel)
  have h144 : row144 509946 = 42144 := extend144 (x := 509946) (u := 42229) h120 (by decide +kernel)
  have h168 : row168 509946 = 42120 := extend168 (x := 509946) (u := 42144) h144 (by decide +kernel)
  have h192 : row192 509946 = 42096 := extend192 (x := 509946) (u := 42120) h168 (by decide +kernel)
  have h216 : row216 509946 = 42072 := extend216 (x := 509946) (u := 42096) h192 (by decide +kernel)
  have h240 : row240 509946 = 42048 := extend240 (x := 509946) (u := 42072) h216 (by decide +kernel)
  have h264 : row264 509946 = 42024 := extend264 (x := 509946) (u := 42048) h240 (by decide +kernel)
  have h288 : row288 509946 = 42000 := extend288 (x := 509946) (u := 42024) h264 (by decide +kernel)
  have h312 : row312 509946 = 41976 := extend312 (x := 509946) (u := 42000) h288 (by decide +kernel)
  have h336 : row336 509946 = 41952 := extend336 (x := 509946) (u := 41976) h312 (by decide +kernel)
  have h360 : row360 509946 = 41928 := extend360 (x := 509946) (u := 41952) h336 (by decide +kernel)
  have h384 : row384 509946 = 41904 := extend384 (x := 509946) (u := 41928) h360 (by decide +kernel)
  have h408 : row408 509946 = 41880 := extend408 (x := 509946) (u := 41904) h384 (by decide +kernel)
  have h432 : row432 509946 = 41856 := extend432 (x := 509946) (u := 41880) h408 (by decide +kernel)
  have h449 : row449 509946 = 41839 := extend449 (x := 509946) (u := 41856) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count544487 : row449 544486 = 44463 := by
  have h24 : row24 544486 = 66386 := by decide +kernel
  have h48 : row48 544486 = 54713 := extend48 (x := 544486) (u := 66386) h24 (by decide +kernel)
  have h72 : row72 544486 = 49084 := extend72 (x := 544486) (u := 54713) h48 (by decide +kernel)
  have h96 : row96 544486 = 46144 := extend96 (x := 544486) (u := 49084) h72 (by decide +kernel)
  have h120 : row120 544486 = 44915 := extend120 (x := 544486) (u := 46144) h96 (by decide +kernel)
  have h144 : row144 544486 = 44768 := extend144 (x := 544486) (u := 44915) h120 (by decide +kernel)
  have h168 : row168 544486 = 44744 := extend168 (x := 544486) (u := 44768) h144 (by decide +kernel)
  have h192 : row192 544486 = 44720 := extend192 (x := 544486) (u := 44744) h168 (by decide +kernel)
  have h216 : row216 544486 = 44696 := extend216 (x := 544486) (u := 44720) h192 (by decide +kernel)
  have h240 : row240 544486 = 44672 := extend240 (x := 544486) (u := 44696) h216 (by decide +kernel)
  have h264 : row264 544486 = 44648 := extend264 (x := 544486) (u := 44672) h240 (by decide +kernel)
  have h288 : row288 544486 = 44624 := extend288 (x := 544486) (u := 44648) h264 (by decide +kernel)
  have h312 : row312 544486 = 44600 := extend312 (x := 544486) (u := 44624) h288 (by decide +kernel)
  have h336 : row336 544486 = 44576 := extend336 (x := 544486) (u := 44600) h312 (by decide +kernel)
  have h360 : row360 544486 = 44552 := extend360 (x := 544486) (u := 44576) h336 (by decide +kernel)
  have h384 : row384 544486 = 44528 := extend384 (x := 544486) (u := 44552) h360 (by decide +kernel)
  have h408 : row408 544486 = 44504 := extend408 (x := 544486) (u := 44528) h384 (by decide +kernel)
  have h432 : row432 544486 = 44480 := extend432 (x := 544486) (u := 44504) h408 (by decide +kernel)
  have h449 : row449 544486 = 44463 := extend449 (x := 544486) (u := 44480) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count558529 : row449 558528 = 45512 := by
  have h24 : row24 558528 = 68099 := by decide +kernel
  have h48 : row48 558528 = 56147 := extend48 (x := 558528) (u := 68099) h24 (by decide +kernel)
  have h72 : row72 558528 = 50359 := extend72 (x := 558528) (u := 56147) h48 (by decide +kernel)
  have h96 : row96 558528 = 47312 := extend96 (x := 558528) (u := 50359) h72 (by decide +kernel)
  have h120 : row120 558528 = 45998 := extend120 (x := 558528) (u := 47312) h96 (by decide +kernel)
  have h144 : row144 558528 = 45817 := extend144 (x := 558528) (u := 45998) h120 (by decide +kernel)
  have h168 : row168 558528 = 45793 := extend168 (x := 558528) (u := 45817) h144 (by decide +kernel)
  have h192 : row192 558528 = 45769 := extend192 (x := 558528) (u := 45793) h168 (by decide +kernel)
  have h216 : row216 558528 = 45745 := extend216 (x := 558528) (u := 45769) h192 (by decide +kernel)
  have h240 : row240 558528 = 45721 := extend240 (x := 558528) (u := 45745) h216 (by decide +kernel)
  have h264 : row264 558528 = 45697 := extend264 (x := 558528) (u := 45721) h240 (by decide +kernel)
  have h288 : row288 558528 = 45673 := extend288 (x := 558528) (u := 45697) h264 (by decide +kernel)
  have h312 : row312 558528 = 45649 := extend312 (x := 558528) (u := 45673) h288 (by decide +kernel)
  have h336 : row336 558528 = 45625 := extend336 (x := 558528) (u := 45649) h312 (by decide +kernel)
  have h360 : row360 558528 = 45601 := extend360 (x := 558528) (u := 45625) h336 (by decide +kernel)
  have h384 : row384 558528 = 45577 := extend384 (x := 558528) (u := 45601) h360 (by decide +kernel)
  have h408 : row408 558528 = 45553 := extend408 (x := 558528) (u := 45577) h384 (by decide +kernel)
  have h432 : row432 558528 = 45529 := extend432 (x := 558528) (u := 45553) h408 (by decide +kernel)
  have h449 : row449 558528 = 45512 := extend449 (x := 558528) (u := 45529) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count617119 : row449 617118 = 49952 := by
  have h24 : row24 617118 = 75274 := by decide +kernel
  have h48 : row48 617118 = 62175 := extend48 (x := 617118) (u := 75274) h24 (by decide +kernel)
  have h72 : row72 617118 = 55760 := extend72 (x := 617118) (u := 62175) h48 (by decide +kernel)
  have h96 : row96 617118 = 52266 := extend96 (x := 617118) (u := 55760) h72 (by decide +kernel)
  have h120 : row120 617118 = 50615 := extend120 (x := 617118) (u := 52266) h96 (by decide +kernel)
  have h144 : row144 617118 = 50257 := extend144 (x := 617118) (u := 50615) h120 (by decide +kernel)
  have h168 : row168 617118 = 50233 := extend168 (x := 617118) (u := 50257) h144 (by decide +kernel)
  have h192 : row192 617118 = 50209 := extend192 (x := 617118) (u := 50233) h168 (by decide +kernel)
  have h216 : row216 617118 = 50185 := extend216 (x := 617118) (u := 50209) h192 (by decide +kernel)
  have h240 : row240 617118 = 50161 := extend240 (x := 617118) (u := 50185) h216 (by decide +kernel)
  have h264 : row264 617118 = 50137 := extend264 (x := 617118) (u := 50161) h240 (by decide +kernel)
  have h288 : row288 617118 = 50113 := extend288 (x := 617118) (u := 50137) h264 (by decide +kernel)
  have h312 : row312 617118 = 50089 := extend312 (x := 617118) (u := 50113) h288 (by decide +kernel)
  have h336 : row336 617118 = 50065 := extend336 (x := 617118) (u := 50089) h312 (by decide +kernel)
  have h360 : row360 617118 = 50041 := extend360 (x := 617118) (u := 50065) h336 (by decide +kernel)
  have h384 : row384 617118 = 50017 := extend384 (x := 617118) (u := 50041) h360 (by decide +kernel)
  have h408 : row408 617118 = 49993 := extend408 (x := 617118) (u := 50017) h384 (by decide +kernel)
  have h432 : row432 617118 = 49969 := extend432 (x := 617118) (u := 49993) h408 (by decide +kernel)
  have h449 : row449 617118 = 49952 := extend449 (x := 617118) (u := 49969) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count715073 : row449 715072 = 57228 := by
  have h24 : row24 715072 = 87238 := by decide +kernel
  have h48 : row48 715072 = 72229 := extend48 (x := 715072) (u := 87238) h24 (by decide +kernel)
  have h72 : row72 715072 = 64761 := extend72 (x := 715072) (u := 72229) h48 (by decide +kernel)
  have h96 : row96 715072 = 60532 := extend96 (x := 715072) (u := 64761) h72 (by decide +kernel)
  have h120 : row120 715072 = 58311 := extend120 (x := 715072) (u := 60532) h96 (by decide +kernel)
  have h144 : row144 715072 = 57539 := extend144 (x := 715072) (u := 58311) h120 (by decide +kernel)
  have h168 : row168 715072 = 57509 := extend168 (x := 715072) (u := 57539) h144 (by decide +kernel)
  have h192 : row192 715072 = 57485 := extend192 (x := 715072) (u := 57509) h168 (by decide +kernel)
  have h216 : row216 715072 = 57461 := extend216 (x := 715072) (u := 57485) h192 (by decide +kernel)
  have h240 : row240 715072 = 57437 := extend240 (x := 715072) (u := 57461) h216 (by decide +kernel)
  have h264 : row264 715072 = 57413 := extend264 (x := 715072) (u := 57437) h240 (by decide +kernel)
  have h288 : row288 715072 = 57389 := extend288 (x := 715072) (u := 57413) h264 (by decide +kernel)
  have h312 : row312 715072 = 57365 := extend312 (x := 715072) (u := 57389) h288 (by decide +kernel)
  have h336 : row336 715072 = 57341 := extend336 (x := 715072) (u := 57365) h312 (by decide +kernel)
  have h360 : row360 715072 = 57317 := extend360 (x := 715072) (u := 57341) h336 (by decide +kernel)
  have h384 : row384 715072 = 57293 := extend384 (x := 715072) (u := 57317) h360 (by decide +kernel)
  have h408 : row408 715072 = 57269 := extend408 (x := 715072) (u := 57293) h384 (by decide +kernel)
  have h432 : row432 715072 = 57245 := extend432 (x := 715072) (u := 57269) h408 (by decide +kernel)
  have h449 : row449 715072 = 57228 := extend449 (x := 715072) (u := 57245) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count814747 : row449 814746 = 64583 := by
  have h24 : row24 814746 = 99402 := by decide +kernel
  have h48 : row48 814746 = 82494 := extend48 (x := 814746) (u := 99402) h24 (by decide +kernel)
  have h72 : row72 814746 = 73968 := extend72 (x := 814746) (u := 82494) h48 (by decide +kernel)
  have h96 : row96 814746 = 69004 := extend96 (x := 814746) (u := 73968) h72 (by decide +kernel)
  have h120 : row120 814746 = 66240 := extend120 (x := 814746) (u := 69004) h96 (by decide +kernel)
  have h144 : row144 814746 = 65004 := extend144 (x := 814746) (u := 66240) h120 (by decide +kernel)
  have h168 : row168 814746 = 64864 := extend168 (x := 814746) (u := 65004) h144 (by decide +kernel)
  have h192 : row192 814746 = 64840 := extend192 (x := 814746) (u := 64864) h168 (by decide +kernel)
  have h216 : row216 814746 = 64816 := extend216 (x := 814746) (u := 64840) h192 (by decide +kernel)
  have h240 : row240 814746 = 64792 := extend240 (x := 814746) (u := 64816) h216 (by decide +kernel)
  have h264 : row264 814746 = 64768 := extend264 (x := 814746) (u := 64792) h240 (by decide +kernel)
  have h288 : row288 814746 = 64744 := extend288 (x := 814746) (u := 64768) h264 (by decide +kernel)
  have h312 : row312 814746 = 64720 := extend312 (x := 814746) (u := 64744) h288 (by decide +kernel)
  have h336 : row336 814746 = 64696 := extend336 (x := 814746) (u := 64720) h312 (by decide +kernel)
  have h360 : row360 814746 = 64672 := extend360 (x := 814746) (u := 64696) h336 (by decide +kernel)
  have h384 : row384 814746 = 64648 := extend384 (x := 814746) (u := 64672) h360 (by decide +kernel)
  have h408 : row408 814746 = 64624 := extend408 (x := 814746) (u := 64648) h384 (by decide +kernel)
  have h432 : row432 814746 = 64600 := extend432 (x := 814746) (u := 64624) h408 (by decide +kernel)
  have h449 : row449 814746 = 64583 := extend449 (x := 814746) (u := 64600) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count981439 : row449 981438 = 76720 := by
  have h24 : row24 981438 = 119733 := by decide +kernel
  have h48 : row48 981438 = 99685 := extend48 (x := 981438) (u := 119733) h24 (by decide +kernel)
  have h72 : row72 981438 = 89408 := extend72 (x := 981438) (u := 99685) h48 (by decide +kernel)
  have h96 : row96 981438 = 83274 := extend96 (x := 981438) (u := 89408) h72 (by decide +kernel)
  have h120 : row120 981438 = 79566 := extend120 (x := 981438) (u := 83274) h96 (by decide +kernel)
  have h144 : row144 981438 = 77599 := extend144 (x := 981438) (u := 79566) h120 (by decide +kernel)
  have h168 : row168 981438 = 77001 := extend168 (x := 981438) (u := 77599) h144 (by decide +kernel)
  have h192 : row192 981438 = 76977 := extend192 (x := 981438) (u := 77001) h168 (by decide +kernel)
  have h216 : row216 981438 = 76953 := extend216 (x := 981438) (u := 76977) h192 (by decide +kernel)
  have h240 : row240 981438 = 76929 := extend240 (x := 981438) (u := 76953) h216 (by decide +kernel)
  have h264 : row264 981438 = 76905 := extend264 (x := 981438) (u := 76929) h240 (by decide +kernel)
  have h288 : row288 981438 = 76881 := extend288 (x := 981438) (u := 76905) h264 (by decide +kernel)
  have h312 : row312 981438 = 76857 := extend312 (x := 981438) (u := 76881) h288 (by decide +kernel)
  have h336 : row336 981438 = 76833 := extend336 (x := 981438) (u := 76857) h312 (by decide +kernel)
  have h360 : row360 981438 = 76809 := extend360 (x := 981438) (u := 76833) h336 (by decide +kernel)
  have h384 : row384 981438 = 76785 := extend384 (x := 981438) (u := 76809) h360 (by decide +kernel)
  have h408 : row408 981438 = 76761 := extend408 (x := 981438) (u := 76785) h384 (by decide +kernel)
  have h432 : row432 981438 = 76737 := extend432 (x := 981438) (u := 76761) h408 (by decide +kernel)
  have h449 : row449 981438 = 76720 := extend449 (x := 981438) (u := 76737) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count1095733 : row449 1095732 = 84967 := by
  have h24 : row24 1095732 = 133661 := by decide +kernel
  have h48 : row48 1095732 = 111489 := extend48 (x := 1095732) (u := 133661) h24 (by decide +kernel)
  have h72 : row72 1095732 = 100061 := extend72 (x := 1095732) (u := 111489) h48 (by decide +kernel)
  have h96 : row96 1095732 = 93105 := extend96 (x := 1095732) (u := 100061) h72 (by decide +kernel)
  have h120 : row120 1095732 = 88803 := extend120 (x := 1095732) (u := 93105) h96 (by decide +kernel)
  have h144 : row144 1095732 = 86325 := extend144 (x := 1095732) (u := 88803) h120 (by decide +kernel)
  have h168 : row168 1095732 = 85303 := extend168 (x := 1095732) (u := 86325) h144 (by decide +kernel)
  have h192 : row192 1095732 = 85224 := extend192 (x := 1095732) (u := 85303) h168 (by decide +kernel)
  have h216 : row216 1095732 = 85200 := extend216 (x := 1095732) (u := 85224) h192 (by decide +kernel)
  have h240 : row240 1095732 = 85176 := extend240 (x := 1095732) (u := 85200) h216 (by decide +kernel)
  have h264 : row264 1095732 = 85152 := extend264 (x := 1095732) (u := 85176) h240 (by decide +kernel)
  have h288 : row288 1095732 = 85128 := extend288 (x := 1095732) (u := 85152) h264 (by decide +kernel)
  have h312 : row312 1095732 = 85104 := extend312 (x := 1095732) (u := 85128) h288 (by decide +kernel)
  have h336 : row336 1095732 = 85080 := extend336 (x := 1095732) (u := 85104) h312 (by decide +kernel)
  have h360 : row360 1095732 = 85056 := extend360 (x := 1095732) (u := 85080) h336 (by decide +kernel)
  have h384 : row384 1095732 = 85032 := extend384 (x := 1095732) (u := 85056) h360 (by decide +kernel)
  have h408 : row408 1095732 = 85008 := extend408 (x := 1095732) (u := 85032) h384 (by decide +kernel)
  have h432 : row432 1095732 = 84984 := extend432 (x := 1095732) (u := 85008) h408 (by decide +kernel)
  have h449 : row449 1095732 = 84967 := extend449 (x := 1095732) (u := 84984) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count1268929 : row449 1268928 = 97379 := by
  have h24 : row24 1268928 = 154782 := by decide +kernel
  have h48 : row48 1268928 = 129425 := extend48 (x := 1268928) (u := 154782) h24 (by decide +kernel)
  have h72 : row72 1268928 = 116243 := extend72 (x := 1268928) (u := 129425) h48 (by decide +kernel)
  have h96 : row96 1268928 = 108089 := extend96 (x := 1268928) (u := 116243) h72 (by decide +kernel)
  have h120 : row120 1268928 = 102887 := extend120 (x := 1268928) (u := 108089) h96 (by decide +kernel)
  have h144 : row144 1268928 = 99651 := extend144 (x := 1268928) (u := 102887) h120 (by decide +kernel)
  have h168 : row168 1268928 = 98027 := extend168 (x := 1268928) (u := 99651) h144 (by decide +kernel)
  have h192 : row192 1268928 = 97636 := extend192 (x := 1268928) (u := 98027) h168 (by decide +kernel)
  have h216 : row216 1268928 = 97612 := extend216 (x := 1268928) (u := 97636) h192 (by decide +kernel)
  have h240 : row240 1268928 = 97588 := extend240 (x := 1268928) (u := 97612) h216 (by decide +kernel)
  have h264 : row264 1268928 = 97564 := extend264 (x := 1268928) (u := 97588) h240 (by decide +kernel)
  have h288 : row288 1268928 = 97540 := extend288 (x := 1268928) (u := 97564) h264 (by decide +kernel)
  have h312 : row312 1268928 = 97516 := extend312 (x := 1268928) (u := 97540) h288 (by decide +kernel)
  have h336 : row336 1268928 = 97492 := extend336 (x := 1268928) (u := 97516) h312 (by decide +kernel)
  have h360 : row360 1268928 = 97468 := extend360 (x := 1268928) (u := 97492) h336 (by decide +kernel)
  have h384 : row384 1268928 = 97444 := extend384 (x := 1268928) (u := 97468) h360 (by decide +kernel)
  have h408 : row408 1268928 = 97420 := extend408 (x := 1268928) (u := 97444) h384 (by decide +kernel)
  have h432 : row432 1268928 = 97396 := extend432 (x := 1268928) (u := 97420) h408 (by decide +kernel)
  have h449 : row449 1268928 = 97379 := extend449 (x := 1268928) (u := 97396) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count1282649 : row449 1282648 = 98352 := by
  have h24 : row24 1282648 = 156442 := by decide +kernel
  have h48 : row48 1282648 = 130843 := extend48 (x := 1282648) (u := 156442) h24 (by decide +kernel)
  have h72 : row72 1282648 = 117530 := extend72 (x := 1282648) (u := 130843) h48 (by decide +kernel)
  have h96 : row96 1282648 = 109281 := extend96 (x := 1282648) (u := 117530) h72 (by decide +kernel)
  have h120 : row120 1282648 = 104006 := extend120 (x := 1282648) (u := 109281) h96 (by decide +kernel)
  have h144 : row144 1282648 = 100709 := extend144 (x := 1282648) (u := 104006) h120 (by decide +kernel)
  have h168 : row168 1282648 = 99029 := extend168 (x := 1282648) (u := 100709) h144 (by decide +kernel)
  have h192 : row192 1282648 = 98609 := extend192 (x := 1282648) (u := 99029) h168 (by decide +kernel)
  have h216 : row216 1282648 = 98585 := extend216 (x := 1282648) (u := 98609) h192 (by decide +kernel)
  have h240 : row240 1282648 = 98561 := extend240 (x := 1282648) (u := 98585) h216 (by decide +kernel)
  have h264 : row264 1282648 = 98537 := extend264 (x := 1282648) (u := 98561) h240 (by decide +kernel)
  have h288 : row288 1282648 = 98513 := extend288 (x := 1282648) (u := 98537) h264 (by decide +kernel)
  have h312 : row312 1282648 = 98489 := extend312 (x := 1282648) (u := 98513) h288 (by decide +kernel)
  have h336 : row336 1282648 = 98465 := extend336 (x := 1282648) (u := 98489) h312 (by decide +kernel)
  have h360 : row360 1282648 = 98441 := extend360 (x := 1282648) (u := 98465) h336 (by decide +kernel)
  have h384 : row384 1282648 = 98417 := extend384 (x := 1282648) (u := 98441) h360 (by decide +kernel)
  have h408 : row408 1282648 = 98393 := extend408 (x := 1282648) (u := 98417) h384 (by decide +kernel)
  have h432 : row432 1282648 = 98369 := extend432 (x := 1282648) (u := 98393) h408 (by decide +kernel)
  have h449 : row449 1282648 = 98352 := extend449 (x := 1282648) (u := 98369) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count1467773 : row449 1467772 = 111449 := by
  have h24 : row24 1467772 = 178993 := by decide +kernel
  have h48 : row48 1467772 = 150020 := extend48 (x := 1467772) (u := 178993) h24 (by decide +kernel)
  have h72 : row72 1467772 = 134876 := extend72 (x := 1467772) (u := 150020) h48 (by decide +kernel)
  have h96 : row96 1467772 = 125366 := extend96 (x := 1467772) (u := 134876) h72 (by decide +kernel)
  have h120 : row120 1467772 = 119119 := extend120 (x := 1467772) (u := 125366) h96 (by decide +kernel)
  have h144 : row144 1467772 = 115063 := extend144 (x := 1467772) (u := 119119) h120 (by decide +kernel)
  have h168 : row168 1467772 = 112705 := extend168 (x := 1467772) (u := 115063) h144 (by decide +kernel)
  have h192 : row192 1467772 = 111745 := extend192 (x := 1467772) (u := 112705) h168 (by decide +kernel)
  have h216 : row216 1467772 = 111682 := extend216 (x := 1467772) (u := 111745) h192 (by decide +kernel)
  have h240 : row240 1467772 = 111658 := extend240 (x := 1467772) (u := 111682) h216 (by decide +kernel)
  have h264 : row264 1467772 = 111634 := extend264 (x := 1467772) (u := 111658) h240 (by decide +kernel)
  have h288 : row288 1467772 = 111610 := extend288 (x := 1467772) (u := 111634) h264 (by decide +kernel)
  have h312 : row312 1467772 = 111586 := extend312 (x := 1467772) (u := 111610) h288 (by decide +kernel)
  have h336 : row336 1467772 = 111562 := extend336 (x := 1467772) (u := 111586) h312 (by decide +kernel)
  have h360 : row360 1467772 = 111538 := extend360 (x := 1467772) (u := 111562) h336 (by decide +kernel)
  have h384 : row384 1467772 = 111514 := extend384 (x := 1467772) (u := 111538) h360 (by decide +kernel)
  have h408 : row408 1467772 = 111490 := extend408 (x := 1467772) (u := 111514) h384 (by decide +kernel)
  have h432 : row432 1467772 = 111466 := extend432 (x := 1467772) (u := 111490) h408 (by decide +kernel)
  have h449 : row449 1467772 = 111449 := extend449 (x := 1467772) (u := 111466) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count1565737 : row449 1565736 = 118318 := by
  have h24 : row24 1565736 = 190922 := by decide +kernel
  have h48 : row48 1565736 = 160164 := extend48 (x := 1565736) (u := 190922) h24 (by decide +kernel)
  have h72 : row72 1565736 = 144058 := extend72 (x := 1565736) (u := 160164) h48 (by decide +kernel)
  have h96 : row96 1565736 = 133882 := extend96 (x := 1565736) (u := 144058) h72 (by decide +kernel)
  have h120 : row120 1565736 = 127126 := extend120 (x := 1565736) (u := 133882) h96 (by decide +kernel)
  have h144 : row144 1565736 = 122670 := extend144 (x := 1565736) (u := 127126) h120 (by decide +kernel)
  have h168 : row168 1565736 = 119968 := extend168 (x := 1565736) (u := 122670) h144 (by decide +kernel)
  have h192 : row192 1565736 = 118723 := extend192 (x := 1565736) (u := 119968) h168 (by decide +kernel)
  have h216 : row216 1565736 = 118551 := extend216 (x := 1565736) (u := 118723) h192 (by decide +kernel)
  have h240 : row240 1565736 = 118527 := extend240 (x := 1565736) (u := 118551) h216 (by decide +kernel)
  have h264 : row264 1565736 = 118503 := extend264 (x := 1565736) (u := 118527) h240 (by decide +kernel)
  have h288 : row288 1565736 = 118479 := extend288 (x := 1565736) (u := 118503) h264 (by decide +kernel)
  have h312 : row312 1565736 = 118455 := extend312 (x := 1565736) (u := 118479) h288 (by decide +kernel)
  have h336 : row336 1565736 = 118431 := extend336 (x := 1565736) (u := 118455) h312 (by decide +kernel)
  have h360 : row360 1565736 = 118407 := extend360 (x := 1565736) (u := 118431) h336 (by decide +kernel)
  have h384 : row384 1565736 = 118383 := extend384 (x := 1565736) (u := 118407) h360 (by decide +kernel)
  have h408 : row408 1565736 = 118359 := extend408 (x := 1565736) (u := 118383) h384 (by decide +kernel)
  have h432 : row432 1565736 = 118335 := extend432 (x := 1565736) (u := 118359) h408 (by decide +kernel)
  have h449 : row449 1565736 = 118318 := extend449 (x := 1565736) (u := 118335) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count1998277 : row449 1998276 = 148366 := by
  have h24 : row24 1998276 = 243544 := by decide +kernel
  have h48 : row48 1998276 = 205012 := extend48 (x := 1998276) (u := 243544) h24 (by decide +kernel)
  have h72 : row72 1998276 = 184745 := extend72 (x := 1998276) (u := 205012) h48 (by decide +kernel)
  have h96 : row96 1998276 = 171706 := extend96 (x := 1998276) (u := 184745) h72 (by decide +kernel)
  have h120 : row120 1998276 = 162799 := extend120 (x := 1998276) (u := 171706) h96 (by decide +kernel)
  have h144 : row144 1998276 = 156550 := extend144 (x := 1998276) (u := 162799) h120 (by decide +kernel)
  have h168 : row168 1998276 = 152400 := extend168 (x := 1998276) (u := 156550) h144 (by decide +kernel)
  have h192 : row192 1998276 = 149849 := extend192 (x := 1998276) (u := 152400) h168 (by decide +kernel)
  have h216 : row216 1998276 = 148676 := extend216 (x := 1998276) (u := 149849) h192 (by decide +kernel)
  have h240 : row240 1998276 = 148575 := extend240 (x := 1998276) (u := 148676) h216 (by decide +kernel)
  have h264 : row264 1998276 = 148551 := extend264 (x := 1998276) (u := 148575) h240 (by decide +kernel)
  have h288 : row288 1998276 = 148527 := extend288 (x := 1998276) (u := 148551) h264 (by decide +kernel)
  have h312 : row312 1998276 = 148503 := extend312 (x := 1998276) (u := 148527) h288 (by decide +kernel)
  have h336 : row336 1998276 = 148479 := extend336 (x := 1998276) (u := 148503) h312 (by decide +kernel)
  have h360 : row360 1998276 = 148455 := extend360 (x := 1998276) (u := 148479) h336 (by decide +kernel)
  have h384 : row384 1998276 = 148431 := extend384 (x := 1998276) (u := 148455) h360 (by decide +kernel)
  have h408 : row408 1998276 = 148407 := extend408 (x := 1998276) (u := 148431) h384 (by decide +kernel)
  have h432 : row432 1998276 = 148383 := extend432 (x := 1998276) (u := 148407) h408 (by decide +kernel)
  have h449 : row449 1998276 = 148366 := extend449 (x := 1998276) (u := 148383) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count2057441 : row449 2057440 = 152445 := by
  have h24 : row24 2057440 = 250751 := by decide +kernel
  have h48 : row48 2057440 = 211156 := extend48 (x := 2057440) (u := 250751) h24 (by decide +kernel)
  have h72 : row72 2057440 = 190336 := extend72 (x := 2057440) (u := 211156) h48 (by decide +kernel)
  have h96 : row96 2057440 = 176920 := extend96 (x := 2057440) (u := 190336) h72 (by decide +kernel)
  have h120 : row120 2057440 = 167710 := extend120 (x := 2057440) (u := 176920) h96 (by decide +kernel)
  have h144 : row144 2057440 = 161223 := extend144 (x := 2057440) (u := 167710) h120 (by decide +kernel)
  have h168 : row168 2057440 = 156864 := extend168 (x := 2057440) (u := 161223) h144 (by decide +kernel)
  have h192 : row192 2057440 = 154150 := extend192 (x := 2057440) (u := 156864) h168 (by decide +kernel)
  have h216 : row216 2057440 = 152820 := extend216 (x := 2057440) (u := 154150) h192 (by decide +kernel)
  have h240 : row240 2057440 = 152654 := extend240 (x := 2057440) (u := 152820) h216 (by decide +kernel)
  have h264 : row264 2057440 = 152630 := extend264 (x := 2057440) (u := 152654) h240 (by decide +kernel)
  have h288 : row288 2057440 = 152606 := extend288 (x := 2057440) (u := 152630) h264 (by decide +kernel)
  have h312 : row312 2057440 = 152582 := extend312 (x := 2057440) (u := 152606) h288 (by decide +kernel)
  have h336 : row336 2057440 = 152558 := extend336 (x := 2057440) (u := 152582) h312 (by decide +kernel)
  have h360 : row360 2057440 = 152534 := extend360 (x := 2057440) (u := 152558) h336 (by decide +kernel)
  have h384 : row384 2057440 = 152510 := extend384 (x := 2057440) (u := 152534) h360 (by decide +kernel)
  have h408 : row408 2057440 = 152486 := extend408 (x := 2057440) (u := 152510) h384 (by decide +kernel)
  have h432 : row432 2057440 = 152462 := extend432 (x := 2057440) (u := 152486) h408 (by decide +kernel)
  have h449 : row449 2057440 = 152445 := extend449 (x := 2057440) (u := 152462) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count2097383 : row449 2097382 = 155175 := by
  have h24 : row24 2097382 = 255605 := by decide +kernel
  have h48 : row48 2097382 = 215289 := extend48 (x := 2097382) (u := 255605) h24 (by decide +kernel)
  have h72 : row72 2097382 = 194097 := extend72 (x := 2097382) (u := 215289) h48 (by decide +kernel)
  have h96 : row96 2097382 = 180412 := extend96 (x := 2097382) (u := 194097) h72 (by decide +kernel)
  have h120 : row120 2097382 = 171010 := extend120 (x := 2097382) (u := 180412) h96 (by decide +kernel)
  have h144 : row144 2097382 = 164363 := extend144 (x := 2097382) (u := 171010) h120 (by decide +kernel)
  have h168 : row168 2097382 = 159867 := extend168 (x := 2097382) (u := 164363) h144 (by decide +kernel)
  have h192 : row192 2097382 = 157041 := extend192 (x := 2097382) (u := 159867) h168 (by decide +kernel)
  have h216 : row216 2097382 = 155600 := extend216 (x := 2097382) (u := 157041) h192 (by decide +kernel)
  have h240 : row240 2097382 = 155384 := extend240 (x := 2097382) (u := 155600) h216 (by decide +kernel)
  have h264 : row264 2097382 = 155360 := extend264 (x := 2097382) (u := 155384) h240 (by decide +kernel)
  have h288 : row288 2097382 = 155336 := extend288 (x := 2097382) (u := 155360) h264 (by decide +kernel)
  have h312 : row312 2097382 = 155312 := extend312 (x := 2097382) (u := 155336) h288 (by decide +kernel)
  have h336 : row336 2097382 = 155288 := extend336 (x := 2097382) (u := 155312) h312 (by decide +kernel)
  have h360 : row360 2097382 = 155264 := extend360 (x := 2097382) (u := 155288) h336 (by decide +kernel)
  have h384 : row384 2097382 = 155240 := extend384 (x := 2097382) (u := 155264) h360 (by decide +kernel)
  have h408 : row408 2097382 = 155216 := extend408 (x := 2097382) (u := 155240) h384 (by decide +kernel)
  have h432 : row432 2097382 = 155192 := extend432 (x := 2097382) (u := 155216) h408 (by decide +kernel)
  have h449 : row449 2097382 = 155175 := extend449 (x := 2097382) (u := 155192) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count2122151 : row449 2122150 = 156884 := by
  have h24 : row24 2122150 = 258612 := by decide +kernel
  have h48 : row48 2122150 = 217868 := extend48 (x := 2122150) (u := 258612) h24 (by decide +kernel)
  have h72 : row72 2122150 = 196436 := extend72 (x := 2122150) (u := 217868) h48 (by decide +kernel)
  have h96 : row96 2122150 = 182596 := extend96 (x := 2122150) (u := 196436) h72 (by decide +kernel)
  have h120 : row120 2122150 = 173069 := extend120 (x := 2122150) (u := 182596) h96 (by decide +kernel)
  have h144 : row144 2122150 = 166330 := extend144 (x := 2122150) (u := 173069) h120 (by decide +kernel)
  have h168 : row168 2122150 = 161751 := extend168 (x := 2122150) (u := 166330) h144 (by decide +kernel)
  have h192 : row192 2122150 = 158851 := extend192 (x := 2122150) (u := 161751) h168 (by decide +kernel)
  have h216 : row216 2122150 = 157347 := extend216 (x := 2122150) (u := 158851) h192 (by decide +kernel)
  have h240 : row240 2122150 = 157093 := extend240 (x := 2122150) (u := 157347) h216 (by decide +kernel)
  have h264 : row264 2122150 = 157069 := extend264 (x := 2122150) (u := 157093) h240 (by decide +kernel)
  have h288 : row288 2122150 = 157045 := extend288 (x := 2122150) (u := 157069) h264 (by decide +kernel)
  have h312 : row312 2122150 = 157021 := extend312 (x := 2122150) (u := 157045) h288 (by decide +kernel)
  have h336 : row336 2122150 = 156997 := extend336 (x := 2122150) (u := 157021) h312 (by decide +kernel)
  have h360 : row360 2122150 = 156973 := extend360 (x := 2122150) (u := 156997) h336 (by decide +kernel)
  have h384 : row384 2122150 = 156949 := extend384 (x := 2122150) (u := 156973) h360 (by decide +kernel)
  have h408 : row408 2122150 = 156925 := extend408 (x := 2122150) (u := 156949) h384 (by decide +kernel)
  have h432 : row432 2122150 = 156901 := extend432 (x := 2122150) (u := 156925) h408 (by decide +kernel)
  have h449 : row449 2122150 = 156884 := extend449 (x := 2122150) (u := 156901) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count3481241 : row449 3481240 = 248483 := by
  have h24 : row24 3481240 = 423840 := by decide +kernel
  have h48 : row48 3481240 = 358989 := extend48 (x := 3481240) (u := 423840) h24 (by decide +kernel)
  have h72 : row72 3481240 = 325087 := extend72 (x := 3481240) (u := 358989) h48 (by decide +kernel)
  have h96 : row96 3481240 = 302691 := extend96 (x := 3481240) (u := 325087) h72 (by decide +kernel)
  have h120 : row120 3481240 = 286664 := extend120 (x := 3481240) (u := 302691) h96 (by decide +kernel)
  have h144 : row144 3481240 = 274650 := extend144 (x := 3481240) (u := 286664) h120 (by decide +kernel)
  have h168 : row168 3481240 = 265644 := extend168 (x := 3481240) (u := 274650) h144 (by decide +kernel)
  have h192 : row192 3481240 = 258954 := extend192 (x := 3481240) (u := 265644) h168 (by decide +kernel)
  have h216 : row216 3481240 = 254130 := extend216 (x := 3481240) (u := 258954) h192 (by decide +kernel)
  have h240 : row240 3481240 = 250974 := extend240 (x := 3481240) (u := 254130) h216 (by decide +kernel)
  have h264 : row264 3481240 = 249169 := extend264 (x := 3481240) (u := 250974) h240 (by decide +kernel)
  have h288 : row288 3481240 = 248644 := extend288 (x := 3481240) (u := 249169) h264 (by decide +kernel)
  have h312 : row312 3481240 = 248620 := extend312 (x := 3481240) (u := 248644) h288 (by decide +kernel)
  have h336 : row336 3481240 = 248596 := extend336 (x := 3481240) (u := 248620) h312 (by decide +kernel)
  have h360 : row360 3481240 = 248572 := extend360 (x := 3481240) (u := 248596) h336 (by decide +kernel)
  have h384 : row384 3481240 = 248548 := extend384 (x := 3481240) (u := 248572) h360 (by decide +kernel)
  have h408 : row408 3481240 = 248524 := extend408 (x := 3481240) (u := 248548) h384 (by decide +kernel)
  have h432 : row432 3481240 = 248500 := extend432 (x := 3481240) (u := 248524) h408 (by decide +kernel)
  have h449 : row449 3481240 = 248483 := extend449 (x := 3481240) (u := 248500) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count5042171 : row449 5042170 = 350778 := by
  have h24 : row24 5042170 = 613499 := by decide +kernel
  have h48 : row48 5042170 = 521044 := extend48 (x := 5042170) (u := 613499) h24 (by decide +kernel)
  have h72 : row72 5042170 = 473467 := extend72 (x := 5042170) (u := 521044) h48 (by decide +kernel)
  have h96 : row96 5042170 = 441662 := extend96 (x := 5042170) (u := 473467) h72 (by decide +kernel)
  have h120 : row120 5042170 = 418510 := extend120 (x := 5042170) (u := 441662) h96 (by decide +kernel)
  have h144 : row144 5042170 = 400723 := extend144 (x := 5042170) (u := 418510) h120 (by decide +kernel)
  have h168 : row168 5042170 = 386913 := extend168 (x := 5042170) (u := 400723) h144 (by decide +kernel)
  have h192 : row192 5042170 = 376039 := extend192 (x := 5042170) (u := 386913) h168 (by decide +kernel)
  have h216 : row216 5042170 = 367561 := extend216 (x := 5042170) (u := 376039) h192 (by decide +kernel)
  have h240 : row240 5042170 = 361199 := extend240 (x := 5042170) (u := 367561) h216 (by decide +kernel)
  have h264 : row264 5042170 = 356477 := extend264 (x := 5042170) (u := 361199) h240 (by decide +kernel)
  have h288 : row288 5042170 = 353239 := extend288 (x := 5042170) (u := 356477) h264 (by decide +kernel)
  have h312 : row312 5042170 = 351461 := extend312 (x := 5042170) (u := 353239) h288 (by decide +kernel)
  have h336 : row336 5042170 = 350891 := extend336 (x := 5042170) (u := 351461) h312 (by decide +kernel)
  have h360 : row360 5042170 = 350867 := extend360 (x := 5042170) (u := 350891) h336 (by decide +kernel)
  have h384 : row384 5042170 = 350843 := extend384 (x := 5042170) (u := 350867) h360 (by decide +kernel)
  have h408 : row408 5042170 = 350819 := extend408 (x := 5042170) (u := 350843) h384 (by decide +kernel)
  have h432 : row432 5042170 = 350795 := extend432 (x := 5042170) (u := 350819) h408 (by decide +kernel)
  have h449 : row449 5042170 = 350778 := extend449 (x := 5042170) (u := 350795) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count6334333 : row449 6334332 = 433827 := by
  have h24 : row24 6334332 = 770504 := by decide +kernel
  have h48 : row48 6334332 = 655117 := extend48 (x := 6334332) (u := 770504) h24 (by decide +kernel)
  have h72 : row72 6334332 = 596519 := extend72 (x := 6334332) (u := 655117) h48 (by decide +kernel)
  have h96 : row96 6334332 = 557168 := extend96 (x := 6334332) (u := 596519) h72 (by decide +kernel)
  have h120 : row120 6334332 = 528272 := extend120 (x := 6334332) (u := 557168) h96 (by decide +kernel)
  have h144 : row144 6334332 = 505873 := extend144 (x := 6334332) (u := 528272) h120 (by decide +kernel)
  have h168 : row168 6334332 = 488201 := extend168 (x := 6334332) (u := 505873) h144 (by decide +kernel)
  have h192 : row192 6334332 = 473987 := extend192 (x := 6334332) (u := 488201) h168 (by decide +kernel)
  have h216 : row216 6334332 = 462641 := extend216 (x := 6334332) (u := 473987) h192 (by decide +kernel)
  have h240 : row240 6334332 = 453663 := extend240 (x := 6334332) (u := 462641) h216 (by decide +kernel)
  have h264 : row264 6334332 = 446543 := extend264 (x := 6334332) (u := 453663) h240 (by decide +kernel)
  have h288 : row288 6334332 = 441213 := extend288 (x := 6334332) (u := 446543) h264 (by decide +kernel)
  have h312 : row312 6334332 = 437499 := extend312 (x := 6334332) (u := 441213) h288 (by decide +kernel)
  have h336 : row336 6334332 = 435099 := extend336 (x := 6334332) (u := 437499) h312 (by decide +kernel)
  have h360 : row360 6334332 = 434009 := extend360 (x := 6334332) (u := 435099) h336 (by decide +kernel)
  have h384 : row384 6334332 = 433892 := extend384 (x := 6334332) (u := 434009) h360 (by decide +kernel)
  have h408 : row408 6334332 = 433868 := extend408 (x := 6334332) (u := 433892) h384 (by decide +kernel)
  have h432 : row432 6334332 = 433844 := extend432 (x := 6334332) (u := 433868) h408 (by decide +kernel)
  have h449 : row449 6334332 = 433827 := extend449 (x := 6334332) (u := 433844) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count8867293 : row449 8867292 = 593715 := by
  have h24 : row24 8867292 = 1078206 := by decide +kernel
  have h48 : row48 8867292 = 917570 := extend48 (x := 8867292) (u := 1078206) h24 (by decide +kernel)
  have h72 : row72 8867292 = 838009 := extend72 (x := 8867292) (u := 917570) h48 (by decide +kernel)
  have h96 : row96 8867292 = 784300 := extend96 (x := 8867292) (u := 838009) h72 (by decide +kernel)
  have h120 : row120 8867292 = 744545 := extend120 (x := 8867292) (u := 784300) h96 (by decide +kernel)
  have h144 : row144 8867292 = 713344 := extend144 (x := 8867292) (u := 744545) h120 (by decide +kernel)
  have h168 : row168 8867292 = 688292 := extend168 (x := 8867292) (u := 713344) h144 (by decide +kernel)
  have h192 : row192 8867292 = 667766 := extend192 (x := 8867292) (u := 688292) h168 (by decide +kernel)
  have h216 : row216 8867292 = 650856 := extend216 (x := 8867292) (u := 667766) h192 (by decide +kernel)
  have h240 : row240 8867292 = 636979 := extend240 (x := 8867292) (u := 650856) h216 (by decide +kernel)
  have h264 : row264 8867292 = 625455 := extend264 (x := 8867292) (u := 636979) h240 (by decide +kernel)
  have h288 : row288 8867292 = 616093 := extend288 (x := 8867292) (u := 625455) h264 (by decide +kernel)
  have h312 : row312 8867292 = 608647 := extend312 (x := 8867292) (u := 616093) h288 (by decide +kernel)
  have h336 : row336 8867292 = 602840 := extend336 (x := 8867292) (u := 608647) h312 (by decide +kernel)
  have h360 : row360 8867292 = 598548 := extend360 (x := 8867292) (u := 602840) h336 (by decide +kernel)
  have h384 : row384 8867292 = 595710 := extend384 (x := 8867292) (u := 598548) h360 (by decide +kernel)
  have h408 : row408 8867292 = 594168 := extend408 (x := 8867292) (u := 595710) h384 (by decide +kernel)
  have h432 : row432 8867292 = 593732 := extend432 (x := 8867292) (u := 594168) h408 (by decide +kernel)
  have h449 : row449 8867292 = 593715 := extend449 (x := 8867292) (u := 593732) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count9579919 : row449 9579918 = 638119 := by
  have h24 : row24 9579918 = 1164789 := by decide +kernel
  have h48 : row48 9579918 = 991332 := extend48 (x := 9579918) (u := 1164789) h24 (by decide +kernel)
  have h72 : row72 9579918 = 905996 := extend72 (x := 9579918) (u := 991332) h48 (by decide +kernel)
  have h96 : row96 9579918 = 848330 := extend96 (x := 9579918) (u := 905996) h72 (by decide +kernel)
  have h120 : row120 9579918 = 805552 := extend120 (x := 9579918) (u := 848330) h96 (by decide +kernel)
  have h144 : row144 9579918 = 771936 := extend144 (x := 9579918) (u := 805552) h120 (by decide +kernel)
  have h168 : row168 9579918 = 744867 := extend168 (x := 9579918) (u := 771936) h144 (by decide +kernel)
  have h192 : row192 9579918 = 722590 := extend192 (x := 9579918) (u := 744867) h168 (by decide +kernel)
  have h216 : row216 9579918 = 704174 := extend216 (x := 9579918) (u := 722590) h192 (by decide +kernel)
  have h240 : row240 9579918 = 688933 := extend240 (x := 9579918) (u := 704174) h216 (by decide +kernel)
  have h264 : row264 9579918 = 676152 := extend264 (x := 9579918) (u := 688933) h240 (by decide +kernel)
  have h288 : row288 9579918 = 665689 := extend288 (x := 9579918) (u := 676152) h264 (by decide +kernel)
  have h312 : row312 9579918 = 657245 := extend312 (x := 9579918) (u := 665689) h288 (by decide +kernel)
  have h336 : row336 9579918 = 650518 := extend336 (x := 9579918) (u := 657245) h312 (by decide +kernel)
  have h360 : row360 9579918 = 645345 := extend360 (x := 9579918) (u := 650518) h336 (by decide +kernel)
  have h384 : row384 9579918 = 641657 := extend384 (x := 9579918) (u := 645345) h360 (by decide +kernel)
  have h408 : row408 9579918 = 639326 := extend408 (x := 9579918) (u := 641657) h384 (by decide +kernel)
  have h432 : row432 9579918 = 638224 := extend432 (x := 9579918) (u := 639326) h408 (by decide +kernel)
  have h449 : row449 9579918 = 638119 := extend449 (x := 9579918) (u := 638224) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count10085311 : row449 10085310 = 669466 := by
  have h24 : row24 10085310 = 1226152 := by decide +kernel
  have h48 : row48 10085310 = 1043623 := extend48 (x := 10085310) (u := 1226152) h24 (by decide +kernel)
  have h72 : row72 10085310 = 954184 := extend72 (x := 10085310) (u := 1043623) h48 (by decide +kernel)
  have h96 : row96 10085310 = 893711 := extend96 (x := 10085310) (u := 954184) h72 (by decide +kernel)
  have h120 : row120 10085310 = 848840 := extend120 (x := 10085310) (u := 893711) h96 (by decide +kernel)
  have h144 : row144 10085310 = 813499 := extend144 (x := 10085310) (u := 848840) h120 (by decide +kernel)
  have h168 : row168 10085310 = 785048 := extend168 (x := 10085310) (u := 813499) h144 (by decide +kernel)
  have h192 : row192 10085310 = 761494 := extend192 (x := 10085310) (u := 785048) h168 (by decide +kernel)
  have h216 : row216 10085310 = 742006 := extend216 (x := 10085310) (u := 761494) h192 (by decide +kernel)
  have h240 : row240 10085310 = 725834 := extend240 (x := 10085310) (u := 742006) h216 (by decide +kernel)
  have h264 : row264 10085310 = 712190 := extend264 (x := 10085310) (u := 725834) h240 (by decide +kernel)
  have h288 : row288 10085310 = 700935 := extend288 (x := 10085310) (u := 712190) h264 (by decide +kernel)
  have h312 : row312 10085310 = 691785 := extend312 (x := 10085310) (u := 700935) h288 (by decide +kernel)
  have h336 : row336 10085310 = 684415 := extend336 (x := 10085310) (u := 691785) h312 (by decide +kernel)
  have h360 : row360 10085310 = 678628 := extend360 (x := 10085310) (u := 684415) h336 (by decide +kernel)
  have h384 : row384 10085310 = 674364 := extend384 (x := 10085310) (u := 678628) h360 (by decide +kernel)
  have h408 : row408 10085310 = 671448 := extend408 (x := 10085310) (u := 674364) h384 (by decide +kernel)
  have h432 : row432 10085310 = 669826 := extend432 (x := 10085310) (u := 671448) h408 (by decide +kernel)
  have h449 : row449 10085310 = 669466 := extend449 (x := 10085310) (u := 669826) h432 (by decide +kernel)
  exact h449

set_option maxHeartbeats 3000000 in
private theorem count10091629 : row449 10091628 = 669846 := by
  have h24 : row24 10091628 = 1226912 := by decide +kernel
  have h48 : row48 10091628 = 1044272 := extend48 (x := 10091628) (u := 1226912) h24 (by decide +kernel)
  have h72 : row72 10091628 = 954787 := extend72 (x := 10091628) (u := 1044272) h48 (by decide +kernel)
  have h96 : row96 10091628 = 894275 := extend96 (x := 10091628) (u := 954787) h72 (by decide +kernel)
  have h120 : row120 10091628 = 849378 := extend120 (x := 10091628) (u := 894275) h96 (by decide +kernel)
  have h144 : row144 10091628 = 814012 := extend144 (x := 10091628) (u := 849378) h120 (by decide +kernel)
  have h168 : row168 10091628 = 785545 := extend168 (x := 10091628) (u := 814012) h144 (by decide +kernel)
  have h192 : row192 10091628 = 761974 := extend192 (x := 10091628) (u := 785545) h168 (by decide +kernel)
  have h216 : row216 10091628 = 742473 := extend216 (x := 10091628) (u := 761974) h192 (by decide +kernel)
  have h240 : row240 10091628 = 726289 := extend240 (x := 10091628) (u := 742473) h216 (by decide +kernel)
  have h264 : row264 10091628 = 712630 := extend264 (x := 10091628) (u := 726289) h240 (by decide +kernel)
  have h288 : row288 10091628 = 701362 := extend288 (x := 10091628) (u := 712630) h264 (by decide +kernel)
  have h312 : row312 10091628 = 692202 := extend312 (x := 10091628) (u := 701362) h288 (by decide +kernel)
  have h336 : row336 10091628 = 684826 := extend336 (x := 10091628) (u := 692202) h312 (by decide +kernel)
  have h360 : row360 10091628 = 679034 := extend360 (x := 10091628) (u := 684826) h336 (by decide +kernel)
  have h384 : row384 10091628 = 674761 := extend384 (x := 10091628) (u := 679034) h360 (by decide +kernel)
  have h408 : row408 10091628 = 671835 := extend408 (x := 10091628) (u := 674761) h384 (by decide +kernel)
  have h432 : row432 10091628 = 670206 := extend432 (x := 10091628) (u := 671835) h408 (by decide +kernel)
  have h449 : row449 10091628 = 669846 := extend449 (x := 10091628) (u := 670206) h432 (by decide +kernel)
  exact h449

private theorem cases1 : Covers 1 9 :=
  cons (certify 1 1 2 2 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 2 8 3 19 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 3 15479 5 169789 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 4 30 7 113 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 5 29 11 109 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 6 68 13 337 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 7 51 17 233 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 8 2 19 3 (by decide +kernel) (by decide +kernel)) <|
  empty 9

private theorem cases9 : Covers 9 17 :=
  cons (certify 9 73 23 367 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 10 15 29 47 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 11 39 31 167 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 12 13 37 41 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 13 12 41 37 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 14 36 43 151 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 15 10 47 29 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 16 25 53 97 (by decide +kernel) (by decide +kernel)) <|
  empty 17

private theorem cases17 : Covers 17 25 :=
  cons (certify 17 33 59 137 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 18 8 61 19 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 19 15 67 47 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 20 38 71 163 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 21 40 73 173 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 22 108 79 593 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 23 42 83 181 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 24 1 89 2 (by decide +kernel) (by decide +kernel)) <|
  empty 25

private theorem cases25 : Covers 25 33 :=
  cons (certify 25 16 97 53 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 26 39 101 167 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 27 31 103 127 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 28 57 107 269 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 29 5 109 11 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 30 4 113 7 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 31 27 127 103 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 32 2 131 3 (by decide +kernel) (by decide +kernel)) <|
  empty 33

private theorem cases33 : Covers 33 41 :=
  cons (certify 33 17 137 59 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 34 51 139 233 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 35 30 149 113 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 36 14 151 43 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 37 36 157 151 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 38 20 163 71 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 39 11 167 31 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 40 21 173 73 (by decide +kernel) (by decide +kernel)) <|
  empty 41

private theorem cases41 : Covers 41 49 :=
  cons (certify 41 32 179 131 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 42 23 181 83 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 43 39 191 167 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 44 689 193 5171 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 45 29 197 109 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 46 4 199 7 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 47 27 211 103 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 48 1873 223 16091 (by decide +kernel) (by decide +kernel)) <|
  empty 49

private theorem cases49 : Covers 49 57 :=
  cons (certify 49 184 227 1097 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 50 7248 229 73379 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 51 7 233 17 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 52 153 239 883 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 53 132 241 743 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 54 76 251 383 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 55 75 257 379 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 56 18 263 61 (by decide +kernel) (by decide +kernel)) <|
  empty 57

private theorem cases57 : Covers 57 65 :=
  cons (certify 57 28 269 107 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 58 99 271 523 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 59 2 277 3 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 60 86 281 443 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 61 13 283 41 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 62 111 293 607 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 63 202 307 1231 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 64 66 311 317 (by decide +kernel) (by decide +kernel)) <|
  empty 65

private theorem cases65 : Covers 65 73 :=
  cons (certify 65 1212 313 9829 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 66 64 317 311 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 67 103 331 563 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 68 6 337 13 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 69 916 347 7159 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 70 460 349 3257 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 71 35 353 149 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 72 149 359 859 (by decide +kernel) (by decide +kernel)) <|
  empty 73

private theorem cases73 : Covers 73 81 :=
  cons (certify 73 9 367 23 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 74 291 373 1901 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 75 55 379 257 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 76 54 383 251 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 77 188 389 1123 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 78 143 397 823 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 79 34 401 139 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 80 90 409 463 (by decide +kernel) (by decide +kernel)) <|
  empty 81

private theorem cases81 : Covers 81 89 :=
  cons (certify 81 4 419 7 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 82 15 421 47 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 83 110 431 601 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 84 1430 433 11933 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 85 45 439 197 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 86 60 443 281 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 87 351227 449 5042171 (by decide +kernel) (rank_large (by decide) count5042171)) <|
  cons (certify 88 565 457 4099 (by decide +kernel) (by decide +kernel)) <|
  empty 89

private theorem cases89 : Covers 89 97 :=
  cons (certify 89 356 461 2393 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 90 80 463 409 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 91 94 467 491 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 92 401 479 2749 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 93 133 487 751 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 94 43 491 191 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 95 726 499 5501 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 96 161 503 947 (by decide +kernel) (by decide +kernel)) <|
  empty 97

private theorem cases97 : Covers 97 105 :=
  cons (certify 97 129 509 727 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 98 303 521 1999 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 99 58 523 271 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 100 9 541 23 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 101 29 547 109 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 102 4604 557 44249 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 103 67 563 331 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 104 185 569 1103 (by decide +kernel) (by decide +kernel)) <|
  empty 105

private theorem cases105 : Covers 105 113 :=
  cons (certify 105 17 571 59 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 106 207 577 1279 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 107 518 587 3709 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 108 22 593 79 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 109 21 599 73 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 110 83 601 431 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 111 62 607 293 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 112 2634 613 23671 (by decide +kernel) (by decide +kernel)) <|
  empty 113

private theorem cases113 : Covers 113 121 :=
  cons (certify 113 57 617 269 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 114 16 619 53 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 115 30 631 113 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 116 270 641 1733 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 117 32 643 131 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 118 14527 647 158071 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 119 846 653 6551 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 120 226 659 1429 (by decide +kernel) (by decide +kernel)) <|
  empty 121

private theorem cases121 : Covers 121 129 :=
  cons (certify 121 9 661 23 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 122 638568 673 9579919 (by decide +kernel) (rank_large (by decide) count9579919)) <|
  cons (certify 123 79 677 401 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 124 46 683 199 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 125 45 691 197 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 126 103 701 563 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 127 198 709 1213 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 128 3450 719 32159 (by decide +kernel) (by decide +kernel)) <|
  empty 129

private theorem cases129 : Covers 129 137 :=
  cons (certify 129 97 727 509 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 130 91 733 467 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 131 1874 739 16097 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 132 53 743 241 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 133 93 751 487 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 134 36 757 151 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 135 1814 761 15551 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 136 9 769 23 (by decide +kernel) (by decide +kernel)) <|
  empty 137

private theorem cases137 : Covers 137 145 :=
  cons (certify 137 16833 773 185959 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 138 64 787 311 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 139 810 797 6221 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 140 30 809 113 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 141 269 811 1723 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 142 147 821 853 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 143 78 823 397 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 144 130 827 733 (by decide +kernel) (by decide +kernel)) <|
  empty 145

private theorem cases145 : Covers 145 153 :=
  cons (certify 145 208 829 1283 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 146 243 839 1543 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 147 55 853 257 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 148 22 857 79 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 149 72 859 359 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 150 140 863 809 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 151 17019 877 188281 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 152 213 881 1303 (by decide +kernel) (by decide +kernel)) <|
  empty 153

private theorem cases153 : Covers 153 161 :=
  cons (certify 153 52 883 239 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 154 600 887 4409 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 155 5910 907 58379 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 156 269 911 1723 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 157 108 919 593 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 158 1292 929 10597 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 159 4331 937 41389 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 160 321 941 2131 (by decide +kernel) (by decide +kernel)) <|
  empty 161

private theorem cases161 : Covers 161 169 :=
  cons (certify 161 96 947 503 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 162 1183 953 9551 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 163 10 967 29 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 164 2798 971 25367 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 165 53 977 241 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 166 60 983 281 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 167 30 991 113 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 168 82 997 421 (by decide +kernel) (by decide +kernel)) <|
  empty 169

private theorem cases169 : Covers 169 177 :=
  cons (certify 169 1584 1009 13337 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 170 32 1013 131 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 171 694 1019 5227 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 172 1678 1021 14303 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 173 29 1031 109 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 174 467 1033 3319 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 175 4330 1039 41387 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 176 938 1049 7369 (by decide +kernel) (by decide +kernel)) <|
  empty 177

private theorem cases177 : Covers 177 185 :=
  cons (certify 177 1588 1051 13397 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 178 21528 1061 243769 (by decide +kernel) (rank_large (by decide) count243769)) <|
  cons (certify 179 266 1063 1699 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 180 593 1069 4339 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 181 924 1087 7229 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 182 108 1091 593 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 183 22 1093 79 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 184 49 1097 227 (by decide +kernel) (by decide +kernel)) <|
  empty 185

private theorem cases185 : Covers 185 193 :=
  cons (certify 185 41 1103 179 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 186 1219 1109 9883 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 187 6118 1117 60689 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 188 77 1123 389 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 189 269 1129 1723 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 190 276 1151 1783 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 191 1299 1153 10651 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 192 394 1163 2707 (by decide +kernel) (by decide +kernel)) <|
  empty 193

private theorem cases193 : Covers 193 201 :=
  cons (certify 193 492 1171 3527 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 194 440 1181 3079 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 195 1463 1187 12241 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 196 54 1193 251 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 197 605 1201 4451 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 198 127 1213 709 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 199 22 1217 79 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 200 305 1223 2011 (by decide +kernel) (by decide +kernel)) <|
  empty 201

private theorem cases201 : Covers 201 209 :=
  cons (certify 201 25 1229 97 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 202 63 1231 307 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 203 503 1237 3593 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 204 661 1249 4943 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 205 357 1259 2399 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 206 239 1277 1499 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 207 106 1279 577 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 208 145 1283 829 (by decide +kernel) (by decide +kernel)) <|
  empty 209

private theorem cases209 : Covers 209 217 :=
  cons (certify 209 740 1289 5639 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 210 424 1291 2939 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 211 3514 1297 32779 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 212 6 1301 13 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 213 152 1303 881 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 214 796 1307 6101 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 215 2402 1319 21397 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 216 45961 1321 558529 (by decide +kernel) (rank_large (by decide) count558529)) <|
  empty 217

private theorem cases217 : Covers 217 225 :=
  cons (certify 217 2848 1327 25889 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 218 2912 1361 26513 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 219 1471 1367 12301 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 220 2089 1373 18229 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 221 1944 1381 16843 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 222 503 1399 3593 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 223 355 1409 2389 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 224 2181 1423 19231 (by decide +kernel) (by decide +kernel)) <|
  empty 225

private theorem cases225 : Covers 225 233 :=
  cons (certify 225 145 1427 829 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 226 120 1429 659 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 227 3983 1433 37591 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 228 145 1439 829 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 229 1429 1447 11927 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 230 9195 1451 95393 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 231 323 1453 2141 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 232 77169 1459 981439 (by decide +kernel) (rank_large (by decide) count981439)) <|
  empty 233

private theorem cases233 : Covers 233 241 :=
  cons (certify 233 692 1471 5197 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 234 728 1481 5507 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 235 7431 1483 75403 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 236 297 1487 1951 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 237 733 1489 5557 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 238 60 1493 281 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 239 206 1499 1277 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 240 161 1511 947 (by decide +kernel) (by decide +kernel)) <|
  empty 241

private theorem cases241 : Covers 241 249 :=
  cons (certify 241 1524 1523 12781 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 242 148815 1531 1998277 (by decide +kernel) (rank_large (by decide) count1998277)) <|
  cons (certify 243 146 1543 839 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 244 166 1549 983 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 245 1632 1553 13799 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 246 36548 1559 434831 (by decide +kernel) (rank_large (by decide) count434831)) <|
  cons (certify 247 43 1567 191 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 248 402 1571 2753 (by decide +kernel) (by decide +kernel)) <|
  empty 249

private theorem cases249 : Covers 249 257 :=
  cons (certify 249 536 1579 3863 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 250 42288 1583 509947 (by decide +kernel) (rank_large (by decide) count509947)) <|
  cons (certify 251 8007 1597 81899 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 252 134 1601 757 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 253 109 1607 599 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 254 15327 1609 167863 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 255 29059 1613 338269 (by decide +kernel) (rank_large (by decide) count338269)) <|
  cons (certify 256 714 1619 5413 (by decide +kernel) (by decide +kernel)) <|
  empty 257

private theorem cases257 : Covers 257 265 :=
  cons (certify 257 705 1621 5323 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 258 304 1627 2003 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 259 41679 1637 501821 (by decide +kernel) (rank_large (by decide) count501821)) <|
  cons (certify 260 4721 1657 45541 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 261 149 1663 859 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 262 100 1667 541 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 263 54 1669 251 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 264 421 1693 2909 (by decide +kernel) (by decide +kernel)) <|
  empty 265

private theorem cases265 : Covers 265 273 :=
  cons (certify 265 312 1697 2069 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 266 179 1699 1063 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 267 962 1709 7577 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 268 342 1721 2297 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 269 141 1723 811 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 270 116 1733 641 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 271 1323 1741 10883 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 272 18 1747 61 (by decide +kernel) (by decide +kernel)) <|
  empty 273

private theorem cases273 : Covers 273 281 :=
  cons (certify 273 104 1753 569 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 274 471 1759 3343 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 275 426 1777 2957 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 276 190 1783 1151 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 277 693 1787 5209 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 278 12 1789 37 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 279 475 1801 3371 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 280 522 1811 3739 (by decide +kernel) (by decide +kernel)) <|
  empty 281

private theorem cases281 : Covers 281 289 :=
  cons (certify 281 276 1823 1783 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 282 1136 1831 9161 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 283 759 1847 5783 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 284 366 1861 2473 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 285 32 1867 131 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 286 28 1871 107 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 287 90 1873 463 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 288 82 1877 421 (by decide +kernel) (by decide +kernel)) <|
  empty 289

private theorem cases289 : Covers 289 297 :=
  cons (certify 289 729 1879 5519 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 290 27 1889 103 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 291 74 1901 373 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 292 5694 1907 56113 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 293 528 1913 3797 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 294 1111 1931 8933 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 295 742 1933 5647 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 296 645 1949 4793 (by decide +kernel) (by decide +kernel)) <|
  empty 297

private theorem cases297 : Covers 297 305 :=
  cons (certify 297 16 1951 53 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 298 103 1973 563 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 299 13607 1979 147209 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 300 73 1987 367 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 301 10389 1993 109279 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 302 1475 1997 12347 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 303 98 1999 521 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 304 258 2003 1627 (by decide +kernel) (by decide +kernel)) <|
  empty 305

private theorem cases305 : Covers 305 313 :=
  cons (certify 305 200 2011 1223 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 306 4264 2017 40709 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 307 58 2027 271 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 308 2166 2029 19073 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 309 61 2039 283 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 310 700 2053 5279 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 311 5291 2063 51691 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 312 265 2069 1697 (by decide +kernel) (by decide +kernel)) <|
  empty 313

private theorem cases313 : Covers 313 321 :=
  cons (certify 313 26892 2081 311183 (by decide +kernel) (rank_large (by decide) count311183)) <|
  cons (certify 314 816 2083 6271 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 315 1919 2087 16573 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 316 1537 2089 12911 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 317 108 2099 593 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 318 995 2111 7877 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 319 5835 2113 57593 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 320 1113 2129 8951 (by decide +kernel) (by decide +kernel)) <|
  empty 321

private theorem cases321 : Covers 321 329 :=
  cons (certify 321 160 2131 941 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 322 664 2137 4967 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 323 231 2141 1453 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 324 3326 2143 30851 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 325 1165 2153 9419 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 326 1091 2161 8747 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 327 3643 2179 34057 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 328 61 2203 283 (by decide +kernel) (by decide +kernel)) <|
  empty 329

private theorem cases329 : Covers 329 337 :=
  cons (certify 329 524 2207 3767 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 330 571 2213 4153 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 331 4327 2221 41351 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 332 398 2237 2729 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 333 572 2239 4157 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 334 412 2243 2837 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 335 1187 2251 9619 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 336 111898 2267 1467773 (by decide +kernel) (rank_large (by decide) count1467773)) <|
  empty 337

private theorem cases337 : Covers 337 345 :=
  cons (certify 337 2668 2269 23993 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 338 359 2273 2417 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 339 2551 2281 22853 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 340 22638 2287 257497 (by decide +kernel) (rank_large (by decide) count257497)) <|
  cons (certify 341 30440 2293 355783 (by decide +kernel) (rank_large (by decide) count355783)) <|
  cons (certify 342 268 2297 1721 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 343 1107 2309 8887 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 344 101 2311 547 (by decide +kernel) (by decide +kernel)) <|
  empty 345

private theorem cases345 : Covers 345 353 :=
  cons (certify 345 1721 2333 14713 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 346 744 2339 5653 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 347 15 2341 47 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 348 1589 2347 13399 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 349 756 2351 5743 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 350 3188 2357 29339 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 351 470 2371 3331 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 352 1450 2377 12109 (by decide +kernel) (by decide +kernel)) <|
  empty 353

private theorem cases353 : Covers 353 361 :=
  cons (certify 353 792 2381 6073 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 354 715 2383 5417 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 355 223 2389 1409 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 356 89 2393 461 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 357 188 2399 1123 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 358 4155 2411 39499 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 359 42 2417 181 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 360 106 2423 577 (by decide +kernel) (by decide +kernel)) <|
  empty 361

private theorem cases361 : Covers 361 369 :=
  cons (certify 361 120 2437 659 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 362 24 2441 89 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 363 47 2447 211 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 364 622 2459 4597 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 365 60 2467 281 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 366 284 2473 1861 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 367 1851 2477 15887 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 368 74 2503 373 (by decide +kernel) (by decide +kernel)) <|
  empty 369

private theorem cases369 : Covers 369 377 :=
  cons (certify 369 2716 2521 24473 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 370 11095 2531 117577 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 371 999 2539 7907 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 372 9773 2543 102059 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 373 13 2549 41 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 374 411 2551 2833 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 375 971 2557 7649 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 376 117 2579 643 (by decide +kernel) (by decide +kernel)) <|
  empty 377

private theorem cases377 : Covers 377 385 :=
  cons (certify 377 188 2591 1123 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 378 32 2593 131 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 379 118767 2609 1565737 (by decide +kernel) (rank_large (by decide) count1565737)) <|
  cons (certify 380 62 2617 293 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 381 1492 2621 12497 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 382 8268 2633 84869 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 383 2174 2647 19163 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 384 626 2657 4639 (by decide +kernel) (by decide +kernel)) <|
  empty 385

private theorem cases385 : Covers 385 393 :=
  cons (certify 385 10257 2659 107791 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 386 455 2663 3217 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 387 703 2671 5303 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 388 2173 2677 19157 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 389 869 2683 6737 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 390 1075 2687 8629 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 391 13006 2689 139969 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 392 417 2693 2879 (by decide +kernel) (by decide +kernel)) <|
  empty 393

private theorem cases393 : Covers 393 401 :=
  cons (certify 393 24617 2699 282143 (by decide +kernel) (rank_large (by decide) count282143)) <|
  cons (certify 394 192 2707 1163 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 395 8610 2711 88873 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 396 10141 2713 106373 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 397 1677 2719 14293 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 398 332 2729 2237 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 399 2059 2731 17959 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 400 133 2741 751 (by decide +kernel) (by decide +kernel)) <|
  empty 401

private theorem cases401 : Covers 401 409 :=
  cons (certify 401 9 2749 23 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 402 248 2753 1571 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 403 55 2767 257 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 404 62 2777 293 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 405 520 2789 3727 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 406 8644 2791 89237 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 407 2858 2797 25981 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 408 57677 2801 715073 (by decide +kernel) (rank_large (by decide) count715073)) <|
  empty 409

private theorem cases409 : Covers 409 417 :=
  cons (certify 409 436 2803 3041 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 410 984 2819 7757 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 411 374 2833 2551 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 412 334 2837 2243 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 413 1725 2843 14737 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 414 434276 2851 6334333 (by decide +kernel) (rank_large (by decide) count6334333)) <|
  cons (certify 415 538 2857 3881 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 416 434 2861 3023 (by decide +kernel) (by decide +kernel)) <|
  empty 417

private theorem cases417 : Covers 417 425 :=
  cons (certify 417 392 2879 2693 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 418 2727 2887 24611 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 419 266 2897 1699 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 420 545 2903 3929 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 421 93 2909 487 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 422 428 2917 2969 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 423 955 2927 7537 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 424 210 2939 1291 (by decide +kernel) (by decide +kernel)) <|
  empty 425

private theorem cases425 : Covers 425 433 :=
  cons (certify 425 2705 2953 24371 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 426 275 2957 1777 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 427 223 2963 1409 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 428 422 2969 2917 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 429 493 2971 3529 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 430 300 2999 1987 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 431 459 3001 3253 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 432 530 3011 3821 (by decide +kernel) (by decide +kernel)) <|
  empty 433

private theorem cases433 : Covers 433 441 :=
  cons (certify 433 1641 3019 13883 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 434 416 3023 2861 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 435 670295 3037 10091629 (by decide +kernel) (rank_large (by decide) count10091629)) <|
  cons (certify 436 253 3041 1607 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 437 192 3049 1163 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 438 16732 3061 184837 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 439 7146 3067 72211 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 440 194 3079 1181 (by decide +kernel) (by decide +kernel)) <|
  empty 441

private theorem cases441 : Covers 441 449 :=
  cons (certify 441 33361 3083 393557 (by decide +kernel) (rank_large (by decide) count393557)) <|
  cons (certify 442 3043 3089 27883 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 443 2594 3109 23269 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 444 481 3119 3433 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 445 157333 3121 2122151 (by decide +kernel) (rank_large (by decide) count2122151)) <|
  cons (certify 446 692 3137 5197 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 447 110 3163 601 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 448 12090 3167 129169 (by decide +kernel) (by decide +kernel)) <|
  empty 449

private theorem cases449 : Covers 449 457 :=
  cons (certify 449 85416 3169 1095733 (by decide +kernel) (rank_large (by decide) count1095733)) <|
  cons (certify 450 65032 3181 814747 (by decide +kernel) (rank_large (by decide) count814747)) <|
  cons (certify 451 1615 3187 13679 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 452 110 3191 601 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 453 4172 3203 39679 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 454 1612 3209 13633 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 455 386 3217 2663 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 456 1901 3221 16411 (by decide +kernel) (by decide +kernel)) <|
  empty 457

private theorem cases457 : Covers 457 465 :=
  cons (certify 457 681 3229 5099 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 458 44912 3251 544487 (by decide +kernel) (rank_large (by decide) count544487)) <|
  cons (certify 459 431 3253 3001 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 460 70 3257 349 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 461 404 3259 2777 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 462 4423 3271 42307 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 463 394 3299 2707 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 464 914 3301 7129 (by decide +kernel) (by decide +kernel)) <|
  empty 465

private theorem cases465 : Covers 465 473 :=
  cons (certify 465 49 3307 227 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 466 463 3313 3299 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 467 38 3319 163 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 468 1414 3323 11801 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 469 61 3329 283 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 470 15 3331 47 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 471 274 3343 1759 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 472 6397 3347 63793 (by decide +kernel) (by decide +kernel)) <|
  empty 473

private theorem cases473 : Covers 473 481 :=
  cons (certify 473 4668 3359 44927 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 474 9967 3361 104381 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 475 279 3371 1801 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 476 4854 3373 47051 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 477 6853 3389 68963 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 478 6220 3391 61861 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 479 3398 3407 31573 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 480 2641 3413 23747 (by decide +kernel) (by decide +kernel)) <|
  empty 481

private theorem cases481 : Covers 481 489 :=
  cons (certify 481 444 3433 3119 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 482 59 3449 277 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 483 778 3457 5923 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 484 2061 3461 17977 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 485 25701 3463 296129 (by decide +kernel) (rank_large (by decide) count296129)) <|
  cons (certify 486 26644 3467 307969 (by decide +kernel) (rank_large (by decide) count307969)) <|
  cons (certify 487 6 3469 13 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 488 258 3491 1627 (by decide +kernel) (by decide +kernel)) <|
  empty 489

private theorem cases489 : Covers 489 497 :=
  cons (certify 489 11561 3499 122957 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 490 14559 3511 158507 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 491 582 3517 4243 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 492 193 3527 1171 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 493 429 3529 2971 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 494 21191 3533 239611 (by decide +kernel) (rank_large (by decide) count239611)) <|
  cons (certify 495 6794 3539 68261 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 496 514 3541 3677 (by decide +kernel) (by decide +kernel)) <|
  empty 497

private theorem cases497 : Covers 497 505 :=
  cons (certify 497 8 3547 19 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 498 64 3557 311 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 499 127 3559 709 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 500 11789 3571 125651 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 501 155624 3581 2097383 (by decide +kernel) (rank_large (by decide) count2097383)) <|
  cons (certify 502 124 3583 683 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 503 203 3593 1237 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 504 3146 3607 28901 (by decide +kernel) (by decide +kernel)) <|
  empty 505

private theorem cases505 : Covers 505 513 :=
  cons (certify 505 985 3613 7759 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 506 567 3617 4127 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 507 2822 3623 25621 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 508 649 3631 4817 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 509 636 3637 4721 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 510 3020 3643 27691 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 511 27 3659 103 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 512 11130 3671 117959 (by decide +kernel) (by decide +kernel)) <|
  empty 513

private theorem cases513 : Covers 513 521 :=
  cons (certify 513 97 3673 509 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 514 496 3677 3541 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 515 770 3691 5857 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 516 374 3697 2551 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 517 2461 3701 21961 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 518 107 3709 587 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 519 683 3719 5107 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 520 405 3727 2789 (by decide +kernel) (by decide +kernel)) <|
  empty 521

private theorem cases521 : Covers 521 529 :=
  cons (certify 521 3809 3733 35851 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 522 280 3739 1811 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 523 543 3761 3919 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 524 329 3767 2207 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 525 2549 3769 22811 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 526 13167 3779 141793 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 527 2643 3793 23761 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 528 293 3797 1913 (by decide +kernel) (by decide +kernel)) <|
  empty 529

private theorem cases529 : Covers 529 537 :=
  cons (certify 529 888 3803 6907 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 530 200 3821 1223 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 531 17279 3823 191459 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 532 4573 3833 43961 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 533 60 3847 281 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 534 196 3851 1193 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 535 2170 3853 19121 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 536 249 3863 1579 (by decide +kernel) (by decide +kernel)) <|
  empty 537

private theorem cases537 : Covers 537 545 :=
  cons (certify 537 193 3877 1171 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 538 415 3881 2857 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 539 206 3889 1277 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 540 4798 3907 46439 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 541 4 3911 7 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 542 428 3917 2969 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 543 523 3919 3761 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 544 858 3923 6659 (by decide +kernel) (by decide +kernel)) <|
  empty 545

private theorem cases545 : Covers 545 553 :=
  cons (certify 545 420 3929 2903 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 546 199 3931 1217 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 547 858 3943 6659 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 548 7725 3947 78779 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 549 1136 3967 9161 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 550 8412 3989 86501 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 551 1203 4001 9749 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 552 89 4003 461 (by decide +kernel) (by decide +kernel)) <|
  empty 553

private theorem cases553 : Covers 553 561 :=
  cons (certify 553 6148 4007 61027 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 554 19520 4013 218941 (by decide +kernel) (rank_large (by decide) count218941)) <|
  cons (certify 555 239 4019 1499 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 556 4509 4021 43177 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 557 2133 4027 18679 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 558 460 4049 3257 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 559 5526 4051 54323 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 560 597 4057 4373 (by decide +kernel) (by decide +kernel)) <|
  empty 561

private theorem cases561 : Covers 561 569 :=
  cons (certify 561 89 4073 461 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 562 1107 4079 8887 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 563 686 4091 5147 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 564 4025 4093 38119 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 565 88 4099 457 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 566 228 4111 1439 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 567 506 4127 3617 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 568 2682 4129 24103 (by decide +kernel) (by decide +kernel)) <|
  empty 569

private theorem cases569 : Covers 569 577 :=
  cons (certify 569 2241 4133 19801 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 570 11840 4139 126227 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 571 330 4153 2213 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 572 333 4157 2239 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 573 272 4159 1747 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 574 13212 4177 142327 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 575 179 4201 1063 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 576 434 4211 3023 (by decide +kernel) (by decide +kernel)) <|
  empty 577

private theorem cases577 : Covers 577 585 :=
  cons (certify 577 2040 4217 17783 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 578 1547 4219 12983 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 579 21367 4229 241771 (by decide +kernel) (rank_large (by decide) count241771)) <|
  cons (certify 580 6510 4231 65147 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 581 2229 4241 19697 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 582 491 4243 3517 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 583 29011 4253 337681 (by decide +kernel) (rank_large (by decide) count337681)) <|
  cons (certify 584 1466 4259 12263 (by decide +kernel) (by decide +kernel)) <|
  empty 585

private theorem cases585 : Covers 585 593 :=
  cons (certify 585 769 4261 5851 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 586 999 4271 7907 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 587 6407 4273 63901 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 588 317 4283 2099 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 589 1152 4289 9311 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 590 594164 4297 8867293 (by decide +kernel) (rank_large (by decide) count8867293)) <|
  cons (certify 591 5990 4327 59233 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 592 9 4337 23 (by decide +kernel) (by decide +kernel)) <|
  empty 593

private theorem cases593 : Covers 593 601 :=
  cons (certify 593 180 4339 1069 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 594 1552 4349 13033 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 595 2175 4357 19181 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 596 35673 4363 423667 (by decide +kernel) (rank_large (by decide) count423667)) <|
  cons (certify 597 560 4373 4057 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 598 1332 4391 10973 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 599 669915 4397 10085311 (by decide +kernel) (rank_large (by decide) count10085311)) <|
  cons (certify 600 154 4409 887 (by decide +kernel) (by decide +kernel)) <|
  empty 601

private theorem cases601 : Covers 601 609 :=
  cons (certify 601 816 4421 6271 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 602 603 4423 4441 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 603 98 4441 521 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 604 12613 4447 135409 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 605 197 4451 1201 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 606 248932 4457 3481241 (by decide +kernel) (rank_large (by decide) count3481241)) <|
  cons (certify 607 2619 4463 23557 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 608 2 4481 3 (by decide +kernel) (by decide +kernel)) <|
  empty 609

private theorem cases609 : Covers 609 617 :=
  cons (certify 609 136 4483 769 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 610 2728 4493 24623 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 611 1647 4507 13931 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 612 7373 4513 74761 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 613 852 4517 6581 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 614 47 4519 211 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 615 4315 4523 41221 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 616 541 4547 3911 (by decide +kernel) (by decide +kernel)) <|
  empty 617

private theorem cases617 : Covers 617 625 :=
  cons (certify 617 536 4549 3863 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 618 1144 4561 9227 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 619 1546 4567 12979 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 620 893 4583 6959 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 621 2048 4591 17863 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 622 364 4597 2459 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 623 779 4603 5927 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 624 82 4621 421 (by decide +kernel) (by decide +kernel)) <|
  empty 625

private theorem cases625 : Covers 625 633 :=
  cons (certify 625 3660 4637 34261 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 626 384 4639 2657 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 627 998 4643 7901 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 628 6933 4649 69959 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 629 9021 4651 93407 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 630 1268 4657 10333 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 631 1282 4663 10477 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 632 18 4673 61 (by decide +kernel) (by decide +kernel)) <|
  empty 633

private theorem cases633 : Covers 633 641 :=
  cons (certify 633 2393 4679 21317 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 634 1680 4691 14323 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 635 734 4703 5563 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 636 509 4721 3637 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 637 768 4723 5849 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 638 1116 4729 8971 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 639 11 4733 31 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 640 4633 4751 44563 (by decide +kernel) (by decide +kernel)) <|
  empty 641

private theorem cases641 : Covers 641 649 :=
  cons (certify 641 12000 4759 128189 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 642 1075 4783 8629 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 643 8119 4787 83137 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 644 2246 4789 19853 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 645 296 4793 1949 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 646 1788 4799 15307 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 647 146 4801 839 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 648 3233 4813 29851 (by decide +kernel) (by decide +kernel)) <|
  empty 649

private theorem cases649 : Covers 649 657 :=
  cons (certify 649 508 4817 3631 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 650 4736 4831 45697 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 651 8815 4861 91151 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 652 5709 4871 56269 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 653 1029 4877 8209 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 654 236 4889 1487 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 655 10558 4903 111269 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 656 7634 4909 77687 (by decide +kernel) (by decide +kernel)) <|
  empty 657

private theorem cases657 : Covers 657 665 :=
  cons (certify 657 8768 4919 90583 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 658 1104 4931 8861 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 659 7386 4933 74891 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 660 13649 4937 147671 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 661 204 4943 1249 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 662 2003 4951 17417 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 663 523 4957 3761 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 664 322 4967 2137 (by decide +kernel) (by decide +kernel)) <|
  empty 665

private theorem cases665 : Covers 665 673 :=
  cons (certify 665 1265 4969 10313 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 666 4051 4973 38377 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 667 286 4987 1871 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 668 11334 4993 120397 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 669 11213 4999 118967 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 670 1140 5003 9199 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 671 2462 5009 21977 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 672 26 5011 101 (by decide +kernel) (by decide +kernel)) <|
  empty 673

private theorem cases673 : Covers 673 681 :=
  cons (certify 673 1908 5021 16453 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 674 947 5023 7481 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 675 16670 5039 184073 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 676 34021 5051 402263 (by decide +kernel) (rank_large (by decide) count402263)) <|
  cons (certify 677 17328 5059 192013 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 678 1076 5077 8641 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 679 1227 5081 9949 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 680 2522 5087 22567 (by decide +kernel) (by decide +kernel)) <|
  empty 681

private theorem cases681 : Covers 681 689 :=
  cons (certify 681 329 5099 2207 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 682 3208 5101 29567 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 683 47 5107 211 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 684 152894 5113 2057441 (by decide +kernel) (rank_large (by decide) count2057441)) <|
  cons (certify 685 1588 5119 13397 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 686 563 5147 4091 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 687 323 5153 2141 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 688 1417 5167 11821 (by decide +kernel) (by decide +kernel)) <|
  empty 689

private theorem cases689 : Covers 689 697 :=
  cons (certify 689 44 5171 193 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 690 15248 5179 166919 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 691 2490 5189 22229 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 692 233 5197 1471 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 693 277 5209 1787 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 694 171 5227 1019 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 695 291 5231 1901 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 696 274 5233 1759 (by decide +kernel) (by decide +kernel)) <|
  empty 697

private theorem cases697 : Covers 697 705 :=
  cons (certify 697 50401 5237 617119 (by decide +kernel) (rank_large (by decide) count617119)) <|
  cons (certify 698 28931 5261 336689 (by decide +kernel) (rank_large (by decide) count336689)) <|
  cons (certify 699 1879 5273 16141 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 700 310 5279 2053 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 701 252 5281 1601 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 702 10231 5297 107449 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 703 163 5303 967 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 704 897 5309 6977 (by decide +kernel) (by decide +kernel)) <|
  empty 705

private theorem cases705 : Covers 705 713 :=
  cons (certify 705 257 5323 1621 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 706 499 5333 3559 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 707 911 5347 7109 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 708 814 5351 6263 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 709 277 5381 1787 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 710 779 5387 5927 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 711 566 5393 4111 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 712 805 5399 6197 (by decide +kernel) (by decide +kernel)) <|
  empty 713

private theorem cases713 : Covers 713 721 :=
  cons (certify 713 98801 5407 1282649 (by decide +kernel) (rank_large (by decide) count1282649)) <|
  cons (certify 714 256 5413 1619 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 715 354 5417 2383 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 716 1254 5419 10223 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 717 2008 5431 17467 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 718 9396 5437 97771 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 719 6 5441 13 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 720 373 5443 2549 (by decide +kernel) (by decide +kernel)) <|
  empty 721

private theorem cases721 : Covers 721 729 :=
  cons (certify 721 4 5449 7 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 722 8712 5471 89983 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 723 959 5477 7559 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 724 26158 5479 301933 (by decide +kernel) (rank_large (by decide) count301933)) <|
  cons (certify 725 1784 5483 15277 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 726 95 5501 499 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 727 798 5503 6121 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 728 234 5507 1481 (by decide +kernel) (by decide +kernel)) <|
  empty 729

private theorem cases729 : Covers 729 737 :=
  cons (certify 729 289 5519 1879 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 730 55 5521 257 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 731 231 5527 1453 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 732 2297 5531 20341 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 733 237 5557 1489 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 734 132 5563 743 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 735 502 5569 3583 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 736 4114 5573 39089 (by decide +kernel) (by decide +kernel)) <|
  empty 737

private theorem cases737 : Covers 737 745 :=
  cons (certify 737 1577 5581 13267 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 738 392 5591 2693 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 739 4911 5623 47639 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 740 209 5639 1289 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 741 3064 5641 28087 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 742 295 5647 1933 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 743 882 5651 6857 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 744 146 5653 839 (by decide +kernel) (by decide +kernel)) <|
  empty 745

private theorem cases745 : Covers 745 753 :=
  cons (certify 745 945 5657 7459 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 746 8 5659 19 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 747 2098 5669 18307 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 748 1830 5683 15679 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 749 17261 5689 191173 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 750 95 5693 499 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 751 1854 5701 15907 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 752 1322 5711 10867 (by decide +kernel) (by decide +kernel)) <|
  empty 753

private theorem cases753 : Covers 753 761 :=
  cons (certify 753 2872 5717 26119 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 754 1312 5737 10771 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 755 3839 5741 36151 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 756 349 5743 2351 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 757 3120 5749 28649 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 758 996 5779 7879 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 759 283 5783 1847 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 760 961 5791 7573 (by decide +kernel) (by decide +kernel)) <|
  empty 761

private theorem cases761 : Covers 761 769 :=
  cons (certify 761 68 5801 337 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 762 1783 5807 15271 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 763 3310 5813 30689 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 764 1038 5821 8273 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 765 400 5827 2741 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 766 843 5839 6521 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 767 18291 5843 203857 (by decide +kernel) (rank_large (by decide) count203857)) <|
  cons (certify 768 637 5849 4723 (by decide +kernel) (by decide +kernel)) <|
  empty 769

private theorem cases769 : Covers 769 777 :=
  cons (certify 769 585 5851 4261 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 770 515 5857 3691 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 771 14 5861 43 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 772 8638 5867 89189 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 773 1557 5869 13093 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 774 71 5879 353 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 775 19018 5881 212593 (by decide +kernel) (rank_large (by decide) count212593)) <|
  cons (certify 776 1434 5897 11959 (by decide +kernel) (by decide +kernel)) <|
  empty 777

private theorem cases777 : Covers 777 785 :=
  cons (certify 777 2825 5903 25643 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 778 483 5923 3457 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 779 623 5927 4603 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 780 4238 5939 40427 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 781 496 5953 3541 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 782 4308 5981 41177 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 783 11 5987 31 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 784 1290 6007 10567 (by decide +kernel) (by decide +kernel)) <|
  empty 785

private theorem cases785 : Covers 785 793 :=
  cons (certify 785 2300 6011 20357 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 786 5680 6029 55949 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 787 903 6037 7019 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 788 27197 6043 315011 (by decide +kernel) (rank_large (by decide) count315011)) <|
  cons (certify 789 14629 6047 159403 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 790 97828 6053 1268929 (by decide +kernel) (rank_large (by decide) count1268929)) <|
  cons (certify 791 8171 6067 83737 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 792 353 6073 2381 (by decide +kernel) (by decide +kernel)) <|
  empty 793

private theorem cases793 : Covers 793 801 :=
  cons (certify 793 3081 6079 28289 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 794 1520 6089 12739 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 795 2975 6091 27127 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 796 214 6101 1307 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 797 7320 6113 74197 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 798 727 6121 5503 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 799 714 6131 5413 (by decide +kernel) (by decide +kernel)) <|
  cons (certify 800 714 6133 5413 (by decide +kernel) (by decide +kernel)) <|
  empty 801

private theorem allCases : Covers 1 801 :=
  (join (join (join (join (join (join cases1 (join cases9 cases17)) (join cases25 (join cases33 cases41))) (join (join cases49 (join cases57 cases65)) (join cases73 (join cases81 cases89)))) (join (join (join cases97 (join cases105 cases113)) (join cases121 (join cases129 cases137))) (join (join cases145 (join cases153 cases161)) (join (join cases169 cases177) (join cases185 cases193))))) (join (join (join (join cases201 (join cases209 cases217)) (join cases225 (join cases233 cases241))) (join (join cases249 (join cases257 cases265)) (join cases273 (join cases281 cases289)))) (join (join (join cases297 (join cases305 cases313)) (join cases321 (join cases329 cases337))) (join (join cases345 (join cases353 cases361)) (join (join cases369 cases377) (join cases385 cases393)))))) (join (join (join (join (join cases401 (join cases409 cases417)) (join cases425 (join cases433 cases441))) (join (join cases449 (join cases457 cases465)) (join cases473 (join cases481 cases489)))) (join (join (join cases497 (join cases505 cases513)) (join cases521 (join cases529 cases537))) (join (join cases545 (join cases553 cases561)) (join (join cases569 cases577) (join cases585 cases593))))) (join (join (join (join cases601 (join cases609 cases617)) (join cases625 (join cases633 cases641))) (join (join cases649 (join cases657 cases665)) (join cases673 (join cases681 cases689)))) (join (join (join cases697 (join cases705 cases713)) (join cases721 (join cases729 cases737))) (join (join cases745 (join cases753 cases761)) (join (join cases769 cases777) (join cases785 cases793)))))))

end PrimeDiv800

theorem OMA.solution : OMA.R_oeis_a247975_R1.H1 := by
  intro n hn hb
  exact PrimeDiv800.allCases n hn (by omega)
