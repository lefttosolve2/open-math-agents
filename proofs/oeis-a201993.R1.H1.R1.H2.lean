import OMAReductions.R_oeis_a201993_R1_H1_R1
import Mathlib

/-! Integer-grid certificates derived from https://www.packomania.com/cci/cci.html. -/

private theorem packingOfFineGrid (n k : ℕ) (u v : Fin k → ℤ) (hn : 1 ≤ n)
    (hball : ∀ i, u i ^ 2 + v i ^ 2 ≤ ((n : ℤ) - 1) ^ 2 * 100000 ^ 2)
    (hsep : ∀ i j, i ≠ j → 4 * 100000 ^ 2 ≤ (u i - u j) ^ 2 + (v i - v j) ^ 2) :
    ∃ c : Fin k → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖c i‖ ≤ (n : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let c (i : Fin k) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(u i : ℝ) / 100000, (v i : ℝ) / 100000]
  have hr : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  refine ⟨c, ?_, ?_⟩
  · intro i
    have h : (u i : ℝ) ^ 2 + (v i : ℝ) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 * 100000 ^ 2 := by
      exact_mod_cast hball i
    apply (sq_le_sq₀ (norm_nonneg _) hr).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change ((u i : ℝ) / 100000) ^ 2 + ((v i : ℝ) / 100000) ^ 2 ≤ ((n : ℝ) - 1) ^ 2
    nlinarith only [h]
  · intro i j hij
    have h : 4 * 100000 ^ 2 ≤ ((u i : ℝ) - (u j : ℝ)) ^ 2 + ((v i : ℝ) - (v j : ℝ)) ^ 2 := by
      exact_mod_cast hsep i j hij
    rw [dist_eq_norm]
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (2 : ℝ) ^ 2 ≤ ((u i : ℝ) / 100000 - (u j : ℝ) / 100000) ^ 2 +
      ((v i : ℝ) / 100000 - (v j : ℝ) / 100000) ^ 2
    nlinarith only [h]


private theorem sepGrid (k : ℕ) (x y : ℕ → ℤ) (cut : ℕ → ℕ)
    (hmono : Monotone (fun i : Fin k => x i.val))
    (hcut : ∀ i : Fin k, i.val < cut i.val ∧ cut i.val ≤ k)
    (hfar : ∀ i : Fin k,
      cut i.val < k → 2 * 100000 ≤ x (cut i.val) - x i.val)
    (hnear : ∀ i : Fin k, ∀ j ∈ List.range' (i.val + 1) (cut i.val - (i.val + 1)),
      4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2) :
    ∀ i j : Fin k, i ≠ j →
      4 * 100000 ^ 2 ≤ (x i.val - x j.val) ^ 2 + (y i.val - y j.val) ^ 2 := by
  have forward (i j : Fin k) (hij : i < j) :
      4 * 100000 ^ 2 ≤ (x i.val - x j.val) ^ 2 + (y i.val - y j.val) ^ 2 := by
    by_cases hj : j.val < cut i.val
    · apply hnear i j.val
      rw [List.mem_range'_1, Nat.add_sub_of_le (show i.val + 1 ≤ cut i.val from (hcut i).1)]
      exact ⟨hij, hj⟩
    · have hle : cut i.val ≤ j.val := Nat.le_of_not_gt hj
      have hck : cut i.val < k := hle.trans_lt j.isLt
      have hx : x (cut i.val) ≤ x j.val :=
        hmono (show (⟨cut i.val, hck⟩ : Fin k) ≤ j from hle)
      have hd : 2 * 100000 ≤ x j.val - x i.val := by linarith [hfar i hck]
      have hs : (2 * 100000 : ℤ) ^ 2 ≤ (x j.val - x i.val) ^ 2 :=
        (sq_le_sq₀ (by norm_num) (by linarith)).mpr hd
      nlinarith only [hs, sq_nonneg (y i.val - y j.val)]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact forward i j h
  · have hs := forward j i h
    nlinarith only [hs]


/-! The integer grid is sorted horizontally. Each row gives the index where
horizontal separation begins to imply disjointness. The pairwise certificate
only evaluates the remaining strips. -/

private def grid16 (i : ℕ) : ℤ × ℤ × ℕ :=
  if i < 106 then
    if i < 53 then
      if i < 26 then
        if i < 13 then
          if i < 6 then
            if i < 3 then
              if i < 1 then
                (-1498470, 7960, 9)
              else
                if i < 2 then
                  (-1486160, -191860, 9)
                else
                  (-1482850, 215930, 10)
            else
              if i < 4 then
                (-1440830, 411680, 12)
              else
                if i < 5 then
                  (-1420880, -475990, 13)
                else
                  (-1344750, -661150, 14)
          else
            if i < 9 then
              if i < 7 then
                (-1320240, 99150, 20)
              else
                if i < 8 then
                  (-1319770, -303200, 20)
                else
                  (-1305490, 735650, 20)
            else
              if i < 11 then
                if i < 10 then
                  (-1284360, 536570, 22)
                else
                  (-1278220, 294890, 22)
              else
                if i < 12 then
                  (-1243300, -836430, 22)
                else
                  (-1233770, -104840, 22)
        else
          if i < 19 then
            if i < 16 then
              if i < 14 then
                (-1219670, -476580, 26)
              else
                if i < 15 then
                  (-1144550, -662150, 28)
                else
                  (-1129130, 830400, 29)
            else
              if i < 17 then
                (-1121750, -273740, 29)
              else
                if i < 18 then
                  (-1121750, 73020, 29)
                else
                  (-1121750, 419780, 29)
          else
            if i < 22 then
              if i < 20 then
                (-1120720, -994720, 32)
              else
                if i < 21 then
                  (-1103920, 626910, 35)
                else
                  (-1091230, 1026990, 35)
            else
              if i < 24 then
                if i < 23 then
                  (-1021650, -447110, 35)
                else
                  (-1021650, -100360, 35)
              else
                if i < 25 then
                  (-1021650, 246400, 35)
                else
                  (-1020080, -818950, 40)
      else
        if i < 39 then
          if i < 32 then
            if i < 29 then
              if i < 27 then
                (-945730, 750120, 43)
              else
                if i < 28 then
                  (-944590, 1163280, 43)
                else
                  (-935290, -628570, 44)
            else
              if i < 30 then
                (-921550, -273740, 44)
              else
                if i < 31 then
                  (-921550, 73020, 44)
                else
                  (-921550, 419780, 44)
          else
            if i < 35 then
              if i < 33 then
                (-919980, -992330, 49)
              else
                if i < 34 then
                  (-907860, -1192170, 49)
                else
                  (-907830, 946700, 49)
            else
              if i < 37 then
                if i < 36 then
                  (-821450, -793870, 50)
                else
                  (-821450, -447110, 50)
              else
                if i < 38 then
                  (-821450, -100360, 50)
                else
                  (-821450, 246400, 50)
        else
          if i < 46 then
            if i < 42 then
              if i < 40 then
                (-821450, 593160, 50)
              else
                if i < 41 then
                  (-774620, 1282750, 57)
                else
                  (-761190, 1083000, 57)
            else
              if i < 44 then
                if i < 43 then
                  (-747220, 783080, 59)
                else
                  (-740840, -1302550, 59)
              else
                if i < 45 then
                  (-721350, -967250, 59)
                else
                  (-721350, -620490, 59)
          else
            if i < 49 then
              if i < 47 then
                (-721350, -273740, 59)
              else
                if i < 48 then
                  (-721350, 73020, 59)
                else
                  (-721350, 419780, 59)
            else
              if i < 51 then
                if i < 50 then
                  (-622140, -1141290, 65)
                else
                  (-621250, -793870, 65)
              else
                if i < 52 then
                  (-621250, -447110, 65)
                else
                  (-621250, -100360, 65)
    else
      if i < 79 then
        if i < 66 then
          if i < 59 then
            if i < 56 then
              if i < 54 then
                (-621250, 246400, 65)
              else
                if i < 55 then
                  (-621250, 593160, 65)
                else
                  (-621030, 940050, 71)
            else
              if i < 57 then
                (-596710, 1374560, 73)
              else
                if i < 58 then
                  (-560600, -1389680, 74)
                else
                  (-555830, 1131090, 74)
          else
            if i < 62 then
              if i < 60 then
                (-521150, -967250, 74)
              else
                if i < 61 then
                  (-521150, -620490, 74)
                else
                  (-521150, -273740, 74)
            else
              if i < 64 then
                if i < 63 then
                  (-521150, 73020, 74)
                else
                  (-521150, 419780, 74)
              else
                if i < 65 then
                  (-521150, 766540, 74)
                else
                  (-421050, -1140630, 83)
        else
          if i < 72 then
            if i < 69 then
              if i < 67 then
                (-421050, -793870, 83)
              else
                if i < 68 then
                  (-421050, -447110, 83)
                else
                  (-421050, -100360, 83)
            else
              if i < 70 then
                (-421050, 246400, 83)
              else
                if i < 71 then
                  (-421050, 593160, 83)
                else
                  (-420830, 940050, 89)
          else
            if i < 75 then
              if i < 73 then
                (-415300, 1289890, 90)
              else
                if i < 74 then
                  (-368360, -1333780, 91)
                else
                  (-320950, -967250, 91)
            else
              if i < 77 then
                if i < 76 then
                  (-320950, -620490, 91)
                else
                  (-320950, -273740, 91)
              else
                if i < 78 then
                  (-320950, 73020, 91)
                else
                  (-320950, 419780, 91)
      else
        if i < 92 then
          if i < 85 then
            if i < 82 then
              if i < 80 then
                (-320950, 766540, 91)
              else
                if i < 81 then
                  (-320730, 1113430, 98)
                else
                  (-317370, 1464500, 100)
            else
              if i < 83 then
                (-232060, -1480420, 100)
              else
                if i < 84 then
                  (-220850, -1140630, 101)
                else
                  (-220850, -793870, 101)
          else
            if i < 88 then
              if i < 86 then
                (-220850, -447110, 101)
              else
                if i < 87 then
                  (-220850, -100360, 101)
                else
                  (-220850, 246400, 101)
            else
              if i < 90 then
                if i < 89 then
                  (-220850, 593160, 101)
                else
                  (-220620, 940050, 107)
              else
                if i < 91 then
                  (-215100, 1289890, 109)
                else
                  (-120750, -1314010, 109)
        else
          if i < 99 then
            if i < 95 then
              if i < 93 then
                (-120750, -967250, 109)
              else
                if i < 94 then
                  (-120750, -620490, 109)
                else
                  (-120750, -273740, 109)
            else
              if i < 97 then
                if i < 96 then
                  (-120750, 73020, 109)
                else
                  (-120750, 419780, 109)
              else
                if i < 98 then
                  (-120750, 766540, 109)
                else
                  (-120520, 1113430, 116)
          else
            if i < 102 then
              if i < 100 then
                (-119310, 1493740, 117)
              else
                if i < 101 then
                  (-22270, -1492730, 118)
                else
                  (-20650, -1140630, 118)
            else
              if i < 104 then
                if i < 103 then
                  (-20650, -793870, 118)
                else
                  (-20650, -447110, 118)
              else
                if i < 105 then
                  (-20650, -100360, 118)
                else
                  (-20650, 246400, 118)
  else
    if i < 159 then
      if i < 132 then
        if i < 119 then
          if i < 112 then
            if i < 109 then
              if i < 107 then
                (-20650, 593160, 118)
              else
                if i < 108 then
                  (-20420, 940050, 124)
                else
                  (-17390, 1321420, 127)
            else
              if i < 110 then
                (79450, -1314520, 127)
              else
                if i < 111 then
                  (79450, -967250, 127)
                else
                  (79450, -620490, 127)
          else
            if i < 115 then
              if i < 113 then
                (79450, -273740, 127)
              else
                if i < 114 then
                  (79450, 73020, 127)
                else
                  (79450, 419780, 127)
            else
              if i < 117 then
                if i < 116 then
                  (79450, 766540, 127)
                else
                  (79680, 1113450, 134)
              else
                if i < 118 then
                  (81850, 1496220, 136)
                else
                  (179560, -1140630, 136)
        else
          if i < 125 then
            if i < 122 then
              if i < 120 then
                (179560, -793870, 136)
              else
                if i < 121 then
                  (179560, -447110, 136)
                else
                  (179560, -100360, 136)
            else
              if i < 123 then
                (179560, 246400, 136)
              else
                if i < 124 then
                  (179560, 593160, 136)
                else
                  (179780, 940050, 142)
          else
            if i < 128 then
              if i < 126 then
                (179800, 1286820, 142)
              else
                if i < 127 then
                  (179990, -1487640, 143)
                else
                  (279650, -1314010, 145)
            else
              if i < 130 then
                if i < 129 then
                  (279660, -967250, 145)
                else
                  (279660, -620490, 145)
              else
                if i < 131 then
                  (279660, -273740, 145)
                else
                  (279660, 73020, 145)
      else
        if i < 145 then
          if i < 138 then
            if i < 135 then
              if i < 133 then
                (279660, 419780, 145)
              else
                if i < 134 then
                  (279660, 766540, 145)
                else
                  (279880, 1113430, 151)
            else
              if i < 136 then
                (280650, 1471870, 151)
              else
                if i < 137 then
                  (379760, -1140630, 154)
                else
                  (379760, -793870, 154)
          else
            if i < 141 then
              if i < 139 then
                (379760, -447110, 154)
              else
                if i < 140 then
                  (379760, -100360, 154)
                else
                  (379760, 246400, 154)
            else
              if i < 143 then
                if i < 142 then
                  (379760, 593160, 154)
                else
                  (379980, 940050, 157)
              else
                if i < 144 then
                  (380000, 1286800, 157)
                else
                  (441380, -1432010, 161)
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                (479860, -967250, 162)
              else
                if i < 147 then
                  (479860, -620490, 162)
                else
                  (479860, -273740, 162)
            else
              if i < 150 then
                if i < 149 then
                  (479860, 73020, 162)
                else
                  (479860, 419780, 162)
              else
                if i < 151 then
                  (479860, 766540, 162)
                else
                  (481720, 1114370, 167)
          else
            if i < 155 then
              if i < 153 then
                (548850, 1394360, 169)
              else
                if i < 154 then
                  (578270, -1166550, 170)
                else
                  (579960, -100360, 170)
            else
              if i < 157 then
                if i < 156 then
                  (579960, 246400, 170)
                else
                  (579960, 593160, 170)
              else
                if i < 158 then
                  (580060, -447170, 170)
                else
                  (580180, 940050, 173)
    else
      if i < 186 then
        if i < 172 then
          if i < 165 then
            if i < 162 then
              if i < 160 then
                (583900, -796210, 174)
              else
                if i < 161 then
                  (628340, -1360390, 176)
                else
                  (678370, -993170, 177)
            else
              if i < 163 then
                (680060, -620610, 178)
              else
                if i < 164 then
                  (680060, -273740, 178)
                else
                  (680060, 73020, 178)
          else
            if i < 168 then
              if i < 166 then
                (680060, 419780, 178)
              else
                if i < 167 then
                  (680060, 766540, 178)
                else
                  (681920, 1114370, 181)
            else
              if i < 170 then
                if i < 169 then
                  (729820, 1308760, 182)
                else
                  (771180, -1220120, 185)
              else
                if i < 171 then
                  (780160, -100360, 186)
                else
                  (780160, 246400, 186)
        else
          if i < 179 then
            if i < 175 then
              if i < 173 then
                (780160, 593160, 186)
              else
                if i < 174 then
                  (780380, 940050, 188)
                else
                  (786650, -790080, 188)
            else
              if i < 177 then
                if i < 176 then
                  (824970, -482480, 189)
                else
                  (877070, -968700, 190)
              else
                if i < 178 then
                  (879610, -289880, 190)
                else
                  (880260, 73020, 192)
          else
            if i < 182 then
              if i < 180 then
                (880260, 419780, 192)
              else
                if i < 181 then
                  (880260, 766540, 192)
                else
                  (897770, 1199790, 194)
            else
              if i < 184 then
                if i < 183 then
                  (931560, -651940, 195)
                else
                  (959170, -1151290, 197)
              else
                if i < 185 then
                  (967200, 1012010, 197)
                else
                  (980090, -110670, 197)
      else
        if i < 199 then
          if i < 192 then
            if i < 189 then
              if i < 187 then
                (980360, 246400, 198)
              else
                if i < 188 then
                  (980360, 593160, 198)
                else
                  (1021980, -830560, 200)
            else
              if i < 190 then
                (1031960, -478740, 202)
              else
                if i < 191 then
                  (1079730, -284320, 203)
                else
                  (1080200, 62710, 203)
          else
            if i < 195 then
              if i < 193 then
                (1080460, 419780, 205)
              else
                if i < 194 then
                  (1080460, 766540, 205)
                else
                  (1104080, -1013150, 206)
            else
              if i < 197 then
                if i < 196 then
                  (1147190, -674340, 207)
                else
                  (1157930, 951150, 207)
              else
                if i < 198 then
                  (1180300, 236090, 207)
                else
                  (1180560, 593160, 208)
        else
          if i < 206 then
            if i < 202 then
              if i < 200 then
                (1186920, -114910, 208)
              else
                if i < 201 then
                  (1229290, -856930, 209)
                else
                  (1231660, -492830, 209)
            else
              if i < 204 then
                if i < 203 then
                  (1279440, -298420, 212)
                else
                  (1280400, 62710, 212)
              else
                if i < 205 then
                  (1280400, 409470, 212)
                else
                  (1283940, 770800, 212)
          else
            if i < 209 then
              if i < 207 then
                (1346750, -657050, 213)
              else
                if i < 208 then
                  (1380500, 582840, 213)
                else
                  (1428060, -454010, 213)
            else
              if i < 211 then
                if i < 210 then
                  (1435880, -63420, 213)
                else
                  (1462530, 326340, 213)
              else
                if i < 212 then
                  (1475840, -259590, 213)
                else
                  (1492980, 128470, 213)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem pack16 : ∃ c : Fin 213 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ ≤ (16 : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let x (i : ℕ) : ℤ := (grid16 i).1
  let y (i : ℕ) : ℤ := (grid16 i).2.1
  let cut (i : ℕ) : ℕ := (grid16 i).2.2
  have sorted : Monotone (fun i : Fin 213 => x i.val) :=
    Fin.monotone_iff_le_succ.mpr (by decide +kernel)
  have cutoff : ∀ i : Fin 213, i.val < cut i.val ∧ cut i.val ≤ 213 := by decide +kernel
  have farCheck : ∀ i : Fin 213,
      (decide (213 ≤ cut i.val) || decide (2 * 100000 ≤ x (cut i.val) - x i.val)) = true := by
    decide +kernel
  have far : ∀ i : Fin 213, cut i.val < 213 → 2 * 100000 ≤ x (cut i.val) - x i.val := by
    intro i hi
    rcases Bool.or_eq_true_iff.mp (farCheck i) with beyond | clear
    · exact (not_le_of_gt hi (of_decide_eq_true beyond)).elim
    · exact of_decide_eq_true clear
  have nearCheck : ∀ i : Fin 213, ((List.range' (i.val + 1) (cut i.val - (i.val+1))).all fun j =>
      decide (4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2)) = true := by
    decide +kernel
  have near : ∀ i : Fin 213, ∀ j ∈ List.range' (i.val + 1) (cut i.val - (i.val + 1)),
      4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2 := by
    intro i j hj
    exact of_decide_eq_true (List.all_eq_true.mp (nearCheck i) j hj)
  exact packingOfFineGrid 16 213 (fun i => x i.val) (fun i => y i.val) (by decide)
    (by decide +kernel) (sepGrid 213 x y cut sorted cutoff far near)


private def grid17 (i : ℕ) : ℤ × ℤ × ℕ :=
  if i < 120 then
    if i < 60 then
      if i < 30 then
        if i < 15 then
          if i < 7 then
            if i < 3 then
              if i < 1 then
                (-1594870, -53150, 10)
              else
                if i < 2 then
                  (-1588940, 147300, 10)
                else
                  (-1575610, -252750, 10)
            else
              if i < 5 then
                if i < 4 then
                  (-1508350, 520880, 14)
                else
                  (-1505760, -528300, 15)
              else
                if i < 6 then
                  (-1489200, 321270, 16)
                else
                  (-1431110, 705940, 16)
          else
            if i < 11 then
              if i < 9 then
                if i < 8 then
                  (-1427610, -712980, 17)
                else
                  (-1403610, 7130, 20)
              else
                if i < 10 then
                  (-1403560, -355770, 20)
                else
                  (-1333420, 194980, 23)
            else
              if i < 13 then
                if i < 12 then
                  (-1331270, 879860, 23)
                else
                  (-1326920, -886400, 23)
              else
                if i < 14 then
                  (-1308660, -175940, 24)
                else
                  (-1307830, 518560, 24)
        else
          if i < 22 then
            if i < 18 then
              if i < 16 then
                (-1303290, -529440, 25)
              else
                if i < 17 then
                  (-1230590, 703620, 29)
                else
                  (-1224650, -713910, 29)
            else
              if i < 20 then
                if i < 19 then
                  (-1210410, 1039880, 30)
                else
                  (-1205270, -1045830, 33)
              else
                if i < 21 then
                  (-1203200, -347330, 33)
                else
                  (-1203200, 0, 33)
          else
            if i < 26 then
              if i < 24 then
                if i < 23 then
                  (-1203200, 347480, 33)
                else
                  (-1110150, 863960, 38)
              else
                if i < 25 then
                  (-1107360, 523630, 38)
                else
                  (-1103070, 173740, 38)
            else
              if i < 28 then
                if i < 27 then
                  (-1103000, -873330, 38)
                else
                  (-1102940, -521000, 38)
              else
                if i < 29 then
                  (-1102940, -173670, 38)
                else
                  (-1022820, -1129050, 46)
      else
        if i < 45 then
          if i < 37 then
            if i < 33 then
              if i < 31 then
                (-1009890, 1037630, 46)
              else
                if i < 32 then
                  (-1007160, -697180, 46)
                else
                  (-1006700, 1238140, 47)
            else
              if i < 35 then
                if i < 34 then
                  (-1002670, -347330, 47)
                else
                  (-1002670, 0, 47)
              else
                if i < 36 then
                  (-1002670, 347330, 47)
                else
                  (-1002670, 694670, 47)
          else
            if i < 41 then
              if i < 39 then
                if i < 38 then
                  (-922030, -1302410, 53)
                else
                  (-902530, -868260, 54)
              else
                if i < 40 then
                  (-902400, -521000, 54)
                else
                  (-902400, -173670, 54)
            else
              if i < 43 then
                if i < 42 then
                  (-902400, 173670, 54)
                else
                  (-902400, 521000, 54)
              else
                if i < 44 then
                  (-902400, 868340, 54)
                else
                  (-843460, 1354620, 62)
        else
          if i < 52 then
            if i < 48 then
              if i < 46 then
                (-835570, -1057280, 62)
              else
                if i < 47 then
                  (-806760, 1045400, 62)
                else
                  (-802130, -694670, 62)
            else
              if i < 50 then
                if i < 49 then
                  (-802130, -347330, 62)
                else
                  (-802130, 0, 62)
              else
                if i < 51 then
                  (-802130, 347330, 62)
                else
                  (-802130, 694670, 62)
          else
            if i < 56 then
              if i < 54 then
                if i < 53 then
                  (-751410, -1407770, 70)
                else
                  (-707980, -1211990, 70)
              else
                if i < 55 then
                  (-702000, -868410, 70)
                else
                  (-701870, -521000, 71)
            else
              if i < 58 then
                if i < 57 then
                  (-701870, -173670, 71)
                else
                  (-701870, 173670, 71)
              else
                if i < 59 then
                  (-701870, 521000, 71)
                else
                  (-701870, 868340, 71)
    else
      if i < 90 then
        if i < 75 then
          if i < 67 then
            if i < 63 then
              if i < 61 then
                (-695630, 1219130, 78)
              else
                if i < 62 then
                  (-666910, 1449710, 78)
                else
                  (-601600, -1042000, 79)
            else
              if i < 65 then
                if i < 64 then
                  (-601600, -694670, 79)
                else
                  (-601600, -347330, 79)
              else
                if i < 66 then
                  (-601600, 0, 79)
                else
                  (-601600, 347330, 79)
          else
            if i < 71 then
              if i < 69 then
                if i < 68 then
                  (-601600, 694670, 79)
                else
                  (-601600, 1042000, 79)
              else
                if i < 70 then
                  (-568910, -1490890, 87)
                else
                  (-501950, -1221360, 88)
            else
              if i < 73 then
                if i < 72 then
                  (-501330, -868340, 88)
                else
                  (-501330, -521000, 88)
              else
                if i < 74 then
                  (-501330, -173670, 88)
                else
                  (-501330, 173670, 88)
        else
          if i < 82 then
            if i < 78 then
              if i < 76 then
                (-501330, 521000, 88)
              else
                if i < 77 then
                  (-501330, 868340, 88)
                else
                  (-497850, 1252270, 96)
            else
              if i < 80 then
                if i < 79 then
                  (-466370, 1450310, 97)
                else
                  (-401070, -1042000, 98)
              else
                if i < 81 then
                  (-401070, -694670, 98)
                else
                  (-401070, -347330, 98)
          else
            if i < 86 then
              if i < 84 then
                if i < 83 then
                  (-401070, 0, 98)
                else
                  (-401070, 347330, 98)
              else
                if i < 85 then
                  (-401070, 694670, 98)
                else
                  (-401070, 1042150, 98)
            else
              if i < 88 then
                if i < 87 then
                  (-393670, -1393400, 105)
                else
                  (-303080, 1566710, 107)
              else
                if i < 89 then
                  (-300800, -1215670, 107)
                else
                  (-300800, -868340, 107)
      else
        if i < 105 then
          if i < 97 then
            if i < 93 then
              if i < 91 then
                (-300800, -521000, 107)
              else
                if i < 92 then
                  (-300800, -173670, 107)
                else
                  (-300800, 173670, 107)
            else
              if i < 95 then
                if i < 94 then
                  (-300800, 521000, 107)
                else
                  (-300800, 868340, 107)
              else
                if i < 96 then
                  (-300670, 1215750, 107)
                else
                  (-295360, -1568180, 116)
          else
            if i < 101 then
              if i < 99 then
                if i < 98 then
                  (-204830, 1391890, 117)
                else
                  (-200530, -1042000, 117)
              else
                if i < 100 then
                  (-200530, -694670, 117)
                else
                  (-200530, -347330, 117)
            else
              if i < 103 then
                if i < 102 then
                  (-200530, 0, 117)
                else
                  (-200530, 347330, 117)
              else
                if i < 104 then
                  (-200530, 694670, 117)
                else
                  (-200530, 1042000, 117)
        else
          if i < 112 then
            if i < 108 then
              if i < 106 then
                (-193140, -1393400, 125)
              else
                if i < 107 then
                  (-104190, 1592350, 125)
                else
                  (-100270, -1215670, 126)
            else
              if i < 110 then
                if i < 109 then
                  (-100270, -868340, 126)
                else
                  (-100270, -521000, 126)
              else
                if i < 111 then
                  (-100270, -173670, 126)
                else
                  (-100270, 173670, 126)
          else
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  (-100270, 521000, 126)
                else
                  (-100270, 868340, 126)
              else
                if i < 115 then
                  (-100200, 1220810, 126)
                else
                  (-96350, -1592840, 134)
            else
              if i < 118 then
                if i < 117 then
                  (-5940, 1417530, 136)
                else
                  (0, -1042000, 136)
              else
                if i < 119 then
                  (0, -694670, 136)
                else
                  (0, -347330, 136)
  else
    if i < 180 then
      if i < 150 then
        if i < 135 then
          if i < 127 then
            if i < 123 then
              if i < 121 then
                (0, 0, 136)
              else
                if i < 122 then
                  (0, 347330, 136)
                else
                  (0, 694670, 136)
            else
              if i < 125 then
                if i < 124 then
                  (0, 1042000, 136)
                else
                  (5940, -1417530, 144)
              else
                if i < 126 then
                  (96350, 1592840, 145)
                else
                  (100200, -1220810, 145)
          else
            if i < 131 then
              if i < 129 then
                if i < 128 then
                  (100270, -868340, 145)
                else
                  (100270, -521000, 145)
              else
                if i < 130 then
                  (100270, -173670, 145)
                else
                  (100270, 173670, 145)
            else
              if i < 133 then
                if i < 132 then
                  (100270, 521000, 145)
                else
                  (100270, 868340, 145)
              else
                if i < 134 then
                  (100270, 1215670, 145)
                else
                  (104190, -1592350, 154)
        else
          if i < 142 then
            if i < 138 then
              if i < 136 then
                (193140, 1393400, 154)
              else
                if i < 137 then
                  (200530, -1042000, 155)
                else
                  (200530, -694670, 155)
            else
              if i < 140 then
                if i < 139 then
                  (200530, -347330, 155)
                else
                  (200530, 0, 155)
              else
                if i < 141 then
                  (200530, 347330, 155)
                else
                  (200530, 694670, 155)
          else
            if i < 146 then
              if i < 144 then
                if i < 143 then
                  (200530, 1042000, 155)
                else
                  (204830, -1391890, 162)
              else
                if i < 145 then
                  (295360, 1568180, 163)
                else
                  (300670, -1215750, 164)
            else
              if i < 148 then
                if i < 147 then
                  (300800, -868340, 164)
                else
                  (300800, -521000, 164)
              else
                if i < 149 then
                  (300800, -173670, 164)
                else
                  (300800, 173670, 164)
      else
        if i < 165 then
          if i < 157 then
            if i < 153 then
              if i < 151 then
                (300800, 521000, 164)
              else
                if i < 152 then
                  (300800, 868340, 164)
                else
                  (300800, 1215670, 164)
            else
              if i < 155 then
                if i < 154 then
                  (303080, -1566710, 171)
                else
                  (393670, 1393400, 172)
              else
                if i < 156 then
                  (401070, -1042150, 172)
                else
                  (401070, -694670, 172)
          else
            if i < 161 then
              if i < 159 then
                if i < 158 then
                  (401070, -347330, 172)
                else
                  (401070, 0, 172)
              else
                if i < 160 then
                  (401070, 347330, 172)
                else
                  (401070, 694670, 172)
            else
              if i < 163 then
                if i < 162 then
                  (401070, 1042000, 172)
                else
                  (466370, -1450310, 179)
              else
                if i < 164 then
                  (497850, -1252270, 181)
                else
                  (501330, -868340, 181)
        else
          if i < 172 then
            if i < 168 then
              if i < 166 then
                (501330, -521000, 181)
              else
                if i < 167 then
                  (501330, -173670, 181)
                else
                  (501330, 173670, 181)
            else
              if i < 170 then
                if i < 169 then
                  (501330, 521000, 181)
                else
                  (501330, 868340, 181)
              else
                if i < 171 then
                  (501950, 1221300, 186)
                else
                  (568910, 1490890, 189)
          else
            if i < 176 then
              if i < 174 then
                if i < 173 then
                  (601600, -1042000, 189)
                else
                  (601600, -694670, 189)
              else
                if i < 175 then
                  (601600, -347330, 189)
                else
                  (601600, 0, 189)
            else
              if i < 178 then
                if i < 177 then
                  (601600, 347330, 189)
                else
                  (601600, 694670, 189)
              else
                if i < 179 then
                  (601600, 1042000, 189)
                else
                  (666910, -1449710, 197)
    else
      if i < 210 then
        if i < 195 then
          if i < 187 then
            if i < 183 then
              if i < 181 then
                (695630, -1219130, 197)
              else
                if i < 182 then
                  (701870, -868340, 197)
                else
                  (701870, -521000, 197)
            else
              if i < 185 then
                if i < 184 then
                  (701870, -173670, 197)
                else
                  (701870, 173670, 197)
              else
                if i < 186 then
                  (701870, 521000, 197)
                else
                  (702000, 868410, 197)
          else
            if i < 191 then
              if i < 189 then
                if i < 188 then
                  (707980, 1211990, 203)
                else
                  (751410, 1407770, 204)
              else
                if i < 190 then
                  (802130, -694670, 204)
                else
                  (802130, -347330, 204)
            else
              if i < 193 then
                if i < 192 then
                  (802130, 0, 204)
                else
                  (802130, 347330, 204)
              else
                if i < 194 then
                  (802130, 694670, 204)
                else
                  (806740, -1045380, 209)
        else
          if i < 202 then
            if i < 198 then
              if i < 196 then
                (835570, 1057280, 212)
              else
                if i < 197 then
                  (843460, -1354620, 212)
                else
                  (902400, -868340, 212)
            else
              if i < 200 then
                if i < 199 then
                  (902400, -521000, 212)
                else
                  (902400, -173670, 212)
              else
                if i < 201 then
                  (902400, 173670, 212)
                else
                  (902400, 521000, 212)
          else
            if i < 206 then
              if i < 204 then
                if i < 203 then
                  (902530, 868260, 212)
                else
                  (922030, 1302410, 218)
              else
                if i < 205 then
                  (1002670, -694670, 218)
                else
                  (1002670, -347330, 218)
            else
              if i < 208 then
                if i < 207 then
                  (1002670, 0, 218)
                else
                  (1002670, 347330, 218)
              else
                if i < 209 then
                  (1006700, -1238140, 222)
                else
                  (1007160, 697180, 222)
      else
        if i < 225 then
          if i < 217 then
            if i < 213 then
              if i < 211 then
                (1009890, -1037630, 222)
              else
                if i < 212 then
                  (1022820, 1129050, 223)
                else
                  (1102940, 173670, 225)
            else
              if i < 215 then
                if i < 214 then
                  (1102940, 521000, 225)
                else
                  (1103000, 873330, 225)
              else
                if i < 216 then
                  (1103070, -173740, 225)
                else
                  (1107360, -523630, 226)
          else
            if i < 221 then
              if i < 219 then
                if i < 218 then
                  (1110150, -863960, 228)
                else
                  (1203200, -347480, 231)
              else
                if i < 220 then
                  (1203200, 0, 231)
                else
                  (1203200, 347330, 231)
            else
              if i < 223 then
                if i < 222 then
                  (1205270, 1045830, 233)
                else
                  (1210410, -1039880, 233)
              else
                if i < 224 then
                  (1224650, 713910, 233)
                else
                  (1230590, -703620, 234)
        else
          if i < 233 then
            if i < 229 then
              if i < 227 then
                if i < 226 then
                  (1303290, 529440, 236)
                else
                  (1307830, -518560, 237)
              else
                if i < 228 then
                  (1308690, 175970, 238)
                else
                  (1326920, 886400, 238)
            else
              if i < 231 then
                if i < 230 then
                  (1331270, -879860, 238)
                else
                  (1333420, -194980, 238)
              else
                if i < 232 then
                  (1403560, 355770, 241)
                else
                  (1403610, -7130, 241)
          else
            if i < 237 then
              if i < 235 then
                if i < 234 then
                  (1427610, 712980, 241)
                else
                  (1431110, -705940, 241)
              else
                if i < 236 then
                  (1489200, -321270, 241)
                else
                  (1505760, 528300, 241)
            else
              if i < 239 then
                if i < 238 then
                  (1508350, -520880, 241)
                else
                  (1575610, 252750, 241)
              else
                if i < 240 then
                  (1588940, -147300, 241)
                else
                  (1594870, 53150, 241)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem pack17 : ∃ c : Fin 241 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ ≤ (17 : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let x (i : ℕ) : ℤ := (grid17 i).1
  let y (i : ℕ) : ℤ := (grid17 i).2.1
  let cut (i : ℕ) : ℕ := (grid17 i).2.2
  have sorted : Monotone (fun i : Fin 241 => x i.val) :=
    Fin.monotone_iff_le_succ.mpr (by decide +kernel)
  have cutoff : ∀ i : Fin 241, i.val < cut i.val ∧ cut i.val ≤ 241 := by decide +kernel
  have farCheck : ∀ i : Fin 241,
      (decide (241 ≤ cut i.val) || decide (2 * 100000 ≤ x (cut i.val) - x i.val)) = true := by
    decide +kernel
  have far : ∀ i : Fin 241, cut i.val < 241 → 2 * 100000 ≤ x (cut i.val) - x i.val := by
    intro i hi
    rcases Bool.or_eq_true_iff.mp (farCheck i) with beyond | clear
    · exact (not_le_of_gt hi (of_decide_eq_true beyond)).elim
    · exact of_decide_eq_true clear
  have nearCheck : ∀ i : Fin 241, ((List.range' (i.val + 1) (cut i.val - (i.val+1))).all fun j =>
      decide (4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2)) = true := by
    decide +kernel
  have near : ∀ i : Fin 241, ∀ j ∈ List.range' (i.val + 1) (cut i.val - (i.val + 1)),
      4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2 := by
    intro i j hj
    exact of_decide_eq_true (List.all_eq_true.mp (nearCheck i) j hj)
  exact packingOfFineGrid 17 241 (fun i => x i.val) (fun i => y i.val) (by decide)
    (by decide +kernel) (sepGrid 241 x y cut sorted cutoff far near)


private def grid18 (i : ℕ) : ℤ × ℤ × ℕ :=
  if i < 136 then
    if i < 68 then
      if i < 34 then
        if i < 17 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  (-1693180, -127330, 8)
                else
                  (-1677700, 261490, 12)
              else
                if i < 3 then
                  (-1666410, -325780, 12)
                else
                  (-1638140, 65190, 12)
            else
              if i < 6 then
                if i < 5 then
                  (-1634690, 459100, 12)
                else
                  (-1591460, -589620, 15)
              else
                if i < 7 then
                  (-1568850, 649440, 17)
                else
                  (-1511550, -773240, 18)
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  (-1487120, -66300, 20)
                else
                  (-1487110, -414930, 20)
              else
                if i < 11 then
                  (-1484370, 313620, 24)
                else
                  (-1481490, 829610, 25)
            else
              if i < 14 then
                if i < 13 then
                  (-1429050, 506070, 25)
                else
                  (-1412690, 120780, 26)
              else
                if i < 15 then
                  (-1409730, -946440, 26)
                else
                  if i < 16 then
                    (-1388570, -240610, 27)
                  else
                    (-1386990, -588340, 28)
        else
          if i < 25 then
            if i < 21 then
              if i < 19 then
                if i < 18 then
                  (-1344920, 1036460, 31)
                else
                  (-1309600, -773020, 32)
              else
                if i < 20 then
                  (-1288500, -1105810, 32)
                else
                  (-1286880, -413110, 33)
            else
              if i < 23 then
                if i < 22 then
                  (-1286880, -66280, 33)
                else
                  (-1286880, 280550, 33)
              else
                if i < 24 then
                  (-1286000, 646180, 38)
                else
                  (-1281950, 846380, 39)
          else
            if i < 29 then
              if i < 27 then
                if i < 26 then
                  (-1213550, 1187590, 41)
                else
                  (-1199010, 461540, 41)
              else
                if i < 28 then
                  (-1188380, -932400, 41)
                else
                  (-1186760, -586520, 41)
            else
              if i < 31 then
                if i < 30 then
                  (-1186760, -239690, 41)
                else
                  (-1186760, 107130, 41)
              else
                if i < 32 then
                  (-1113910, 955280, 48)
                else
                  if i < 33 then
                    (-1088260, -1105810, 48)
                  else
                    (-1086640, -759930, 49)
      else
        if i < 51 then
          if i < 42 then
            if i < 38 then
              if i < 36 then
                if i < 35 then
                  (-1086640, -413110, 49)
                else
                  (-1086640, -66280, 49)
              else
                if i < 37 then
                  (-1086640, 280550, 49)
                else
                  (-1086640, 627370, 49)
            else
              if i < 40 then
                if i < 39 then
                  (-1085060, -1306030, 55)
                else
                  (-1065300, 1322190, 56)
              else
                if i < 41 then
                  (-1013790, 1128690, 56)
                else
                  (-986520, -933350, 57)
          else
            if i < 46 then
              if i < 44 then
                if i < 43 then
                  (-986520, -586520, 57)
                else
                  (-986520, -239690, 57)
              else
                if i < 45 then
                  (-986520, 107130, 57)
                else
                  (-986520, 453960, 57)
            else
              if i < 48 then
                if i < 47 then
                  (-986520, 800790, 57)
                else
                  (-923760, -1424690, 66)
              else
                if i < 49 then
                  (-886680, -1107720, 66)
                else
                  if i < 50 then
                    (-886400, -759930, 66)
                  else
                    (-886400, -413110, 66)
        else
          if i < 59 then
            if i < 55 then
              if i < 53 then
                if i < 52 then
                  (-886400, -66280, 66)
                else
                  (-886400, 280550, 66)
              else
                if i < 54 then
                  (-886400, 627370, 66)
                else
                  (-886400, 974200, 66)
            else
              if i < 57 then
                if i < 56 then
                  (-875530, 1386080, 74)
                else
                  (-791390, 1150600, 74)
              else
                if i < 58 then
                  (-786280, -933350, 74)
                else
                  (-786280, -586520, 74)
          else
            if i < 63 then
              if i < 61 then
                if i < 60 then
                  (-786280, -239690, 74)
                else
                  (-786280, 107130, 74)
              else
                if i < 62 then
                  (-786280, 453960, 74)
                else
                  (-786280, 800790, 74)
            else
              if i < 65 then
                if i < 64 then
                  (-783560, -1281710, 81)
                else
                  (-749620, -1523530, 84)
              else
                if i < 66 then
                  (-736310, 1530000, 84)
                else
                  if i < 67 then
                    (-686160, -1106760, 84)
                  else
                    (-686160, -759930, 84)
    else
      if i < 102 then
        if i < 85 then
          if i < 76 then
            if i < 72 then
              if i < 70 then
                if i < 69 then
                  (-686160, -413110, 84)
                else
                  (-686160, -66280, 84)
              else
                if i < 71 then
                  (-686160, 280550, 84)
                else
                  (-686160, 627370, 84)
            else
              if i < 74 then
                if i < 73 then
                  (-686160, 974200, 84)
                else
                  (-686140, 1321040, 84)
              else
                if i < 75 then
                  (-586040, -933350, 93)
                else
                  (-586040, -586520, 93)
          else
            if i < 80 then
              if i < 78 then
                if i < 77 then
                  (-586040, -239690, 93)
                else
                  (-586040, 107130, 93)
              else
                if i < 79 then
                  (-586040, 453960, 93)
                else
                  (-586040, 800790, 93)
            else
              if i < 82 then
                if i < 81 then
                  (-586040, 1147610, 93)
                else
                  (-583320, -1281710, 101)
              else
                if i < 83 then
                  (-554200, -1479830, 102)
                else
                  if i < 84 then
                    (-551070, 1606050, 102)
                  else
                    (-485920, -1106760, 104)
        else
          if i < 93 then
            if i < 89 then
              if i < 87 then
                if i < 86 then
                  (-485920, -759930, 104)
                else
                  (-485920, -413110, 104)
              else
                if i < 88 then
                  (-485920, -66280, 104)
                else
                  (-485920, 280550, 104)
            else
              if i < 91 then
                if i < 90 then
                  (-485920, 627370, 104)
                else
                  (-485920, 974200, 104)
              else
                if i < 92 then
                  (-485910, 1322850, 104)
                else
                  (-435570, -1641140, 112)
          else
            if i < 97 then
              if i < 95 then
                if i < 94 then
                  (-385800, -933350, 113)
                else
                  (-385800, -586520, 113)
              else
                if i < 96 then
                  (-385800, -239690, 113)
                else
                  (-385800, 107130, 113)
            else
              if i < 99 then
                if i < 98 then
                  (-385800, 453960, 113)
                else
                  (-385800, 800790, 113)
              else
                if i < 100 then
                  (-385800, 1147610, 113)
                else
                  if i < 101 then
                    (-384210, 1495350, 120)
                  else
                    (-383080, -1281710, 121)
      else
        if i < 119 then
          if i < 110 then
            if i < 106 then
              if i < 104 then
                if i < 103 then
                  (-325890, -1473610, 122)
                else
                  (-286180, 1672030, 124)
              else
                if i < 105 then
                  (-285680, -1106760, 124)
                else
                  (-285680, -759930, 124)
            else
              if i < 108 then
                if i < 107 then
                  (-285680, -413110, 124)
                else
                  (-285680, -66280, 124)
              else
                if i < 109 then
                  (-285680, 280550, 124)
                else
                  (-285680, 627370, 124)
          else
            if i < 114 then
              if i < 112 then
                if i < 111 then
                  (-285680, 974200, 124)
                else
                  (-285680, 1321030, 124)
              else
                if i < 113 then
                  (-228570, -1676490, 133)
                else
                  (-185560, -933350, 133)
            else
              if i < 116 then
                if i < 115 then
                  (-185560, -586520, 133)
                else
                  (-185560, -239690, 133)
              else
                if i < 117 then
                  (-185560, 107130, 133)
                else
                  if i < 118 then
                    (-185560, 453960, 133)
                  else
                    (-185560, 800790, 133)
        else
          if i < 127 then
            if i < 123 then
              if i < 121 then
                if i < 120 then
                  (-185560, 1147610, 133)
                else
                  (-183970, 1495350, 141)
              else
                if i < 122 then
                  (-182840, -1281710, 142)
                else
                  (-125650, -1473610, 143)
            else
              if i < 125 then
                if i < 124 then
                  (-87110, 1695580, 143)
                else
                  (-85440, -1106760, 143)
              else
                if i < 126 then
                  (-85440, -759930, 143)
                else
                  (-85440, -413110, 143)
          else
            if i < 131 then
              if i < 129 then
                if i < 128 then
                  (-85440, -66280, 143)
                else
                  (-85440, 280550, 143)
              else
                if i < 130 then
                  (-85440, 627370, 143)
                else
                  (-85440, 974200, 143)
            else
              if i < 133 then
                if i < 132 then
                  (-85440, 1321030, 143)
                else
                  (-28970, -1697030, 152)
              else
                if i < 134 then
                  (14660, 1520660, 154)
                else
                  if i < 135 then
                    (14680, -933350, 154)
                  else
                    (14680, -586520, 154)
  else
    if i < 204 then
      if i < 170 then
        if i < 153 then
          if i < 144 then
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  (14680, -239690, 154)
                else
                  (14680, 107130, 154)
              else
                if i < 139 then
                  (14680, 453960, 154)
                else
                  (14680, 800790, 154)
            else
              if i < 142 then
                if i < 141 then
                  (14680, 1147610, 154)
                else
                  (16130, -1322070, 162)
              else
                if i < 143 then
                  (68660, -1522020, 163)
                else
                  (114780, 1694080, 164)
          else
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  (114800, -1106760, 164)
                else
                  (114800, -759930, 164)
              else
                if i < 147 then
                  (114800, -413110, 164)
                else
                  (114800, -66280, 164)
            else
              if i < 150 then
                if i < 149 then
                  (114800, 280550, 164)
                else
                  (114800, 627370, 164)
              else
                if i < 151 then
                  (114800, 974200, 164)
                else
                  if i < 152 then
                    (114800, 1321030, 164)
                  else
                    (180100, -1688380, 173)
        else
          if i < 161 then
            if i < 157 then
              if i < 155 then
                if i < 154 then
                  (213300, 1495370, 173)
                else
                  (214920, -1280170, 174)
              else
                if i < 156 then
                  (214920, -933350, 174)
                else
                  (214920, -586520, 174)
            else
              if i < 159 then
                if i < 158 then
                  (214920, -239690, 174)
                else
                  (214920, 107130, 174)
              else
                if i < 160 then
                  (214920, 453960, 174)
                else
                  (214920, 800790, 174)
          else
            if i < 165 then
              if i < 163 then
                if i < 162 then
                  (214920, 1147610, 174)
                else
                  (263180, -1474510, 182)
              else
                if i < 164 then
                  (313420, 1668780, 183)
                else
                  (315040, -1106760, 183)
            else
              if i < 167 then
                if i < 166 then
                  (315040, -759930, 183)
                else
                  (315040, -413110, 183)
              else
                if i < 168 then
                  (315040, -66280, 183)
                else
                  if i < 169 then
                    (315040, 280550, 183)
                  else
                    (315040, 627370, 183)
      else
        if i < 187 then
          if i < 178 then
            if i < 174 then
              if i < 172 then
                if i < 171 then
                  (315040, 974200, 183)
                else
                  (315040, 1321030, 183)
              else
                if i < 173 then
                  (377610, -1655440, 191)
                else
                  (413540, 1495370, 193)
            else
              if i < 176 then
                if i < 175 then
                  (415160, -1280170, 193)
                else
                  (415160, -933350, 193)
              else
                if i < 177 then
                  (415160, -586520, 193)
                else
                  (415160, -239690, 193)
          else
            if i < 182 then
              if i < 180 then
                if i < 179 then
                  (415160, 107130, 193)
                else
                  (415160, 453960, 193)
              else
                if i < 181 then
                  (415160, 800790, 193)
                else
                  (415160, 1147610, 193)
            else
              if i < 184 then
                if i < 183 then
                  (463420, -1474510, 201)
                else
                  (515280, -1106760, 201)
              else
                if i < 185 then
                  (515280, -759930, 201)
                else
                  if i < 186 then
                    (515280, -413110, 201)
                  else
                    (515280, -66280, 201)
        else
          if i < 195 then
            if i < 191 then
              if i < 189 then
                if i < 188 then
                  (515280, 280550, 201)
                else
                  (515280, 627370, 201)
              else
                if i < 190 then
                  (515280, 974200, 201)
                else
                  (515560, 1321270, 208)
            else
              if i < 193 then
                if i < 192 then
                  (588530, 1592700, 210)
                else
                  (609870, -1328360, 210)
              else
                if i < 194 then
                  (615410, -933350, 211)
                else
                  (615410, -586520, 211)
          else
            if i < 199 then
              if i < 197 then
                if i < 196 then
                  (615410, -239690, 211)
                else
                  (615410, 107130, 211)
              else
                if i < 198 then
                  (615410, 453960, 211)
                else
                  (615410, 800790, 211)
            else
              if i < 201 then
                if i < 200 then
                  (615410, 1147610, 211)
                else
                  (637300, -1573820, 219)
              else
                if i < 202 then
                  (715470, -1111510, 219)
                else
                  if i < 203 then
                    (715530, -759930, 219)
                  else
                    (715530, -413110, 219)
    else
      if i < 238 then
        if i < 221 then
          if i < 212 then
            if i < 208 then
              if i < 206 then
                if i < 205 then
                  (715530, -66280, 219)
                else
                  (715530, 280550, 219)
              else
                if i < 207 then
                  (715530, 627370, 219)
                else
                  (715530, 974200, 219)
            else
              if i < 210 then
                if i < 209 then
                  (718230, 1319440, 225)
                else
                  (771940, 1512340, 227)
              else
                if i < 211 then
                  (810510, -1287760, 229)
                else
                  (815650, -933350, 229)
          else
            if i < 216 then
              if i < 214 then
                if i < 213 then
                  (815650, -586520, 229)
                else
                  (815650, -239690, 229)
              else
                if i < 215 then
                  (815650, 107130, 229)
                else
                  (815650, 453960, 229)
            else
              if i < 218 then
                if i < 217 then
                  (815650, 800790, 229)
                else
                  (818150, -1487850, 234)
              else
                if i < 219 then
                  (818350, 1146020, 234)
                else
                  if i < 220 then
                    (915660, -1106830, 237)
                  else
                    (915770, -759930, 237)
        else
          if i < 229 then
            if i < 225 then
              if i < 223 then
                if i < 222 then
                  (915770, -413110, 237)
                else
                  (915770, -66280, 237)
              else
                if i < 224 then
                  (915770, 280550, 237)
                else
                  (915770, 627370, 237)
            else
              if i < 227 then
                if i < 226 then
                  (918470, 972610, 241)
                else
                  (944610, 1410950, 242)
              else
                if i < 228 then
                  (987620, -1381190, 242)
                else
                  (1004480, 1219860, 243)
          else
            if i < 233 then
              if i < 231 then
                if i < 230 then
                  (1015890, -933480, 244)
                else
                  (1015890, -586520, 244)
              else
                if i < 232 then
                  (1015890, -239690, 244)
                else
                  (1015890, 107130, 244)
            else
              if i < 235 then
                if i < 234 then
                  (1015890, 453960, 244)
                else
                  (1018590, 799200, 249)
              else
                if i < 236 then
                  (1088370, -1208140, 250)
                else
                  if i < 237 then
                    (1113260, 1019020, 250)
                  else
                    (1116010, -759930, 250)
      else
        if i < 255 then
          if i < 246 then
            if i < 242 then
              if i < 240 then
                if i < 239 then
                  (1116010, -413110, 250)
                else
                  (1116010, -66280, 250)
              else
                if i < 241 then
                  (1116010, 280550, 250)
                else
                  (1140790, 640050, 255)
            else
              if i < 244 then
                if i < 243 then
                  (1203500, 1197770, 256)
                else
                  (1213380, 845610, 257)
              else
                if i < 245 then
                  (1216130, -933350, 257)
                else
                  (1216130, -586520, 257)
          else
            if i < 250 then
              if i < 248 then
                if i < 247 then
                  (1216130, -239690, 257)
                else
                  (1216130, 107130, 257)
              else
                if i < 249 then
                  (1216130, 453960, 257)
                else
                  (1270960, -1125940, 262)
            else
              if i < 252 then
                if i < 251 then
                  (1316250, 280550, 263)
                else
                  (1316300, -413110, 263)
              else
                if i < 253 then
                  (1318950, -761520, 263)
                else
                  if i < 254 then
                    (1320330, -63860, 264)
                  else
                    (1325910, 1039260, 265)
        else
          if i < 263 then
            if i < 259 then
              if i < 257 then
                if i < 256 then
                  (1352440, 701530, 266)
                else
                  (1408560, 509320, 267)
              else
                if i < 258 then
                  (1416360, -936480, 268)
                else
                  (1416370, -586580, 268)
            else
              if i < 261 then
                if i < 260 then
                  (1416370, -239570, 268)
                else
                  (1449860, 881830, 269)
              else
                if i < 262 then
                  (1464610, 138560, 269)
                else
                  (1508680, 335900, 272)
          else
            if i < 267 then
              if i < 265 then
                if i < 264 then
                  (1519170, -758420, 272)
                else
                  (1520480, -58070, 272)
              else
                if i < 266 then
                  (1552240, 688200, 272)
                else
                  (1590460, -338510, 272)
            else
              if i < 269 then
                if i < 268 then
                  (1610560, -537740, 272)
                else
                  (1622460, 500680, 272)
              else
                if i < 270 then
                  (1681620, 234960, 272)
                else
                  if i < 271 then
                    (1689950, -164730, 272)
                  else
                    (1697590, 35360, 272)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem pack18 : ∃ c : Fin 272 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ ≤ (18 : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let x (i : ℕ) : ℤ := (grid18 i).1
  let y (i : ℕ) : ℤ := (grid18 i).2.1
  let cut (i : ℕ) : ℕ := (grid18 i).2.2
  have sorted : Monotone (fun i : Fin 272 => x i.val) :=
    Fin.monotone_iff_le_succ.mpr (by decide +kernel)
  have cutoff : ∀ i : Fin 272, i.val < cut i.val ∧ cut i.val ≤ 272 := by decide +kernel
  have farCheck : ∀ i : Fin 272,
      (decide (272 ≤ cut i.val) || decide (2 * 100000 ≤ x (cut i.val) - x i.val)) = true := by
    decide +kernel
  have far : ∀ i : Fin 272, cut i.val < 272 → 2 * 100000 ≤ x (cut i.val) - x i.val := by
    intro i hi
    rcases Bool.or_eq_true_iff.mp (farCheck i) with beyond | clear
    · exact (not_le_of_gt hi (of_decide_eq_true beyond)).elim
    · exact of_decide_eq_true clear
  have nearCheck : ∀ i : Fin 272, ((List.range' (i.val + 1) (cut i.val - (i.val+1))).all fun j =>
      decide (4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2)) = true := by
    decide +kernel
  have near : ∀ i : Fin 272, ∀ j ∈ List.range' (i.val + 1) (cut i.val - (i.val + 1)),
      4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2 := by
    intro i j hj
    exact of_decide_eq_true (List.all_eq_true.mp (nearCheck i) j hj)
  exact packingOfFineGrid 18 272 (fun i => x i.val) (fun i => y i.val) (by decide)
    (by decide +kernel) (sepGrid 272 x y cut sorted cutoff far near)


private def grid19 (i : ℕ) : ℤ × ℤ × ℕ :=
  if i < 152 then
    if i < 76 then
      if i < 38 then
        if i < 19 then
          if i < 9 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  (-1798070, -14970, 9)
                else
                  (-1764840, -344450, 12)
              else
                if i < 3 then
                  (-1764270, 347320, 12)
                else
                  (-1715610, -538510, 16)
            else
              if i < 6 then
                if i < 5 then
                  (-1714730, 541300, 16)
                else
                  (-1697970, 158410, 16)
              else
                if i < 7 then
                  (-1669470, -168410, 17)
                else
                  if i < 8 then
                    (-1645110, -725890, 18)
                  else
                    (-1643920, 728570, 18)
          else
            if i < 14 then
              if i < 11 then
                if i < 10 then
                  (-1569370, 4970, 20)
                else
                  (-1567240, -376640, 25)
              else
                if i < 12 then
                  (-1566680, 379570, 25)
                else
                  if i < 13 then
                    (-1554210, -904280, 25)
                  else
                    (-1552740, 906810, 26)
            else
              if i < 16 then
                if i < 15 then
                  (-1518000, -570700, 27)
                else
                  (-1517130, 573550, 27)
              else
                if i < 17 then
                  (-1496180, 191320, 27)
                else
                  if i < 18 then
                    (-1469330, -173670, 31)
                  else
                    (-1422570, -1099160, 33)
        else
          if i < 28 then
            if i < 23 then
              if i < 21 then
                if i < 20 then
                  (-1416140, 1107660, 33)
                else
                  (-1369230, -347050, 35)
              else
                if i < 22 then
                  (-1369230, -280, 35)
                else
                  (-1369230, 346490, 35)
            else
              if i < 25 then
                if i < 24 then
                  (-1368950, -704360, 40)
                else
                  (-1368690, 707890, 40)
              else
                if i < 26 then
                  (-1354010, -904010, 40)
                else
                  if i < 27 then
                    (-1352530, 907450, 40)
                  else
                    (-1288940, -1250950, 44)
          else
            if i < 33 then
              if i < 30 then
                if i < 29 then
                  (-1284300, 1258370, 44)
                else
                  (-1280450, 526790, 44)
              else
                if i < 31 then
                  (-1278690, -525660, 44)
                else
                  if i < 32 then
                    (-1269120, -173670, 44)
                  else
                    (-1269120, 173100, 44)
            else
              if i < 35 then
                if i < 34 then
                  (-1193620, -1023840, 50)
                else
                  (-1190810, 1025460, 50)
              else
                if i < 36 then
                  (-1169020, -693820, 50)
                else
                  if i < 37 then
                    (-1169020, -347050, 50)
                  else
                    (-1169020, -280, 50)
      else
        if i < 57 then
          if i < 47 then
            if i < 42 then
              if i < 40 then
                if i < 39 then
                  (-1169020, 346490, 50)
                else
                  (-1169020, 693250, 50)
              else
                if i < 41 then
                  (-1137640, -1392510, 59)
                else
                  (-1136010, 1393830, 59)
            else
              if i < 44 then
                if i < 43 then
                  (-1093510, -1197220, 59)
                else
                  (-1090670, 1198830, 60)
              else
                if i < 45 then
                  (-1068920, -867210, 61)
                else
                  if i < 46 then
                    (-1068920, -520440, 61)
                  else
                    (-1068920, -173670, 61)
          else
            if i < 52 then
              if i < 49 then
                if i < 48 then
                  (-1068920, 173100, 61)
                else
                  (-1068920, 519870, 61)
              else
                if i < 50 then
                  (-1068920, 866640, 61)
                else
                  if i < 51 then
                    (-968810, -1040590, 69)
                  else
                    (-968810, -693820, 69)
            else
              if i < 54 then
                if i < 53 then
                  (-968810, -347050, 69)
                else
                  (-968810, -280, 69)
              else
                if i < 55 then
                  (-968810, 346490, 69)
                else
                  if i < 56 then
                    (-968810, 693250, 69)
                  else
                    (-968570, 1040170, 76)
        else
          if i < 66 then
            if i < 61 then
              if i < 59 then
                if i < 58 then
                  (-952040, -1467580, 78)
                else
                  (-950220, 1468440, 78)
              else
                if i < 60 then
                  (-891810, -1228970, 78)
                else
                  (-873440, 1217170, 78)
            else
              if i < 63 then
                if i < 62 then
                  (-868710, -867210, 78)
                else
                  (-868710, -520440, 78)
              else
                if i < 64 then
                  (-868710, -173670, 78)
                else
                  if i < 65 then
                    (-868710, 173100, 78)
                  else
                    (-868710, 519870, 78)
          else
            if i < 71 then
              if i < 68 then
                if i < 67 then
                  (-868710, 866640, 78)
                else
                  (-807830, -1606460, 88)
              else
                if i < 69 then
                  (-806050, 1607350, 88)
                else
                  if i < 70 then
                    (-768600, -1387360, 88)
                  else
                    (-768600, -1040590, 88)
            else
              if i < 73 then
                if i < 72 then
                  (-768600, -693820, 88)
                else
                  (-768600, -347050, 88)
              else
                if i < 74 then
                  (-768600, -280, 88)
                else
                  if i < 75 then
                    (-768600, 346490, 88)
                  else
                    (-768600, 693250, 88)
    else
      if i < 114 then
        if i < 95 then
          if i < 85 then
            if i < 80 then
              if i < 78 then
                if i < 77 then
                  (-768360, 1040170, 95)
                else
                  (-767020, 1387700, 96)
              else
                if i < 79 then
                  (-668500, -1213980, 97)
                else
                  (-668500, -867210, 97)
            else
              if i < 82 then
                if i < 81 then
                  (-668500, -520440, 97)
                else
                  (-668500, -173670, 97)
              else
                if i < 83 then
                  (-668500, 173100, 97)
                else
                  if i < 84 then
                    (-668500, 519870, 97)
                  else
                    (-668500, 866640, 97)
          else
            if i < 90 then
              if i < 87 then
                if i < 86 then
                  (-668260, 1213550, 105)
                else
                  (-624240, -1686310, 107)
              else
                if i < 88 then
                  (-622370, 1687000, 107)
                else
                  if i < 89 then
                    (-568400, -1387360, 109)
                  else
                    (-568400, -1040590, 109)
            else
              if i < 92 then
                if i < 91 then
                  (-568400, -693820, 109)
                else
                  (-568400, -347050, 109)
              else
                if i < 93 then
                  (-568400, -280, 109)
                else
                  if i < 94 then
                    (-568400, 346490, 109)
                  else
                    (-568400, 693250, 109)
        else
          if i < 104 then
            if i < 99 then
              if i < 97 then
                if i < 96 then
                  (-568150, 1040170, 116)
                else
                  (-566810, 1387700, 117)
              else
                if i < 98 then
                  (-468290, -1560750, 118)
                else
                  (-468290, -1213980, 118)
            else
              if i < 101 then
                if i < 100 then
                  (-468290, -867210, 118)
                else
                  (-468290, -520440, 118)
              else
                if i < 102 then
                  (-468290, -173670, 118)
                else
                  if i < 103 then
                    (-468290, 173100, 118)
                  else
                    (-468290, 519870, 118)
          else
            if i < 109 then
              if i < 106 then
                if i < 105 then
                  (-468290, 866640, 118)
                else
                  (-468050, 1213550, 125)
              else
                if i < 107 then
                  (-466710, 1561090, 128)
                else
                  if i < 108 then
                    (-407230, -1751420, 130)
                  else
                    (-405690, 1751770, 130)
            else
              if i < 111 then
                if i < 110 then
                  (-368190, -1387360, 130)
                else
                  (-368190, -1040590, 130)
              else
                if i < 112 then
                  (-368190, -693820, 130)
                else
                  if i < 113 then
                    (-368190, -347050, 130)
                  else
                    (-368190, -280, 130)
      else
        if i < 133 then
          if i < 123 then
            if i < 118 then
              if i < 116 then
                if i < 115 then
                  (-368190, 346490, 130)
                else
                  (-368190, 693250, 130)
              else
                if i < 117 then
                  (-367950, 1040170, 137)
                else
                  (-366600, 1387700, 138)
            else
              if i < 120 then
                if i < 119 then
                  (-268090, -1213980, 139)
                else
                  (-268090, -867210, 139)
              else
                if i < 121 then
                  (-268090, -520440, 139)
                else
                  if i < 122 then
                    (-268090, -173670, 139)
                  else
                    (-268090, 173100, 139)
          else
            if i < 128 then
              if i < 125 then
                if i < 124 then
                  (-268090, 519870, 139)
                else
                  (-268090, 866640, 139)
              else
                if i < 126 then
                  (-267840, 1213550, 147)
                else
                  if i < 127 then
                    (-267800, -1593380, 147)
                  else
                    (-267110, 1592890, 148)
            else
              if i < 130 then
                if i < 129 then
                  (-210010, -1785830, 151)
                else
                  (-208440, 1786020, 151)
              else
                if i < 131 then
                  (-167980, -1387360, 151)
                else
                  if i < 132 then
                    (-167980, -1040590, 151)
                  else
                    (-167980, -693820, 151)
        else
          if i < 142 then
            if i < 137 then
              if i < 135 then
                if i < 134 then
                  (-167980, -347050, 151)
                else
                  (-167980, -280, 151)
              else
                if i < 136 then
                  (-167980, 346490, 151)
                else
                  (-167980, 693250, 151)
            else
              if i < 139 then
                if i < 138 then
                  (-167740, 1040170, 158)
                else
                  (-166390, 1387700, 159)
              else
                if i < 140 then
                  (-67880, -1560750, 161)
                else
                  if i < 141 then
                    (-67880, -1213980, 161)
                  else
                    (-67880, -867210, 161)
          else
            if i < 147 then
              if i < 144 then
                if i < 143 then
                  (-67880, -520440, 161)
                else
                  (-67880, -173670, 161)
              else
                if i < 145 then
                  (-67880, 173100, 161)
                else
                  if i < 146 then
                    (-67880, 519870, 161)
                  else
                    (-67880, 866640, 161)
            else
              if i < 149 then
                if i < 148 then
                  (-67630, 1213550, 169)
                else
                  (-66290, 1561090, 170)
              else
                if i < 150 then
                  (-12490, -1753140, 172)
                else
                  if i < 151 then
                    (-10890, 1753480, 172)
                  else
                    (32220, -1387360, 172)
  else
    if i < 228 then
      if i < 190 then
        if i < 171 then
          if i < 161 then
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  (32220, -1040590, 172)
                else
                  (32220, -693820, 172)
              else
                if i < 155 then
                  (32220, -347050, 172)
                else
                  (32220, -280, 172)
            else
              if i < 158 then
                if i < 157 then
                  (32220, 346490, 172)
                else
                  (32220, 693250, 172)
              else
                if i < 159 then
                  (32470, 1040170, 179)
                else
                  if i < 160 then
                    (33810, 1387700, 180)
                  else
                    (131860, -1585520, 181)
          else
            if i < 166 then
              if i < 163 then
                if i < 162 then
                  (132210, 1588420, 181)
                else
                  (132330, -1213980, 181)
              else
                if i < 164 then
                  (132330, -867210, 181)
                else
                  if i < 165 then
                    (132330, -520440, 181)
                  else
                    (132330, -173670, 181)
            else
              if i < 168 then
                if i < 167 then
                  (132330, 173100, 181)
                else
                  (132330, 519870, 181)
              else
                if i < 169 then
                  (132330, 866640, 181)
                else
                  if i < 170 then
                    (132570, 1213550, 188)
                  else
                    (184550, -1788640, 193)
        else
          if i < 180 then
            if i < 175 then
              if i < 173 then
                if i < 172 then
                  (186240, 1788470, 193)
                else
                  (232400, -1390690, 193)
              else
                if i < 174 then
                  (232430, -1040590, 193)
                else
                  (232430, -693820, 193)
            else
              if i < 177 then
                if i < 176 then
                  (232430, -347050, 193)
                else
                  (232430, -280, 193)
              else
                if i < 178 then
                  (232430, 346490, 193)
                else
                  if i < 179 then
                    (232430, 693250, 193)
                  else
                    (232680, 1040170, 200)
          else
            if i < 185 then
              if i < 182 then
                if i < 181 then
                  (234010, 1390050, 201)
                else
                  (332540, -1213980, 202)
              else
                if i < 183 then
                  (332540, -867210, 202)
                else
                  if i < 184 then
                    (332540, -520440, 202)
                  else
                    (332540, -173670, 202)
            else
              if i < 187 then
                if i < 186 then
                  (332540, 173100, 202)
                else
                  (332540, 519870, 202)
              else
                if i < 188 then
                  (332540, 866640, 202)
                else
                  if i < 189 then
                    (332770, 1215030, 209)
                  else
                    (335350, -1562400, 210)
      else
        if i < 209 then
          if i < 199 then
            if i < 194 then
              if i < 192 then
                if i < 191 then
                  (336140, 1562250, 210)
                else
                  (382240, -1757040, 212)
              else
                if i < 193 then
                  (383900, 1756680, 212)
                else
                  (432580, -1387390, 214)
            else
              if i < 196 then
                if i < 195 then
                  (432640, -1040590, 214)
                else
                  (432640, -693820, 214)
              else
                if i < 197 then
                  (432640, -347050, 214)
                else
                  if i < 198 then
                    (432640, -280, 214)
                  else
                    (432640, 346490, 214)
          else
            if i < 204 then
              if i < 201 then
                if i < 200 then
                  (432640, 693250, 214)
                else
                  (432880, 1040170, 220)
              else
                if i < 202 then
                  (434200, 1387700, 221)
                else
                  if i < 203 then
                    (532740, -1213980, 221)
                  else
                    (532740, -867210, 221)
            else
              if i < 206 then
                if i < 205 then
                  (532740, -520440, 221)
                else
                  (532740, -173670, 221)
              else
                if i < 207 then
                  (532740, 173100, 221)
                else
                  if i < 208 then
                    (532740, 519870, 221)
                  else
                    (532740, 866640, 221)
        else
          if i < 218 then
            if i < 213 then
              if i < 211 then
                if i < 210 then
                  (532980, 1213560, 228)
                else
                  (575200, -1703650, 232)
              else
                if i < 212 then
                  (576810, 1703110, 232)
                else
                  (595020, -1504430, 233)
            else
              if i < 215 then
                if i < 214 then
                  (597210, 1503940, 233)
                else
                  (632850, -1040590, 233)
              else
                if i < 216 then
                  (632850, -693820, 233)
                else
                  if i < 217 then
                    (632850, -347050, 233)
                  else
                    (632850, -280, 233)
          else
            if i < 223 then
              if i < 220 then
                if i < 219 then
                  (632850, 346490, 233)
                else
                  (632850, 693250, 233)
              else
                if i < 221 then
                  (633090, 1040170, 239)
                else
                  if i < 222 then
                    (732810, -1221460, 242)
                  else
                    (732950, -867210, 242)
            else
              if i < 225 then
                if i < 224 then
                  (732950, -520440, 242)
                else
                  (732950, -173670, 242)
              else
                if i < 226 then
                  (732950, 173100, 242)
                else
                  if i < 227 then
                    (732950, 519870, 242)
                  else
                    (732950, 866640, 242)
    else
      if i < 266 then
        if i < 247 then
          if i < 237 then
            if i < 232 then
              if i < 230 then
                if i < 229 then
                  (733060, 1220460, 242)
                else
                  (761030, -1629150, 250)
              else
                if i < 231 then
                  (762570, 1628430, 250)
                else
                  (775190, -1417130, 250)
            else
              if i < 234 then
                if i < 233 then
                  (776960, 1415800, 250)
                else
                  (832910, -1048080, 250)
              else
                if i < 235 then
                  (833050, -693820, 251)
                else
                  if i < 236 then
                    (833050, -347050, 251)
                  else
                    (833050, -280, 251)
          else
            if i < 242 then
              if i < 239 then
                if i < 238 then
                  (833050, 346490, 251)
                else
                  (833050, 693250, 251)
              else
                if i < 240 then
                  (833180, 1047080, 251)
                else
                  if i < 241 then
                    (926030, -1277740, 261)
                  else
                    (926300, 1277860, 261)
            else
              if i < 244 then
                if i < 243 then
                  (933160, -867210, 261)
                else
                  (933160, -520440, 261)
              else
                if i < 245 then
                  (933160, -173670, 261)
                else
                  if i < 246 then
                    (933160, 173100, 261)
                  else
                    (933160, 519870, 261)
        else
          if i < 256 then
            if i < 251 then
              if i < 249 then
                if i < 248 then
                  (933160, 866640, 261)
                else
                  (937430, -1534450, 267)
              else
                if i < 250 then
                  (938870, 1533560, 267)
                else
                  (1032990, -1040750, 267)
            else
              if i < 253 then
                if i < 252 then
                  (1033260, -693820, 268)
                else
                  (1033260, -347050, 268)
              else
                if i < 254 then
                  (1033260, -280, 268)
                else
                  if i < 255 then
                    (1033260, 346490, 268)
                  else
                    (1033260, 693250, 268)
          else
            if i < 261 then
              if i < 258 then
                if i < 257 then
                  (1033260, 1040020, 268)
                else
                  (1102200, -1420720, 274)
              else
                if i < 259 then
                  (1103540, 1419680, 274)
                else
                  if i < 260 then
                    (1119560, -1221270, 274)
                  else
                    (1120550, 1220200, 275)
            else
              if i < 263 then
                if i < 262 then
                  (1133370, -867210, 276)
                else
                  (1133370, -520440, 276)
              else
                if i < 264 then
                  (1133370, -173670, 276)
                else
                  if i < 265 then
                    (1133370, 173100, 276)
                  else
                    (1133370, 519870, 276)
      else
        if i < 285 then
          if i < 275 then
            if i < 270 then
              if i < 268 then
                if i < 267 then
                  (1133370, 866640, 276)
                else
                  (1233200, -1040750, 282)
              else
                if i < 269 then
                  (1233470, -347050, 282)
                else
                  (1233470, -280, 282)
            else
              if i < 272 then
                if i < 271 then
                  (1233470, 346490, 282)
                else
                  (1233470, 693250, 282)
              else
                if i < 273 then
                  (1233470, 1040020, 282)
                else
                  if i < 274 then
                    (1233740, -693980, 283)
                  else
                    (1319770, -1221270, 289)
          else
            if i < 280 then
              if i < 277 then
                if i < 276 then
                  (1320760, 1220200, 289)
                else
                  (1333570, -867520, 289)
              else
                if i < 278 then
                  (1333570, -520440, 289)
                else
                  if i < 279 then
                    (1333570, -173670, 289)
                  else
                    (1333570, 173100, 289)
            else
              if i < 282 then
                if i < 281 then
                  (1333570, 519870, 289)
                else
                  (1333570, 866640, 289)
              else
                if i < 283 then
                  (1433680, -280, 295)
                else
                  if i < 284 then
                    (1440840, -351310, 296)
                  else
                    (1440960, 350700, 296)
        else
          if i < 294 then
            if i < 289 then
              if i < 287 then
                if i < 286 then
                  (1441790, 1060330, 296)
                else
                  (1444730, -1063700, 296)
              else
                if i < 288 then
                  (1467240, -718480, 298)
                else
                  (1467730, 718030, 298)
            else
              if i < 291 then
                if i < 290 then
                  (1533570, -529580, 302)
                else
                  (1533570, 528960, 302)
              else
                if i < 292 then
                  (1533780, -173670, 302)
                else
                  if i < 293 then
                    (1533780, 173310, 302)
                  else
                    (1557460, -897390, 302)
          else
            if i < 299 then
              if i < 296 then
                if i < 295 then
                  (1558300, 896600, 302)
                else
                  (1633880, -70, 304)
              else
                if i < 297 then
                  (1664000, -681470, 304)
                else
                  if i < 298 then
                    (1664390, 680520, 304)
                  else
                    (1694030, 293320, 304)
            else
              if i < 301 then
                if i < 300 then
                  (1694130, -293550, 304)
                else
                  (1729940, -490530, 304)
              else
                if i < 302 then
                  (1730010, 490270, 304)
                else
                  if i < 303 then
                    (1794120, -120100, 304)
                  else
                    (1794130, 119940, 304)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem pack19 : ∃ c : Fin 304 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ ≤ (19 : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let x (i : ℕ) : ℤ := (grid19 i).1
  let y (i : ℕ) : ℤ := (grid19 i).2.1
  let cut (i : ℕ) : ℕ := (grid19 i).2.2
  have sorted : Monotone (fun i : Fin 304 => x i.val) :=
    Fin.monotone_iff_le_succ.mpr (by decide +kernel)
  have cutoff : ∀ i : Fin 304, i.val < cut i.val ∧ cut i.val ≤ 304 := by decide +kernel
  have farCheck : ∀ i : Fin 304,
      (decide (304 ≤ cut i.val) || decide (2 * 100000 ≤ x (cut i.val) - x i.val)) = true := by
    decide +kernel
  have far : ∀ i : Fin 304, cut i.val < 304 → 2 * 100000 ≤ x (cut i.val) - x i.val := by
    intro i hi
    rcases Bool.or_eq_true_iff.mp (farCheck i) with beyond | clear
    · exact (not_le_of_gt hi (of_decide_eq_true beyond)).elim
    · exact of_decide_eq_true clear
  have nearCheck : ∀ i : Fin 304, ((List.range' (i.val + 1) (cut i.val - (i.val+1))).all fun j =>
      decide (4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2)) = true := by
    decide +kernel
  have near : ∀ i : Fin 304, ∀ j ∈ List.range' (i.val + 1) (cut i.val - (i.val + 1)),
      4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2 := by
    intro i j hj
    exact of_decide_eq_true (List.all_eq_true.mp (nearCheck i) j hj)
  exact packingOfFineGrid 19 304 (fun i => x i.val) (fun i => y i.val) (by decide)
    (by decide +kernel) (sepGrid 304 x y cut sorted cutoff far near)


private def grid20 (i : ℕ) : ℤ × ℤ × ℕ :=
  if i < 169 then
    if i < 84 then
      if i < 42 then
        if i < 21 then
          if i < 10 then
            if i < 5 then
              if i < 2 then
                if i < 1 then
                  (-1896950, -98080, 11)
                else
                  (-1896750, 101970, 11)
              else
                if i < 3 then
                  (-1875500, 300890, 11)
                else
                  if i < 4 then
                    (-1849170, -434310, 12)
                  else
                    (-1808500, 580860, 15)
            else
              if i < 7 then
                if i < 6 then
                  (-1793240, -626380, 18)
                else
                  (-1768340, -251310, 18)
              else
                if i < 8 then
                  (-1717410, -811510, 19)
                else
                  if i < 9 then
                    (-1715570, 758960, 19)
                  else
                    (-1706880, 408540, 21)
          else
            if i < 15 then
              if i < 12 then
                if i < 11 then
                  (-1706640, 39690, 22)
                else
                  (-1649510, -446790, 25)
              else
                if i < 13 then
                  (-1641350, 944990, 26)
                else
                  if i < 14 then
                    (-1622540, -987640, 28)
                  else
                    (-1613130, 228400, 28)
            else
              if i < 18 then
                if i < 16 then
                  (-1608450, 582700, 29)
                else
                  if i < 17 then
                    (-1606610, -133560, 32)
                  else
                    (-1593570, -638870, 32)
              else
                if i < 19 then
                  (-1533160, 1121370, 33)
                else
                  if i < 20 then
                    (-1507030, 53020, 33)
                  else
                    (-1507030, 399530, 33)
        else
          if i < 31 then
            if i < 26 then
              if i < 23 then
                if i < 22 then
                  (-1506820, 755020, 39)
                else
                  (-1506580, -306810, 39)
              else
                if i < 24 then
                  (-1503580, -1160110, 39)
                else
                  if i < 25 then
                    (-1450820, -779020, 41)
                  else
                    (-1448040, -498110, 41)
            else
              if i < 28 then
                if i < 27 then
                  (-1440860, 943880, 41)
                else
                  (-1422760, -977090, 41)
              else
                if i < 29 then
                  (-1408590, 573690, 41)
                else
                  if i < 30 then
                    (-1407000, -120230, 42)
                  else
                    (-1407000, 226270, 42)
          else
            if i < 36 then
              if i < 33 then
                if i < 32 then
                  (-1406720, 1276400, 48)
                else
                  (-1372280, -1311100, 49)
              else
                if i < 34 then
                  (-1306970, -639980, 50)
                else
                  if i < 35 then
                    (-1306970, -293480, 50)
                  else
                    (-1306970, 53020, 50)
            else
              if i < 39 then
                if i < 37 then
                  (-1306970, 399530, 50)
                else
                  if i < 38 then
                    (-1306970, 746030, 50)
                  else
                    (-1306970, 1092530, 50)
              else
                if i < 40 then
                  (-1268490, -1104460, 57)
                else
                  if i < 41 then
                    (-1252390, -833640, 57)
                  else
                    (-1208050, 1465840, 59)
      else
        if i < 63 then
          if i < 52 then
            if i < 47 then
              if i < 44 then
                if i < 43 then
                  (-1206950, -466730, 59)
                else
                  (-1206950, -120230, 59)
              else
                if i < 45 then
                  (-1206950, 226270, 59)
                else
                  if i < 46 then
                    (-1206950, 572780, 59)
                  else
                    (-1206950, 919280, 59)
            else
              if i < 49 then
                if i < 48 then
                  (-1206950, 1265790, 59)
                else
                  (-1195740, -1475890, 67)
              else
                if i < 50 then
                  (-1168460, -1277710, 68)
                else
                  if i < 51 then
                    (-1106920, -986490, 68)
                  else
                    (-1106920, -639980, 68)
          else
            if i < 57 then
              if i < 54 then
                if i < 53 then
                  (-1106920, -293480, 68)
                else
                  (-1106920, 53020, 68)
              else
                if i < 55 then
                  (-1106920, 399530, 68)
                else
                  if i < 56 then
                    (-1106920, 746030, 68)
                  else
                    (-1106920, 1092530, 68)
            else
              if i < 60 then
                if i < 58 then
                  (-1047180, 1584760, 78)
                else
                  if i < 59 then
                    (-1013330, -1558040, 79)
                  else
                    (-1006890, -1159740, 79)
              else
                if i < 61 then
                  (-1006890, -813240, 79)
                else
                  if i < 62 then
                    (-1006890, -466730, 79)
                  else
                    (-1006890, -120230, 79)
        else
          if i < 73 then
            if i < 68 then
              if i < 65 then
                if i < 64 then
                  (-1006890, 226270, 79)
                else
                  (-1006890, 572780, 79)
              else
                if i < 66 then
                  (-1006890, 919280, 79)
                else
                  if i < 67 then
                    (-1006890, 1265790, 79)
                  else
                    (-985800, -1359300, 87)
            else
              if i < 70 then
                if i < 69 then
                  (-906870, -986490, 88)
                else
                  (-906870, -639980, 88)
              else
                if i < 71 then
                  (-906870, -293480, 88)
                else
                  if i < 72 then
                    (-906870, 53020, 88)
                  else
                    (-906870, 399530, 88)
          else
            if i < 78 then
              if i < 75 then
                if i < 74 then
                  (-906870, 746030, 88)
                else
                  (-906870, 1092530, 88)
              else
                if i < 76 then
                  (-906870, 1439040, 88)
                else
                  if i < 77 then
                    (-864280, -1691470, 98)
                  else
                    (-852690, 1631620, 98)
            else
              if i < 81 then
                if i < 79 then
                  (-823240, -1495670, 99)
                else
                  if i < 80 then
                    (-806840, -1159740, 99)
                  else
                    (-806840, -813240, 99)
              else
                if i < 82 then
                  (-806840, -466730, 99)
                else
                  if i < 83 then
                    (-806840, -120230, 99)
                  else
                    (-806840, 226270, 99)
    else
      if i < 126 then
        if i < 105 then
          if i < 94 then
            if i < 89 then
              if i < 86 then
                if i < 85 then
                  (-806840, 572780, 99)
                else
                  (-806840, 919280, 99)
              else
                if i < 87 then
                  (-806840, 1265790, 99)
                else
                  if i < 88 then
                    (-707910, 1486930, 109)
                  else
                    (-706810, -1332990, 109)
            else
              if i < 91 then
                if i < 90 then
                  (-706810, -986490, 109)
                else
                  (-706810, -639980, 109)
              else
                if i < 92 then
                  (-706810, -293480, 109)
                else
                  if i < 93 then
                    (-706810, 53020, 109)
                  else
                    (-706810, 399530, 109)
          else
            if i < 99 then
              if i < 96 then
                if i < 95 then
                  (-706810, 746030, 109)
                else
                  (-706810, 1092530, 109)
              else
                if i < 97 then
                  (-703180, 1764540, 119)
                else
                  if i < 98 then
                    (-681580, -1772990, 119)
                  else
                    (-624770, -1520830, 119)
            else
              if i < 102 then
                if i < 100 then
                  (-606780, -1159740, 119)
                else
                  if i < 101 then
                    (-606780, -813240, 119)
                  else
                    (-606780, -466730, 119)
              else
                if i < 103 then
                  (-606780, -120230, 119)
                else
                  if i < 104 then
                    (-606780, 226270, 119)
                  else
                    (-606780, 572780, 119)
        else
          if i < 115 then
            if i < 110 then
              if i < 107 then
                if i < 106 then
                  (-606780, 919280, 119)
                else
                  (-606780, 1265790, 119)
              else
                if i < 108 then
                  (-551580, 1634010, 129)
                else
                  if i < 109 then
                    (-508440, 1829620, 130)
                  else
                    (-506760, -1332990, 130)
            else
              if i < 112 then
                if i < 111 then
                  (-506760, -986490, 130)
                else
                  (-506760, -639980, 130)
              else
                if i < 113 then
                  (-506760, -293480, 130)
                else
                  if i < 114 then
                    (-506760, 53020, 130)
                  else
                    (-506760, 399530, 130)
          else
            if i < 120 then
              if i < 117 then
                if i < 116 then
                  (-506760, 746030, 130)
                else
                  (-506760, 1092530, 130)
              else
                if i < 118 then
                  (-506760, 1439040, 130)
                else
                  if i < 119 then
                    (-503870, -1681130, 140)
                  else
                    (-406730, -1506240, 142)
            else
              if i < 123 then
                if i < 121 then
                  (-406730, -1159740, 142)
                else
                  if i < 122 then
                    (-406730, -813240, 142)
                  else
                    (-406730, -466730, 142)
              else
                if i < 124 then
                  (-406730, -120230, 142)
                else
                  if i < 125 then
                    (-406730, 226270, 142)
                  else
                    (-406730, 572780, 142)
      else
        if i < 147 then
          if i < 136 then
            if i < 131 then
              if i < 128 then
                if i < 127 then
                  (-406730, 919280, 142)
                else
                  (-406730, 1265790, 142)
              else
                if i < 129 then
                  (-405970, -1855600, 151)
                else
                  if i < 130 then
                    (-351530, 1634010, 152)
                  else
                    (-306700, -1332990, 153)
            else
              if i < 133 then
                if i < 132 then
                  (-306700, -986490, 153)
                else
                  (-306700, -639980, 153)
              else
                if i < 134 then
                  (-306700, -293480, 153)
                else
                  if i < 135 then
                    (-306700, 53020, 153)
                  else
                    (-306700, 399530, 153)
          else
            if i < 141 then
              if i < 138 then
                if i < 137 then
                  (-306700, 746030, 153)
                else
                  (-306700, 1092530, 153)
              else
                if i < 139 then
                  (-306700, 1439040, 153)
                else
                  if i < 140 then
                    (-306190, 1874570, 162)
                  else
                    (-303810, -1681130, 162)
            else
              if i < 144 then
                if i < 142 then
                  (-208560, -1888000, 164)
                else
                  if i < 143 then
                    (-206680, -1506240, 164)
                  else
                    (-206680, -1159740, 164)
              else
                if i < 145 then
                  (-206680, -813240, 164)
                else
                  if i < 146 then
                    (-206680, -466730, 164)
                  else
                    (-206680, -120230, 164)
        else
          if i < 158 then
            if i < 152 then
              if i < 149 then
                if i < 148 then
                  (-206680, 226270, 164)
                else
                  (-206680, 572780, 164)
              else
                if i < 150 then
                  (-206680, 919280, 164)
                else
                  if i < 151 then
                    (-206680, 1265790, 164)
                  else
                    (-172740, 1723770, 174)
            else
              if i < 155 then
                if i < 153 then
                  (-106780, -1715780, 174)
                else
                  if i < 154 then
                    (-106650, -1332990, 175)
                  else
                    (-106650, -986490, 175)
              else
                if i < 156 then
                  (-106650, -639980, 175)
                else
                  if i < 157 then
                    (-106650, -293480, 175)
                  else
                    (-106650, 53020, 175)
          else
            if i < 163 then
              if i < 160 then
                if i < 159 then
                  (-106650, 399530, 175)
                else
                  (-106650, 746030, 175)
              else
                if i < 161 then
                  (-106650, 1092530, 175)
                else
                  if i < 162 then
                    (-106650, 1439040, 175)
                  else
                    (-74480, 1898030, 184)
            else
              if i < 166 then
                if i < 164 then
                  (-9620, -1540880, 187)
                else
                  if i < 165 then
                    (-6620, -1159740, 187)
                  else
                    (-6620, -813240, 187)
              else
                if i < 167 then
                  (-6620, -466730, 187)
                else
                  if i < 168 then
                    (-6620, -120230, 187)
                  else
                    (-6620, 226270, 187)
  else
    if i < 253 then
      if i < 211 then
        if i < 190 then
          if i < 179 then
            if i < 174 then
              if i < 171 then
                if i < 170 then
                  (-6620, 572780, 187)
                else
                  (-6620, 919280, 187)
              else
                if i < 172 then
                  (-6620, 1265790, 187)
                else
                  if i < 173 then
                    (-6620, 1612290, 187)
                  else
                    (-4850, -1899480, 195)
            else
              if i < 176 then
                if i < 175 then
                  (93250, -1718610, 197)
                else
                  (93400, -1333070, 197)
              else
                if i < 177 then
                  (93400, -986490, 197)
                else
                  if i < 178 then
                    (93400, -639980, 197)
                  else
                    (93400, -293480, 197)
          else
            if i < 184 then
              if i < 181 then
                if i < 180 then
                  (93400, 53020, 197)
                else
                  (93400, 399530, 197)
              else
                if i < 182 then
                  (93400, 746030, 197)
                else
                  if i < 183 then
                    (93400, 1092530, 197)
                  else
                    (93400, 1439040, 197)
            else
              if i < 187 then
                if i < 185 then
                  (125560, 1895330, 207)
                else
                  if i < 186 then
                    (172730, 1700920, 208)
                  else
                    (187950, -1509370, 208)
              else
                if i < 188 then
                  (193430, -1159740, 209)
                else
                  if i < 189 then
                    (193430, -813240, 209)
                  else
                    (193430, -466730, 209)
        else
          if i < 200 then
            if i < 195 then
              if i < 192 then
                if i < 191 then
                  (193430, -120230, 209)
                else
                  (193430, 226270, 209)
              else
                if i < 193 then
                  (193430, 572780, 209)
                else
                  if i < 194 then
                    (193430, 919280, 209)
                  else
                    (193430, 1265790, 209)
            else
              if i < 197 then
                if i < 196 then
                  (197830, -1889160, 218)
                else
                  (289840, -1681530, 218)
              else
                if i < 198 then
                  (293460, -1332990, 219)
                else
                  if i < 199 then
                    (293460, -986490, 219)
                  else
                    (293460, -639980, 219)
          else
            if i < 205 then
              if i < 202 then
                if i < 201 then
                  (293460, -293480, 219)
                else
                  (293460, 53020, 219)
              else
                if i < 203 then
                  (293460, 399530, 219)
                else
                  if i < 204 then
                    (293460, 746030, 219)
                  else
                    (293460, 1092530, 219)
            else
              if i < 208 then
                if i < 206 then
                  (293460, 1439040, 219)
                else
                  if i < 207 then
                    (317510, 1838980, 229)
                  else
                    (359030, 1628040, 229)
              else
                if i < 209 then
                  (389870, -1508280, 230)
                else
                  if i < 210 then
                    (393490, -1159740, 231)
                  else
                    (393490, -813240, 231)
      else
        if i < 232 then
          if i < 221 then
            if i < 216 then
              if i < 213 then
                if i < 212 then
                  (393490, -466730, 231)
                else
                  (393490, -120230, 231)
              else
                if i < 214 then
                  (393490, 226270, 231)
                else
                  if i < 215 then
                    (393490, 572780, 231)
                  else
                    (393490, 919280, 231)
            else
              if i < 218 then
                if i < 217 then
                  (393490, 1265790, 231)
                else
                  (395420, -1857870, 239)
              else
                if i < 219 then
                  (489890, -1681530, 240)
                else
                  if i < 220 then
                    (493510, -1332990, 240)
                  else
                    (493510, -986490, 240)
          else
            if i < 226 then
              if i < 223 then
                if i < 222 then
                  (493510, -639980, 240)
                else
                  (493510, -293480, 240)
              else
                if i < 224 then
                  (493510, 53020, 240)
                else
                  if i < 225 then
                    (493510, 399530, 240)
                  else
                    (493510, 746030, 240)
            else
              if i < 229 then
                if i < 227 then
                  (493510, 1092530, 240)
                else
                  if i < 228 then
                    (493510, 1439040, 240)
                  else
                    (517240, 1827710, 250)
              else
                if i < 230 then
                  (559080, 1628040, 250)
                else
                  if i < 231 then
                    (589920, -1508280, 250)
                  else
                    (593540, -1159740, 251)
        else
          if i < 242 then
            if i < 237 then
              if i < 234 then
                if i < 233 then
                  (593540, -813240, 251)
                else
                  (593540, -466730, 251)
              else
                if i < 235 then
                  (593540, -120230, 251)
                else
                  if i < 236 then
                    (593540, 226270, 251)
                  else
                    (593540, 572780, 251)
            else
              if i < 239 then
                if i < 238 then
                  (593540, 919280, 251)
                else
                  (593540, 1265790, 251)
              else
                if i < 240 then
                  (664300, -1779540, 261)
                else
                  if i < 241 then
                    (693570, -1332990, 261)
                  else
                    (693570, -986490, 261)
          else
            if i < 247 then
              if i < 244 then
                if i < 243 then
                  (693570, -639980, 261)
                else
                  (693570, -293480, 261)
              else
                if i < 245 then
                  (693570, 53020, 261)
                else
                  if i < 246 then
                    (693570, 399530, 261)
                  else
                    (693570, 746030, 261)
            else
              if i < 250 then
                if i < 248 then
                  (693570, 1092530, 261)
                else
                  if i < 249 then
                    (699300, 1482620, 269)
                  else
                    (706600, 1763170, 269)
              else
                if i < 251 then
                  (789980, -1508280, 271)
                else
                  if i < 252 then
                    (793590, -1159740, 271)
                  else
                    (793590, -813240, 271)
    else
      if i < 295 then
        if i < 274 then
          if i < 263 then
            if i < 258 then
              if i < 255 then
                if i < 254 then
                  (793590, -466730, 271)
                else
                  (793590, -120230, 271)
              else
                if i < 256 then
                  (793590, 226270, 271)
                else
                  if i < 257 then
                    (793590, 572780, 271)
                  else
                    (793590, 919280, 271)
            else
              if i < 260 then
                if i < 259 then
                  (793590, 1265790, 271)
                else
                  (847770, -1699800, 279)
              else
                if i < 261 then
                  (857860, 1632250, 280)
                else
                  if i < 262 then
                    (893620, -986490, 280)
                  else
                    (893620, -639980, 280)
          else
            if i < 268 then
              if i < 265 then
                if i < 264 then
                  (893620, -293480, 280)
                else
                  (893620, 53020, 280)
              else
                if i < 266 then
                  (893620, 399530, 280)
                else
                  if i < 267 then
                    (893620, 746030, 280)
                  else
                    (893790, 1092630, 286)
            else
              if i < 271 then
                if i < 269 then
                  (898210, 1436300, 286)
                else
                  if i < 270 then
                    (922200, -1348790, 287)
                  else
                    (984740, -1553990, 289)
              else
                if i < 272 then
                  (993650, -1159740, 289)
                else
                  if i < 273 then
                    (993650, -813240, 289)
                  else
                    (993650, -466730, 289)
        else
          if i < 284 then
            if i < 279 then
              if i < 276 then
                if i < 275 then
                  (993650, -120230, 289)
                else
                  (993650, 226270, 289)
              else
                if i < 277 then
                  (993650, 572780, 289)
                else
                  if i < 278 then
                    (993650, 919280, 289)
                  else
                    (998410, 1263150, 295)
            else
              if i < 281 then
                if i < 280 then
                  (1051480, 1581910, 298)
                else
                  (1093670, -986490, 298)
              else
                if i < 282 then
                  (1093670, -639980, 298)
                else
                  if i < 283 then
                    (1093670, -293480, 298)
                  else
                    (1093670, 53020, 298)
          else
            if i < 289 then
              if i < 286 then
                if i < 285 then
                  (1093670, 399530, 298)
                else
                  (1093670, 746030, 298)
              else
                if i < 287 then
                  (1098270, 1089800, 302)
                else
                  if i < 288 then
                    (1140760, -1295310, 304)
                  else
                    (1175080, -1492400, 305)
            else
              if i < 292 then
                if i < 290 then
                  (1193700, -813240, 306)
                else
                  if i < 291 then
                    (1193700, -466730, 306)
                  else
                    (1193700, -120230, 306)
              else
                if i < 293 then
                  (1193700, 226270, 306)
                else
                  if i < 294 then
                    (1193700, 572780, 306)
                  else
                    (1198290, 916550, 311)
      else
        if i < 316 then
          if i < 305 then
            if i < 300 then
              if i < 297 then
                if i < 296 then
                  (1198460, 1262960, 311)
                else
                  (1212030, 1462550, 312)
              else
                if i < 298 then
                  (1240790, -1122060, 312)
                else
                  if i < 299 then
                    (1293730, -639980, 315)
                  else
                    (1293730, -293480, 315)
            else
              if i < 302 then
                if i < 301 then
                  (1293730, 53020, 315)
                else
                  (1293730, 399530, 315)
              else
                if i < 303 then
                  (1298490, 1089700, 317)
                else
                  if i < 304 then
                    (1333020, -1353170, 318)
                  else
                    (1341640, 777000, 318)
          else
            if i < 310 then
              if i < 307 then
                if i < 306 then
                  (1393450, 583770, 321)
                else
                  (1393750, -813240, 323)
              else
                if i < 308 then
                  (1393750, -466730, 323)
                else
                  if i < 309 then
                    (1393750, -120230, 323)
                  else
                    (1393750, 226270, 323)
            else
              if i < 313 then
                if i < 311 then
                  (1397070, 1286960, 323)
                else
                  if i < 312 then
                    (1408340, -1012760, 323)
                  else
                    (1442260, 950590, 325)
              else
                if i < 314 then
                  (1467950, -1205440, 326)
                else
                  if i < 315 then
                    (1493480, 410520, 327)
                  else
                    (1493780, -293480, 329)
        else
          if i < 327 then
            if i < 321 then
              if i < 318 then
                if i < 317 then
                  (1493780, 53020, 329)
                else
                  (1524670, 1132880, 330)
              else
                if i < 319 then
                  (1541690, 777000, 331)
                else
                  if i < 320 then
                    (1558730, -700080, 332)
                  else
                    (1590570, -502580, 332)
            else
              if i < 324 then
                if i < 322 then
                  (1593510, 237270, 332)
                else
                  if i < 323 then
                    (1593510, 583770, 332)
                  else
                    (1608380, -1010520, 332)
              else
                if i < 325 then
                  (1609640, -117630, 332)
                else
                  if i < 326 then
                    (1642270, 954450, 335)
                  else
                    (1690600, -329320, 337)
          else
            if i < 332 then
              if i < 329 then
                if i < 328 then
                  (1693530, 64020, 337)
                else
                  (1693530, 410520, 337)
              else
                if i < 330 then
                  (1705740, -835760, 338)
                else
                  if i < 331 then
                    (1740990, 759610, 338)
                  else
                    (1749740, -640600, 338)
            else
              if i < 335 then
                if i < 333 then
                  (1811220, 572290, 338)
                else
                  if i < 334 then
                    (1841440, -70680, 338)
                  else
                    (1842150, -463170, 338)
              else
                if i < 336 then
                  (1872240, 320600, 338)
                else
                  if i < 337 then
                    (1880650, -266860, 338)
                  else
                    (1895570, 121910, 338)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem pack20 : ∃ c : Fin 338 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ ≤ (20 : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let x (i : ℕ) : ℤ := (grid20 i).1
  let y (i : ℕ) : ℤ := (grid20 i).2.1
  let cut (i : ℕ) : ℕ := (grid20 i).2.2
  have sorted : Monotone (fun i : Fin 338 => x i.val) :=
    Fin.monotone_iff_le_succ.mpr (by decide +kernel)
  have cutoff : ∀ i : Fin 338, i.val < cut i.val ∧ cut i.val ≤ 338 := by decide +kernel
  have farCheck : ∀ i : Fin 338,
      (decide (338 ≤ cut i.val) || decide (2 * 100000 ≤ x (cut i.val) - x i.val)) = true := by
    decide +kernel
  have far : ∀ i : Fin 338, cut i.val < 338 → 2 * 100000 ≤ x (cut i.val) - x i.val := by
    intro i hi
    rcases Bool.or_eq_true_iff.mp (farCheck i) with beyond | clear
    · exact (not_le_of_gt hi (of_decide_eq_true beyond)).elim
    · exact of_decide_eq_true clear
  have nearCheck : ∀ i : Fin 338, ((List.range' (i.val + 1) (cut i.val - (i.val+1))).all fun j =>
      decide (4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2)) = true := by
    decide +kernel
  have near : ∀ i : Fin 338, ∀ j ∈ List.range' (i.val + 1) (cut i.val - (i.val + 1)),
      4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2 := by
    intro i j hj
    exact of_decide_eq_true (List.all_eq_true.mp (nearCheck i) j hj)
  exact packingOfFineGrid 20 338 (fun i => x i.val) (fun i => y i.val) (by decide)
    (by decide +kernel) (sepGrid 338 x y cut sorted cutoff far near)


private def grid21 (i : ℕ) : ℤ × ℤ × ℕ :=
  if i < 187 then
    if i < 93 then
      if i < 46 then
        if i < 23 then
          if i < 11 then
            if i < 5 then
              if i < 2 then
                if i < 1 then
                  (-1994380, 144690, 12)
                else
                  (-1984690, -243890, 12)
              else
                if i < 3 then
                  (-1969940, 343230, 12)
                else
                  if i < 4 then
                    (-1950390, -440960, 12)
                  else
                    (-1942190, -48420, 13)
            else
              if i < 8 then
                if i < 6 then
                  (-1900290, 622420, 15)
                else
                  if i < 7 then
                    (-1874860, -626190, 18)
                  else
                    (-1828590, 809160, 21)
              else
                if i < 9 then
                  (-1823920, -819630, 22)
                else
                  if i < 10 then
                    (-1800270, 449180, 23)
                  else
                    (-1799960, 92250, 25)
          else
            if i < 17 then
              if i < 14 then
                if i < 12 then
                  (-1795520, -308910, 25)
                else
                  if i < 13 then
                    (-1745740, -101810, 25)
                  else
                    (-1737660, 988480, 25)
              else
                if i < 15 then
                  (-1709750, 270790, 26)
                else
                  if i < 16 then
                    (-1700250, 623330, 29)
                  else
                    (-1690120, -478930, 32)
            else
              if i < 20 then
                if i < 18 then
                  (-1681860, -678800, 33)
                else
                  if i < 19 then
                    (-1668770, -1101680, 33)
                  else
                    (-1642270, -903410, 35)
              else
                if i < 21 then
                  (-1629140, 1159470, 35)
                else
                  if i < 22 then
                    (-1628550, 810080, 35)
                  else
                    (-1605610, -246070, 36)
        else
          if i < 34 then
            if i < 28 then
              if i < 25 then
                if i < 24 then
                  (-1600230, 103400, 37)
                else
                  (-1600230, 450100, 37)
              else
                if i < 26 then
                  (-1531400, 984940, 41)
                else
                  if i < 27 then
                    (-1505590, -72830, 42)
                  else
                    (-1505140, 1316440, 42)
            else
              if i < 31 then
                if i < 29 then
                  (-1500400, 276750, 45)
                else
                  if i < 30 then
                    (-1500210, -762570, 45)
                  else
                    (-1500210, -416090, 45)
              else
                if i < 32 then
                  (-1500210, 623330, 45)
                else
                  if i < 33 then
                    (-1486020, -1183040, 51)
                  else
                    (-1456940, -980750, 52)
          else
            if i < 40 then
              if i < 37 then
                if i < 35 then
                  (-1447690, -1379370, 52)
                else
                  if i < 36 then
                    (-1428520, 810080, 52)
                  else
                    (-1405150, 1140110, 52)
              else
                if i < 38 then
                  (-1400190, -589330, 53)
                else
                  if i < 39 then
                    (-1400190, -242860, 53)
                  else
                    (-1400190, 103620, 53)
            else
              if i < 43 then
                if i < 41 then
                  (-1400190, 450100, 53)
                else
                  if i < 42 then
                    (-1306970, 1513370, 62)
                  else
                    (-1305130, 1313350, 62)
              else
                if i < 44 then
                  (-1304640, 967150, 63)
                else
                  if i < 45 then
                    (-1302630, -1517110, 63)
                  else
                    (-1300170, -1109040, 63)
      else
        if i < 69 then
          if i < 57 then
            if i < 51 then
              if i < 48 then
                if i < 47 then
                  (-1300170, -762570, 63)
                else
                  (-1300170, -416090, 63)
              else
                if i < 49 then
                  (-1300170, -69620, 63)
                else
                  if i < 50 then
                    (-1300170, 276860, 63)
                  else
                    (-1300170, 623330, 63)
            else
              if i < 54 then
                if i < 52 then
                  (-1258650, -1304790, 70)
                else
                  if i < 53 then
                    (-1204620, 1140390, 70)
                  else
                    (-1200150, -935810, 72)
              else
                if i < 55 then
                  (-1200150, -589330, 72)
                else
                  if i < 56 then
                    (-1200150, -242860, 72)
                  else
                    (-1200150, 103620, 72)
          else
            if i < 63 then
              if i < 60 then
                if i < 58 then
                  (-1200150, 450100, 72)
                else
                  if i < 59 then
                    (-1200150, 796570, 72)
                  else
                    (-1149230, 1636390, 81)
              else
                if i < 61 then
                  (-1137980, -1644230, 81)
                else
                  if i < 62 then
                    (-1115890, -1445420, 81)
                  else
                    (-1105090, 1313910, 82)
            else
              if i < 66 then
                if i < 64 then
                  (-1100140, -1109040, 82)
                else
                  if i < 65 then
                    (-1100140, -762570, 82)
                  else
                    (-1100140, -416090, 82)
              else
                if i < 67 then
                  (-1100140, -69620, 82)
                else
                  if i < 68 then
                    (-1100140, 276860, 82)
                  else
                    (-1100140, 623330, 82)
        else
          if i < 81 then
            if i < 75 then
              if i < 72 then
                if i < 70 then
                  (-1100140, 969810, 82)
                else
                  if i < 71 then
                    (-1004590, 1486860, 91)
                  else
                    (-1000600, 1143330, 93)
              else
                if i < 73 then
                  (-1000120, -1282280, 93)
                else
                  if i < 74 then
                    (-1000120, -935810, 93)
                  else
                    (-1000120, -589330, 93)
            else
              if i < 78 then
                if i < 76 then
                  (-1000120, -242860, 93)
                else
                  if i < 77 then
                    (-1000120, 103620, 93)
                  else
                    (-1000120, 450100, 93)
              else
                if i < 79 then
                  (-1000120, 796570, 93)
                else
                  if i < 80 then
                    (-968000, -1749700, 102)
                  else
                    (-954100, 1680430, 102)
          else
            if i < 87 then
              if i < 84 then
                if i < 82 then
                  (-909650, -1460780, 102)
                else
                  if i < 83 then
                    (-900100, -1109040, 103)
                  else
                    (-900100, -762570, 103)
              else
                if i < 85 then
                  (-900100, -416090, 103)
                else
                  if i < 86 then
                    (-900100, -69620, 103)
                  else
                    (-900100, 276860, 103)
            else
              if i < 90 then
                if i < 88 then
                  (-900100, 623330, 103)
                else
                  if i < 89 then
                    (-900100, 969810, 103)
                  else
                    (-900100, 1316290, 103)
              else
                if i < 91 then
                  (-816290, 1825420, 113)
                else
                  if i < 92 then
                    (-802320, 1491120, 113)
                  else
                    (-802000, -1638090, 113)
    else
      if i < 140 then
        if i < 116 then
          if i < 104 then
            if i < 98 then
              if i < 95 then
                if i < 94 then
                  (-800080, -1282280, 114)
                else
                  (-800080, -935810, 114)
              else
                if i < 96 then
                  (-800080, -589330, 114)
                else
                  if i < 97 then
                    (-800080, -242860, 114)
                  else
                    (-800080, 103620, 114)
            else
              if i < 101 then
                if i < 99 then
                  (-800080, 450100, 114)
                else
                  if i < 100 then
                    (-800080, 796570, 114)
                  else
                    (-800080, 1143050, 114)
              else
                if i < 102 then
                  (-788340, -1837660, 124)
                else
                  if i < 103 then
                    (-709580, -1460680, 124)
                  else
                    (-700060, -1109040, 124)
          else
            if i < 110 then
              if i < 107 then
                if i < 105 then
                  (-700060, -762570, 124)
                else
                  if i < 106 then
                    (-700060, -416090, 124)
                  else
                    (-700060, -69620, 124)
              else
                if i < 108 then
                  (-700060, 276860, 124)
                else
                  if i < 109 then
                    (-700060, 623330, 124)
                  else
                    (-700060, 969810, 124)
            else
              if i < 113 then
                if i < 111 then
                  (-700060, 1316290, 124)
                else
                  if i < 112 then
                    (-699040, 1663350, 134)
                  else
                    (-617300, 1845920, 136)
              else
                if i < 114 then
                  (-600610, -1628430, 136)
                else
                  if i < 115 then
                    (-600040, -1282280, 137)
                  else
                    (-600040, -935810, 137)
        else
          if i < 128 then
            if i < 122 then
              if i < 119 then
                if i < 117 then
                  (-600040, -589330, 137)
                else
                  if i < 118 then
                    (-600040, -242860, 137)
                  else
                    (-600040, 103620, 137)
              else
                if i < 120 then
                  (-600040, 450100, 137)
                else
                  if i < 121 then
                    (-600040, 796570, 137)
                  else
                    (-600040, 1143050, 137)
            else
              if i < 125 then
                if i < 123 then
                  (-600040, 1489520, 137)
                else
                  if i < 124 then
                    (-588530, -1828100, 146)
                  else
                    (-500020, -1455520, 146)
              else
                if i < 126 then
                  (-500020, -1109040, 146)
                else
                  if i < 127 then
                    (-500020, -762570, 146)
                  else
                    (-500020, -416090, 146)
          else
            if i < 134 then
              if i < 131 then
                if i < 129 then
                  (-500020, -69620, 146)
                else
                  if i < 130 then
                    (-500020, 276860, 146)
                  else
                    (-500020, 623330, 146)
              else
                if i < 132 then
                  (-500020, 969810, 146)
                else
                  if i < 133 then
                    (-500020, 1316290, 146)
                  else
                    (-499190, 1681850, 157)
            else
              if i < 137 then
                if i < 135 then
                  (-446020, 1949240, 158)
                else
                  if i < 136 then
                    (-431830, -1952440, 158)
                  else
                    (-400570, -1629090, 159)
              else
                if i < 138 then
                  (-400000, -1282280, 159)
                else
                  if i < 139 then
                    (-400000, -935810, 159)
                  else
                    (-400000, -589330, 159)
      else
        if i < 163 then
          if i < 151 then
            if i < 145 then
              if i < 142 then
                if i < 141 then
                  (-400000, -242860, 159)
                else
                  (-400000, 103620, 159)
              else
                if i < 143 then
                  (-400000, 450100, 159)
                else
                  if i < 144 then
                    (-400000, 796570, 159)
                  else
                    (-400000, 1143050, 159)
            else
              if i < 148 then
                if i < 146 then
                  (-400000, 1489520, 159)
                else
                  if i < 147 then
                    (-299990, -1801990, 171)
                  else
                    (-299980, -1455520, 171)
              else
                if i < 149 then
                  (-299980, -1109040, 171)
                else
                  if i < 150 then
                    (-299980, -762570, 171)
                  else
                    (-299980, -416090, 171)
          else
            if i < 157 then
              if i < 154 then
                if i < 152 then
                  (-299980, -69620, 171)
                else
                  if i < 153 then
                    (-299980, 276860, 171)
                  else
                    (-299980, 623330, 171)
              else
                if i < 155 then
                  (-299980, 969810, 171)
                else
                  if i < 156 then
                    (-299980, 1316290, 171)
                  else
                    (-299980, 1662760, 171)
            else
              if i < 160 then
                if i < 158 then
                  (-266960, 1860050, 181)
                else
                  if i < 159 then
                    (-223990, -1987040, 181)
                  else
                    (-199970, -1628760, 182)
              else
                if i < 161 then
                  (-199970, -1282280, 182)
                else
                  if i < 162 then
                    (-199970, -935810, 182)
                  else
                    (-199970, -589330, 182)
        else
          if i < 175 then
            if i < 169 then
              if i < 166 then
                if i < 164 then
                  (-199970, -242860, 182)
                else
                  if i < 165 then
                    (-199970, 103620, 182)
                  else
                    (-199970, 450100, 182)
              else
                if i < 167 then
                  (-199970, 796570, 182)
                else
                  if i < 168 then
                    (-199970, 1143050, 182)
                  else
                    (-199970, 1489520, 182)
            else
              if i < 172 then
                if i < 170 then
                  (-120220, 1996000, 193)
                else
                  if i < 171 then
                    (-101740, -1828700, 194)
                  else
                    (-99950, -1455520, 194)
              else
                if i < 173 then
                  (-99950, -1109040, 194)
                else
                  if i < 174 then
                    (-99950, -762570, 194)
                  else
                    (-99950, -416090, 194)
          else
            if i < 181 then
              if i < 178 then
                if i < 176 then
                  (-99950, -69620, 194)
                else
                  if i < 177 then
                    (-99950, 276860, 194)
                  else
                    (-99950, 623330, 194)
              else
                if i < 179 then
                  (-99950, 969810, 194)
                else
                  if i < 180 then
                    (-99950, 1316290, 194)
                  else
                    (-99950, 1662760, 194)
            else
              if i < 184 then
                if i < 182 then
                  (-60, 1836080, 205)
                else
                  if i < 183 then
                    (70, -1628760, 205)
                  else
                    (70, -1282280, 205)
              else
                if i < 185 then
                  (70, -935810, 205)
                else
                  if i < 186 then
                    (70, -589330, 205)
                  else
                    (70, -242860, 205)
  else
    if i < 280 then
      if i < 233 then
        if i < 210 then
          if i < 198 then
            if i < 192 then
              if i < 189 then
                if i < 188 then
                  (70, 103620, 205)
                else
                  (70, 450100, 205)
              else
                if i < 190 then
                  (70, 796570, 205)
                else
                  if i < 191 then
                    (70, 1143050, 205)
                  else
                    (70, 1489520, 205)
            else
              if i < 195 then
                if i < 193 then
                  (2460, -1999560, 215)
                else
                  if i < 194 then
                    (96750, -1803880, 217)
                  else
                    (100090, -1455520, 218)
              else
                if i < 196 then
                  (100090, -1109040, 218)
                else
                  if i < 197 then
                    (100090, -762570, 218)
                  else
                    (100090, -416090, 218)
          else
            if i < 204 then
              if i < 201 then
                if i < 199 then
                  (100090, -69620, 218)
                else
                  if i < 200 then
                    (100090, 276860, 218)
                  else
                    (100090, 623330, 218)
              else
                if i < 202 then
                  (100090, 969810, 218)
                else
                  if i < 203 then
                    (100090, 1316290, 218)
                  else
                    (100090, 1662790, 218)
            else
              if i < 207 then
                if i < 205 then
                  (120090, 1996010, 228)
                else
                  if i < 206 then
                    (200110, -1628760, 228)
                  else
                    (200110, -1282280, 228)
              else
                if i < 208 then
                  (200110, -935810, 228)
                else
                  if i < 209 then
                    (200110, -589330, 228)
                  else
                    (200110, -242860, 228)
        else
          if i < 221 then
            if i < 215 then
              if i < 212 then
                if i < 211 then
                  (200110, 103620, 228)
                else
                  (200110, 450100, 228)
              else
                if i < 213 then
                  (200110, 796570, 228)
                else
                  if i < 214 then
                    (200110, 1143050, 228)
                  else
                    (200110, 1489520, 228)
            else
              if i < 218 then
                if i < 216 then
                  (203710, -1983320, 238)
                else
                  if i < 217 then
                    (266770, 1860000, 240)
                  else
                    (296790, -1803880, 240)
              else
                if i < 219 then
                  (300130, -1455520, 241)
                else
                  if i < 220 then
                    (300130, -1109040, 241)
                  else
                    (300130, -762570, 241)
          else
            if i < 227 then
              if i < 224 then
                if i < 222 then
                  (300130, -416090, 241)
                else
                  if i < 223 then
                    (300130, -69620, 241)
                  else
                    (300130, 276860, 241)
              else
                if i < 225 then
                  (300130, 623330, 241)
                else
                  if i < 226 then
                    (300130, 969810, 241)
                  else
                    (300130, 1316290, 241)
            else
              if i < 230 then
                if i < 228 then
                  (300130, 1662760, 241)
                else
                  if i < 229 then
                    (400150, -1282280, 251)
                  else
                    (400150, -935810, 251)
              else
                if i < 231 then
                  (400150, -589330, 251)
                else
                  if i < 232 then
                    (400150, -242860, 251)
                  else
                    (400150, 103620, 251)
      else
        if i < 256 then
          if i < 244 then
            if i < 238 then
              if i < 235 then
                if i < 234 then
                  (400150, 450100, 251)
                else
                  (400150, 796570, 251)
              else
                if i < 236 then
                  (400150, 1143050, 251)
                else
                  if i < 237 then
                    (400150, 1489520, 251)
                  else
                    (400200, -1629430, 260)
            else
              if i < 241 then
                if i < 239 then
                  (430410, -1952750, 262)
                else
                  if i < 240 then
                    (445770, 1949300, 262)
                  else
                    (499200, 1683150, 263)
              else
                if i < 242 then
                  (500170, -1455520, 263)
                else
                  if i < 243 then
                    (500170, -1109040, 263)
                  else
                    (500170, -762570, 263)
          else
            if i < 250 then
              if i < 247 then
                if i < 245 then
                  (500170, -416090, 263)
                else
                  if i < 246 then
                    (500170, -69620, 263)
                  else
                    (500170, 276860, 263)
              else
                if i < 248 then
                  (500170, 623330, 263)
                else
                  if i < 249 then
                    (500170, 969810, 263)
                  else
                    (500170, 1316290, 263)
            else
              if i < 253 then
                if i < 251 then
                  (586770, -1827990, 273)
                else
                  if i < 252 then
                    (600190, -1282280, 273)
                  else
                    (600190, -935810, 273)
              else
                if i < 254 then
                  (600190, -589330, 273)
                else
                  if i < 255 then
                    (600190, -242860, 273)
                  else
                    (600190, 103620, 273)
        else
          if i < 268 then
            if i < 262 then
              if i < 259 then
                if i < 257 then
                  (600190, 450100, 273)
                else
                  if i < 258 then
                    (600190, 796570, 273)
                  else
                    (600190, 1143050, 273)
              else
                if i < 260 then
                  (600190, 1489520, 273)
                else
                  if i < 261 then
                    (600730, -1628440, 282)
                  else
                    (617390, 1846540, 284)
            else
              if i < 265 then
                if i < 263 then
                  (698550, 1663700, 284)
                else
                  if i < 264 then
                    (700210, -1109040, 284)
                  else
                    (700210, -762570, 284)
              else
                if i < 266 then
                  (700210, -416090, 284)
                else
                  if i < 267 then
                    (700210, -69620, 284)
                  else
                    (700210, 276860, 284)
          else
            if i < 274 then
              if i < 271 then
                if i < 269 then
                  (700210, 623330, 284)
                else
                  if i < 270 then
                    (700210, 969810, 284)
                  else
                    (700210, 1316290, 284)
              else
                if i < 272 then
                  (709500, -1460570, 292)
                else
                  if i < 273 then
                    (786540, -1838430, 295)
                  else
                    (800220, -1282280, 295)
            else
              if i < 277 then
                if i < 275 then
                  (800220, -935810, 295)
                else
                  if i < 276 then
                    (800220, -589330, 295)
                  else
                    (800220, -242860, 295)
              else
                if i < 278 then
                  (800220, 103620, 295)
                else
                  if i < 279 then
                    (800220, 450100, 295)
                  else
                    (800220, 796570, 295)
    else
      if i < 327 then
        if i < 303 then
          if i < 291 then
            if i < 285 then
              if i < 282 then
                if i < 281 then
                  (800220, 1143050, 295)
                else
                  (800500, -1638710, 302)
              else
                if i < 283 then
                  (801870, 1490530, 303)
                else
                  if i < 284 then
                    (816310, 1825410, 304)
                  else
                    (900240, -1109040, 304)
            else
              if i < 288 then
                if i < 286 then
                  (900240, -762570, 304)
                else
                  if i < 287 then
                    (900240, -416090, 304)
                  else
                    (900240, -69620, 304)
              else
                if i < 289 then
                  (900240, 276860, 304)
                else
                  if i < 290 then
                    (900240, 623330, 304)
                  else
                    (900240, 969810, 304)
          else
            if i < 297 then
              if i < 294 then
                if i < 292 then
                  (900240, 1316290, 304)
                else
                  if i < 293 then
                    (911070, -1468470, 312)
                  else
                    (954070, 1680370, 315)
              else
                if i < 295 then
                  (966290, -1750650, 315)
                else
                  if i < 296 then
                    (1000260, -1282280, 315)
                  else
                    (1000260, -935810, 315)
            else
              if i < 300 then
                if i < 298 then
                  (1000260, -589330, 315)
                else
                  if i < 299 then
                    (1000260, -242860, 315)
                  else
                    (1000260, 103620, 315)
              else
                if i < 301 then
                  (1000260, 450100, 315)
                else
                  if i < 302 then
                    (1000260, 796570, 315)
                  else
                    (1000710, 1143300, 321)
        else
          if i < 315 then
            if i < 309 then
              if i < 306 then
                if i < 304 then
                  (1004750, 1486860, 321)
                else
                  if i < 305 then
                    (1100280, -1109040, 323)
                  else
                    (1100280, -762570, 323)
              else
                if i < 307 then
                  (1100280, -416090, 323)
                else
                  if i < 308 then
                    (1100280, -69620, 323)
                  else
                    (1100280, 276860, 323)
            else
              if i < 312 then
                if i < 310 then
                  (1100280, 623330, 323)
                else
                  if i < 311 then
                    (1100280, 969810, 323)
                  else
                    (1105220, 1313880, 331)
              else
                if i < 313 then
                  (1114480, -1446510, 333)
                else
                  if i < 314 then
                    (1136360, -1645350, 333)
                  else
                    (1149210, 1636400, 333)
          else
            if i < 321 then
              if i < 318 then
                if i < 316 then
                  (1200300, -935810, 333)
                else
                  if i < 317 then
                    (1200300, -589330, 333)
                  else
                    (1200300, -242860, 333)
              else
                if i < 319 then
                  (1200300, 103620, 333)
                else
                  if i < 320 then
                    (1200300, 450100, 333)
                  else
                    (1200300, 796570, 333)
            else
              if i < 324 then
                if i < 322 then
                  (1204780, 1140380, 337)
                else
                  if i < 323 then
                    (1259110, -1306560, 341)
                  else
                    (1300320, -1109040, 342)
              else
                if i < 325 then
                  (1300320, -762570, 342)
                else
                  if i < 326 then
                    (1300320, -416090, 342)
                  else
                    (1300320, -69620, 342)
      else
        if i < 350 then
          if i < 338 then
            if i < 332 then
              if i < 329 then
                if i < 328 then
                  (1300320, 276860, 342)
                else
                  (1300320, 623330, 342)
              else
                if i < 330 then
                  (1301160, -1518380, 346)
                else
                  if i < 331 then
                    (1304800, 967140, 346)
                  else
                    (1305250, 1313360, 347)
            else
              if i < 335 then
                if i < 333 then
                  (1306960, 1513390, 348)
                else
                  if i < 334 then
                    (1400340, -589330, 349)
                  else
                    (1400340, -242860, 349)
              else
                if i < 336 then
                  (1400340, 103620, 349)
                else
                  if i < 337 then
                    (1400340, 450100, 349)
                  else
                    (1405270, 1140120, 352)
          else
            if i < 344 then
              if i < 341 then
                if i < 339 then
                  (1428700, 810100, 352)
                else
                  if i < 340 then
                    (1446350, -1380780, 355)
                  else
                    (1449130, -975320, 355)
              else
                if i < 342 then
                  (1485530, -1184620, 357)
                else
                  if i < 343 then
                    (1500360, -762570, 358)
                  else
                    (1500360, -416090, 358)
            else
              if i < 347 then
                if i < 345 then
                  (1500360, 623330, 358)
                else
                  if i < 346 then
                    (1500500, 276770, 359)
                  else
                    (1505030, -72400, 359)
              else
                if i < 348 then
                  (1505270, 1316300, 359)
                else
                  if i < 349 then
                    (1531390, 984850, 360)
                  else
                    (1600380, 103450, 364)
        else
          if i < 362 then
            if i < 356 then
              if i < 353 then
                if i < 351 then
                  (1600380, 450100, 364)
                else
                  if i < 352 then
                    (1605050, -245640, 365)
                  else
                    (1628740, 810100, 366)
              else
                if i < 354 then
                  (1629250, 1159320, 367)
                else
                  if i < 355 then
                    (1641300, -904520, 367)
                  else
                    (1668050, -1102760, 367)
            else
              if i < 359 then
                if i < 357 then
                  (1682240, -679310, 368)
                else
                  if i < 358 then
                    (1690100, -479430, 368)
                  else
                    (1700390, 623330, 368)
              else
                if i < 360 then
                  (1712800, 268910, 369)
                else
                  if i < 361 then
                    (1736770, 990040, 369)
                  else
                    (1750370, -105020, 371)
          else
            if i < 368 then
              if i < 365 then
                if i < 363 then
                  (1794800, -308980, 374)
                else
                  if i < 364 then
                    (1799880, 88820, 374)
                  else
                    (1800410, 448740, 374)
              else
                if i < 366 then
                  (1823190, -821260, 374)
                else
                  if i < 367 then
                    (1828770, 808740, 374)
                  else
                    (1875650, -628220, 374)
            else
              if i < 371 then
                if i < 369 then
                  (1900430, 621980, 374)
                else
                  if i < 370 then
                    (1944370, -49510, 374)
                  else
                    (1950040, -442530, 374)
              else
                if i < 372 then
                  (1970030, 342710, 374)
                else
                  if i < 373 then
                    (1984500, -245480, 374)
                  else
                    (1994420, 144170, 374)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem pack21 : ∃ c : Fin 374 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ ≤ (21 : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let x (i : ℕ) : ℤ := (grid21 i).1
  let y (i : ℕ) : ℤ := (grid21 i).2.1
  let cut (i : ℕ) : ℕ := (grid21 i).2.2
  have sorted : Monotone (fun i : Fin 374 => x i.val) :=
    Fin.monotone_iff_le_succ.mpr (by decide +kernel)
  have cutoff : ∀ i : Fin 374, i.val < cut i.val ∧ cut i.val ≤ 374 := by decide +kernel
  have farCheck : ∀ i : Fin 374,
      (decide (374 ≤ cut i.val) || decide (2 * 100000 ≤ x (cut i.val) - x i.val)) = true := by
    decide +kernel
  have far : ∀ i : Fin 374, cut i.val < 374 → 2 * 100000 ≤ x (cut i.val) - x i.val := by
    intro i hi
    rcases Bool.or_eq_true_iff.mp (farCheck i) with beyond | clear
    · exact (not_le_of_gt hi (of_decide_eq_true beyond)).elim
    · exact of_decide_eq_true clear
  have nearCheck : ∀ i : Fin 374, ((List.range' (i.val + 1) (cut i.val - (i.val+1))).all fun j =>
      decide (4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2)) = true := by
    decide +kernel
  have near : ∀ i : Fin 374, ∀ j ∈ List.range' (i.val + 1) (cut i.val - (i.val + 1)),
      4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2 := by
    intro i j hj
    exact of_decide_eq_true (List.all_eq_true.mp (nearCheck i) j hj)
  exact packingOfFineGrid 21 374 (fun i => x i.val) (fun i => y i.val) (by decide)
    (by decide +kernel) (sepGrid 374 x y cut sorted cutoff far near)


private def grid22 (i : ℕ) : ℤ × ℤ × ℕ :=
  if i < 206 then
    if i < 103 then
      if i < 51 then
        if i < 25 then
          if i < 12 then
            if i < 6 then
              if i < 3 then
                if i < 1 then
                  (-2095810, -93110, 12)
                else
                  if i < 2 then
                    (-2095140, 107090, 12)
                  else
                    (-2077390, -292470, 12)
              else
                if i < 4 then
                  (-2075390, 306310, 12)
                else
                  if i < 5 then
                    (-1993970, -652030, 19)
                  else
                    (-1988720, 667890, 19)
            else
              if i < 9 then
                if i < 7 then
                  (-1960100, -454720, 19)
                else
                  if i < 8 then
                    (-1959810, 469780, 19)
                  else
                    (-1917480, -851090, 20)
              else
                if i < 10 then
                  (-1912630, -173910, 20)
                else
                  if i < 11 then
                    (-1912110, 188210, 21)
                  else
                    (-1896610, 896620, 24)
          else
            if i < 18 then
              if i < 15 then
                if i < 13 then
                  (-1826940, 7020, 27)
                else
                  if i < 14 then
                    (-1824830, -1030820, 27)
                  else
                    (-1797680, 1081390, 28)
              else
                if i < 16 then
                  (-1797600, -337770, 28)
                else
                  if i < 17 then
                    (-1797600, 352430, 28)
                  else
                    (-1797550, -690780, 28)
            else
              if i < 21 then
                if i < 19 then
                  (-1796350, 723340, 33)
                else
                  if i < 20 then
                    (-1718060, 538730, 35)
                  else
                    (-1712430, 171250, 35)
              else
                if i < 23 then
                  if i < 22 then
                    (-1711910, -156830, 35)
                  else
                    (-1699060, -512180, 35)
                else
                  if i < 24 then
                    (-1697450, -864160, 36)
                  else
                    (-1696410, 896810, 42)
        else
          if i < 38 then
            if i < 31 then
              if i < 28 then
                if i < 26 then
                  (-1695310, -1235720, 42)
                else
                  if i < 27 then
                    (-1685280, 1249370, 43)
                  else
                    (-1621780, -1049510, 44)
              else
                if i < 29 then
                  (-1597400, -686130, 44)
                else
                  if i < 30 then
                    (-1597400, -339370, 44)
                  else
                    (-1597400, 7390, 44)
            else
              if i < 34 then
                if i < 32 then
                  (-1597400, 354150, 44)
                else
                  if i < 33 then
                    (-1597400, 700910, 44)
                  else
                    (-1596140, 1070100, 51)
              else
                if i < 36 then
                  if i < 35 then
                    (-1568180, -1393520, 52)
                  else
                    (-1497470, 874390, 54)
                else
                  if i < 37 then
                    (-1497300, -859510, 54)
                  else
                    (-1497300, -512750, 54)
          else
            if i < 44 then
              if i < 41 then
                if i < 39 then
                  (-1497300, -165990, 54)
                else
                  if i < 40 then
                    (-1497300, 180770, 54)
                  else
                    (-1497300, 527530, 54)
              else
                if i < 42 then
                  (-1497280, -1206290, 54)
                else
                  if i < 43 then
                    (-1487770, 1282100, 63)
                  else
                    (-1484560, 1482280, 63)
            else
              if i < 47 then
                if i < 45 then
                  (-1397200, -1032890, 63)
                else
                  if i < 46 then
                    (-1397200, -686130, 63)
                  else
                    (-1397200, -339370, 63)
              else
                if i < 49 then
                  if i < 48 then
                    (-1397200, 7390, 63)
                  else
                    (-1397200, 354150, 63)
                else
                  if i < 50 then
                    (-1397200, 700910, 63)
                  else
                    (-1397200, 1047680, 63)
      else
        if i < 77 then
          if i < 64 then
            if i < 57 then
              if i < 54 then
                if i < 52 then
                  (-1379150, -1459470, 71)
                else
                  if i < 53 then
                    (-1325810, 1625820, 74)
                  else
                    (-1302620, -1644460, 75)
              else
                if i < 55 then
                  (-1297100, -859510, 75)
                else
                  if i < 56 then
                    (-1297100, -512750, 75)
                  else
                    (-1297100, -165990, 75)
            else
              if i < 60 then
                if i < 58 then
                  (-1297100, 180770, 75)
                else
                  if i < 59 then
                    (-1297100, 527530, 75)
                  else
                    (-1297100, 874290, 75)
              else
                if i < 62 then
                  if i < 61 then
                    (-1297100, 1221060, 75)
                  else
                    (-1297090, -1208510, 75)
                else
                  if i < 63 then
                    (-1293890, 1421230, 83)
                  else
                    (-1197000, -1032890, 83)
          else
            if i < 70 then
              if i < 67 then
                if i < 65 then
                  (-1197000, -686130, 83)
                else
                  if i < 66 then
                    (-1197000, -339370, 83)
                  else
                    (-1197000, 7390, 83)
              else
                if i < 68 then
                  (-1197000, 354150, 83)
                else
                  if i < 69 then
                    (-1197000, 700910, 83)
                  else
                    (-1197000, 1047680, 83)
            else
              if i < 73 then
                if i < 71 then
                  (-1195060, -1380760, 92)
                else
                  if i < 72 then
                    (-1163100, 1745930, 94)
                  else
                    (-1139930, -1761140, 95)
              else
                if i < 75 then
                  if i < 74 then
                    (-1138330, 1547260, 95)
                  else
                    (-1111970, -1562900, 96)
                else
                  if i < 76 then
                    (-1096900, -1206280, 96)
                  else
                    (-1096900, -859510, 96)
        else
          if i < 90 then
            if i < 83 then
              if i < 80 then
                if i < 78 then
                  (-1096900, -512750, 96)
                else
                  if i < 79 then
                    (-1096900, -165990, 96)
                  else
                    (-1096900, 180770, 96)
              else
                if i < 81 then
                  (-1096900, 527530, 96)
                else
                  if i < 82 then
                    (-1096900, 874290, 96)
                  else
                    (-1096900, 1221060, 96)
            else
              if i < 86 then
                if i < 84 then
                  (-996800, -1032890, 107)
                else
                  if i < 85 then
                    (-996800, -686130, 107)
                  else
                    (-996800, -339370, 107)
              else
                if i < 88 then
                  if i < 87 then
                    (-996800, 7390, 107)
                  else
                    (-996800, 354150, 107)
                else
                  if i < 89 then
                    (-996800, 700910, 107)
                  else
                    (-996800, 1047680, 107)
          else
            if i < 96 then
              if i < 93 then
                if i < 91 then
                  (-996800, 1394440, 107)
                else
                  if i < 92 then
                    (-995770, -1399870, 116)
                  else
                    (-991380, 1848850, 116)
              else
                if i < 94 then
                  (-966860, -1861790, 117)
                else
                  if i < 95 then
                    (-942120, 1587030, 117)
                  else
                    (-912680, -1582040, 118)
            else
              if i < 99 then
                if i < 97 then
                  (-896690, -1206280, 118)
                else
                  if i < 98 then
                    (-896690, -859510, 118)
                  else
                    (-896690, -512750, 118)
              else
                if i < 101 then
                  if i < 100 then
                    (-896690, -165990, 118)
                  else
                    (-896690, 180770, 118)
                else
                  if i < 102 then
                    (-896690, 527530, 118)
                  else
                    (-896690, 874290, 118)
    else
      if i < 154 then
        if i < 128 then
          if i < 115 then
            if i < 109 then
              if i < 106 then
                if i < 104 then
                  (-896690, 1221060, 118)
                else
                  if i < 105 then
                    (-810630, 1934930, 127)
                  else
                    (-807000, 1734760, 128)
              else
                if i < 107 then
                  (-797290, -1745650, 129)
                else
                  if i < 108 then
                    (-796590, -1379660, 129)
                  else
                    (-796590, -1032890, 129)
            else
              if i < 112 then
                if i < 110 then
                  (-796590, -686130, 129)
                else
                  if i < 111 then
                    (-796590, -339370, 129)
                  else
                    (-796590, 7390, 129)
              else
                if i < 113 then
                  (-796590, 354150, 129)
                else
                  if i < 114 then
                    (-796590, 700910, 129)
                  else
                    (-796590, 1047680, 129)
          else
            if i < 121 then
              if i < 118 then
                if i < 116 then
                  (-796590, 1394440, 129)
                else
                  if i < 117 then
                    (-784990, -1945470, 140)
                  else
                    (-713500, -1561800, 140)
              else
                if i < 119 then
                  (-696490, -1206280, 140)
                else
                  if i < 120 then
                    (-696490, -859510, 140)
                  else
                    (-696490, -512750, 140)
            else
              if i < 124 then
                if i < 122 then
                  (-696490, -165990, 140)
                else
                  if i < 123 then
                    (-696490, 180770, 140)
                  else
                    (-696490, 527530, 140)
              else
                if i < 126 then
                  if i < 125 then
                    (-696490, 874290, 140)
                  else
                    (-696490, 1221060, 140)
                else
                  if i < 127 then
                    (-696490, 1567820, 140)
                  else
                    (-610520, 1940900, 152)
        else
          if i < 141 then
            if i < 134 then
              if i < 131 then
                if i < 129 then
                  (-598120, -1725410, 152)
                else
                  if i < 130 then
                    (-596390, -1379660, 152)
                  else
                    (-596390, -1032890, 152)
              else
                if i < 132 then
                  (-596390, -686130, 152)
                else
                  if i < 133 then
                    (-596390, -339370, 152)
                  else
                    (-596390, 7390, 152)
            else
              if i < 137 then
                if i < 135 then
                  (-596390, 354150, 152)
                else
                  if i < 136 then
                    (-596390, 700910, 152)
                  else
                    (-596390, 1047680, 152)
              else
                if i < 139 then
                  if i < 138 then
                    (-596390, 1394440, 152)
                  else
                    (-596390, 1741200, 152)
                else
                  if i < 140 then
                    (-585810, -1925230, 163)
                  else
                    (-496290, -1553040, 164)
          else
            if i < 147 then
              if i < 144 then
                if i < 142 then
                  (-496290, -1206280, 164)
                else
                  if i < 143 then
                    (-496290, -859510, 164)
                  else
                    (-496290, -512750, 164)
              else
                if i < 145 then
                  (-496290, -165990, 164)
                else
                  if i < 146 then
                    (-496290, 180770, 164)
                  else
                    (-496290, 527530, 164)
            else
              if i < 150 then
                if i < 148 then
                  (-496290, 874290, 164)
                else
                  if i < 149 then
                    (-496290, 1221060, 164)
                  else
                    (-496290, 1567820, 164)
              else
                if i < 152 then
                  if i < 151 then
                    (-443020, 2050560, 175)
                  else
                    (-431660, -2052980, 175)
                else
                  if i < 153 then
                    (-396190, -1726420, 177)
                  else
                    (-396190, -1379660, 177)
      else
        if i < 180 then
          if i < 167 then
            if i < 160 then
              if i < 157 then
                if i < 155 then
                  (-396190, -1032890, 177)
                else
                  if i < 156 then
                    (-396190, -686130, 177)
                  else
                    (-396190, -339370, 177)
              else
                if i < 158 then
                  (-396190, 7390, 177)
                else
                  if i < 159 then
                    (-396190, 354150, 177)
                  else
                    (-396190, 700910, 177)
            else
              if i < 163 then
                if i < 161 then
                  (-396190, 1047680, 177)
                else
                  if i < 162 then
                    (-396190, 1394440, 177)
                  else
                    (-396190, 1741210, 177)
              else
                if i < 165 then
                  if i < 164 then
                    (-300110, -1902060, 189)
                  else
                    (-296080, -1553040, 189)
                else
                  if i < 166 then
                    (-296080, -1206280, 189)
                  else
                    (-296080, -859510, 189)
          else
            if i < 173 then
              if i < 170 then
                if i < 168 then
                  (-296080, -512750, 189)
                else
                  if i < 169 then
                    (-296080, -165990, 189)
                  else
                    (-296080, 180770, 189)
              else
                if i < 171 then
                  (-296080, 527530, 189)
                else
                  if i < 172 then
                    (-296080, 874290, 189)
                  else
                    (-296080, 1221060, 189)
            else
              if i < 176 then
                if i < 174 then
                  (-296080, 1567820, 189)
                else
                  if i < 175 then
                    (-296080, 1914580, 189)
                  else
                    (-221430, -2086150, 200)
              else
                if i < 178 then
                  if i < 177 then
                    (-197070, 2088600, 200)
                  else
                    (-195980, -1726420, 201)
                else
                  if i < 179 then
                    (-195980, -1379660, 201)
                  else
                    (-195980, -1032890, 201)
        else
          if i < 193 then
            if i < 186 then
              if i < 183 then
                if i < 181 then
                  (-195980, -686130, 201)
                else
                  if i < 182 then
                    (-195980, -339370, 201)
                  else
                    (-195980, 7390, 201)
              else
                if i < 184 then
                  (-195980, 354150, 201)
                else
                  if i < 185 then
                    (-195980, 700910, 201)
                  else
                    (-195980, 1047680, 201)
            else
              if i < 189 then
                if i < 187 then
                  (-195980, 1394440, 201)
                else
                  if i < 188 then
                    (-195980, 1741200, 201)
                  else
                    (-101340, -1925960, 214)
              else
                if i < 191 then
                  if i < 190 then
                    (-95880, -1553040, 214)
                  else
                    (-95880, -1206280, 214)
                else
                  if i < 192 then
                    (-95880, -859510, 214)
                  else
                    (-95880, -512750, 214)
          else
            if i < 199 then
              if i < 196 then
                if i < 194 then
                  (-95880, -165990, 214)
                else
                  if i < 195 then
                    (-95880, 180770, 214)
                  else
                    (-95880, 527530, 214)
              else
                if i < 197 then
                  (-95880, 874290, 214)
                else
                  if i < 198 then
                    (-95880, 1221060, 214)
                  else
                    (-95880, 1567820, 214)
            else
              if i < 202 then
                if i < 200 then
                  (-95880, 1915850, 214)
                else
                  if i < 201 then
                    (2940, 2097870, 225)
                  else
                    (4220, -1726420, 225)
              else
                if i < 204 then
                  if i < 203 then
                    (4220, -1379660, 225)
                  else
                    (4220, -1032890, 225)
                else
                  if i < 205 then
                    (4220, -686130, 225)
                  else
                    (4220, -339370, 225)
  else
    if i < 309 then
      if i < 257 then
        if i < 231 then
          if i < 218 then
            if i < 212 then
              if i < 209 then
                if i < 207 then
                  (4220, 7390, 225)
                else
                  if i < 208 then
                    (4220, 354150, 225)
                  else
                    (4220, 700910, 225)
              else
                if i < 210 then
                  (4220, 1047680, 225)
                else
                  if i < 211 then
                    (4220, 1394440, 225)
                  else
                    (4220, 1741200, 225)
            else
              if i < 215 then
                if i < 213 then
                  (6470, -2096720, 237)
                else
                  if i < 214 then
                    (97600, -1903510, 238)
                  else
                    (104320, -1553040, 239)
              else
                if i < 216 then
                  (104320, -1206280, 239)
                else
                  if i < 217 then
                    (104320, -859510, 239)
                  else
                    (104320, -512750, 239)
          else
            if i < 224 then
              if i < 221 then
                if i < 219 then
                  (104320, -165990, 239)
                else
                  if i < 220 then
                    (104320, 180770, 239)
                  else
                    (104320, 527530, 239)
              else
                if i < 222 then
                  (104320, 874290, 239)
                else
                  if i < 223 then
                    (104320, 1221060, 239)
                  else
                    (104320, 1567820, 239)
            else
              if i < 227 then
                if i < 225 then
                  (104320, 1914580, 239)
                else
                  if i < 226 then
                    (204420, -1726420, 250)
                  else
                    (204420, -1379660, 250)
              else
                if i < 229 then
                  if i < 228 then
                    (204420, -1032890, 250)
                  else
                    (204420, -686130, 250)
                else
                  if i < 230 then
                    (204420, -339370, 250)
                  else
                    (204420, 7390, 250)
        else
          if i < 244 then
            if i < 237 then
              if i < 234 then
                if i < 232 then
                  (204420, 354150, 250)
                else
                  if i < 233 then
                    (204420, 700910, 250)
                  else
                    (204420, 1047680, 250)
              else
                if i < 235 then
                  (204420, 1394440, 250)
                else
                  if i < 236 then
                    (204430, 1741200, 250)
                  else
                    (204570, 2087870, 250)
            else
              if i < 240 then
                if i < 238 then
                  (211320, -2085070, 261)
                else
                  if i < 239 then
                    (297800, -1903510, 263)
                  else
                    (304520, -1553040, 263)
              else
                if i < 242 then
                  if i < 241 then
                    (304520, -1206280, 263)
                  else
                    (304520, -859510, 263)
                else
                  if i < 243 then
                    (304520, -512750, 263)
                  else
                    (304520, -165990, 263)
          else
            if i < 250 then
              if i < 247 then
                if i < 245 then
                  (304520, 180770, 263)
                else
                  if i < 246 then
                    (304520, 527530, 263)
                  else
                    (304520, 874290, 263)
              else
                if i < 248 then
                  (304520, 1221060, 263)
                else
                  if i < 249 then
                    (304520, 1567820, 263)
                  else
                    (309260, 1917220, 273)
            else
              if i < 253 then
                if i < 251 then
                  (404630, -1726420, 275)
                else
                  if i < 252 then
                    (404630, -1379660, 275)
                  else
                    (404630, -1032890, 275)
              else
                if i < 255 then
                  if i < 254 then
                    (404630, -686130, 275)
                  else
                    (404630, -339370, 275)
                else
                  if i < 256 then
                    (404630, 7390, 275)
                  else
                    (404630, 354150, 275)
      else
        if i < 283 then
          if i < 270 then
            if i < 263 then
              if i < 260 then
                if i < 258 then
                  (404630, 700910, 275)
                else
                  if i < 259 then
                    (404630, 1047680, 275)
                  else
                    (404630, 1394440, 275)
              else
                if i < 261 then
                  (404630, 1741200, 275)
                else
                  if i < 262 then
                    (430780, -2053170, 285)
                  else
                    (462290, 2046300, 285)
            else
              if i < 266 then
                if i < 264 then
                  (504730, -1553040, 285)
                else
                  if i < 265 then
                    (504730, -1206280, 285)
                  else
                    (504730, -859510, 285)
              else
                if i < 268 then
                  if i < 267 then
                    (504730, -512750, 285)
                  else
                    (504730, -165990, 285)
                else
                  if i < 269 then
                    (504730, 180770, 285)
                  else
                    (504730, 527530, 285)
          else
            if i < 276 then
              if i < 273 then
                if i < 271 then
                  (504730, 874290, 285)
                else
                  if i < 272 then
                    (504730, 1221060, 285)
                  else
                    (505590, 1568320, 293)
              else
                if i < 274 then
                  (557660, 1870280, 297)
                else
                  if i < 275 then
                    (584280, -1924640, 298)
                  else
                    (604830, -1379660, 298)
            else
              if i < 279 then
                if i < 277 then
                  (604830, -1032890, 298)
                else
                  if i < 278 then
                    (604830, -686130, 298)
                  else
                    (604830, -339370, 298)
              else
                if i < 281 then
                  if i < 280 then
                    (604830, 7390, 298)
                  else
                    (604830, 354150, 298)
                else
                  if i < 282 then
                    (604830, 700910, 298)
                  else
                    (604830, 1047680, 298)
        else
          if i < 296 then
            if i < 289 then
              if i < 286 then
                if i < 284 then
                  (604830, 1394440, 298)
                else
                  if i < 285 then
                    (606170, -1725640, 308)
                  else
                    (704930, -1206280, 309)
              else
                if i < 287 then
                  (704930, -859510, 309)
                else
                  if i < 288 then
                    (704930, -512750, 309)
                  else
                    (704930, -165990, 309)
            else
              if i < 292 then
                if i < 290 then
                  (704930, 180770, 309)
                else
                  if i < 291 then
                    (704930, 527530, 309)
                  else
                    (704930, 874290, 309)
              else
                if i < 294 then
                  if i < 293 then
                    (704930, 1221060, 309)
                  else
                    (705800, 1568320, 317)
                else
                  if i < 295 then
                    (719830, -1560830, 319)
                  else
                    (733860, 1965330, 319)
          else
            if i < 302 then
              if i < 299 then
                if i < 297 then
                  (741680, 1765280, 319)
                else
                  if i < 298 then
                    (783330, -1946140, 320)
                  else
                    (805030, -1379660, 321)
              else
                if i < 300 then
                  (805030, -1032890, 321)
                else
                  if i < 301 then
                    (805030, -686130, 321)
                  else
                    (805030, -339370, 321)
            else
              if i < 305 then
                if i < 303 then
                  (805030, 7390, 321)
                else
                  if i < 304 then
                    (805030, 354150, 321)
                  else
                    (805030, 700910, 321)
              else
                if i < 307 then
                  if i < 306 then
                    (805030, 1047680, 321)
                  else
                    (805030, 1394440, 321)
                else
                  if i < 308 then
                    (805730, -1741660, 329)
                  else
                    (894310, 1635720, 331)
    else
      if i < 360 then
        if i < 334 then
          if i < 321 then
            if i < 315 then
              if i < 312 then
                if i < 310 then
                  (905130, -1206280, 331)
                else
                  if i < 311 then
                    (905130, -859510, 331)
                  else
                    (905130, -512750, 331)
              else
                if i < 313 then
                  (905130, -165990, 331)
                else
                  if i < 314 then
                    (905130, 180770, 331)
                  else
                    (905130, 527530, 331)
            else
              if i < 318 then
                if i < 316 then
                  (905130, 874290, 331)
                else
                  if i < 317 then
                    (905130, 1221060, 331)
                  else
                    (917860, 1886420, 339)
              else
                if i < 319 then
                  (919800, -1577130, 340)
                else
                  if i < 320 then
                    (965270, -1862610, 341)
                  else
                    (1004590, -1395770, 342)
          else
            if i < 327 then
              if i < 324 then
                if i < 322 then
                  (1005230, -1032890, 342)
                else
                  if i < 323 then
                    (1005230, -686130, 342)
                  else
                    (1005230, -339370, 342)
              else
                if i < 325 then
                  (1005230, 7390, 342)
                else
                  if i < 326 then
                    (1005230, 354150, 342)
                  else
                    (1005230, 700910, 342)
            else
              if i < 330 then
                if i < 328 then
                  (1005230, 1047680, 342)
                else
                  if i < 329 then
                    (1005230, 1394440, 342)
                  else
                    (1085910, 1577670, 351)
              else
                if i < 332 then
                  if i < 331 then
                    (1093500, 1790340, 351)
                  else
                    (1105340, -1206280, 352)
                else
                  if i < 333 then
                    (1105340, -859510, 352)
                  else
                    (1105340, -512750, 352)
        else
          if i < 347 then
            if i < 340 then
              if i < 337 then
                if i < 335 then
                  (1105340, -165990, 352)
                else
                  if i < 336 then
                    (1105340, 180770, 352)
                  else
                    (1105340, 527530, 352)
              else
                if i < 338 then
                  (1105340, 874290, 352)
                else
                  if i < 339 then
                    (1105340, 1221060, 352)
                  else
                    (1119410, -1561730, 360)
            else
              if i < 343 then
                if i < 341 then
                  (1138420, -1762120, 360)
                else
                  if i < 342 then
                    (1204190, -1380370, 362)
                  else
                    (1205400, 1398430, 362)
              else
                if i < 345 then
                  if i < 344 then
                    (1205440, -1032890, 362)
                  else
                    (1205440, -686130, 362)
                else
                  if i < 346 then
                    (1205440, -339370, 362)
                  else
                    (1205440, 7390, 362)
          else
            if i < 353 then
              if i < 350 then
                if i < 348 then
                  (1205440, 354150, 362)
                else
                  if i < 349 then
                    (1205440, 700910, 362)
                  else
                    (1205440, 1047680, 362)
              else
                if i < 351 then
                  (1259180, 1677950, 369)
                else
                  if i < 352 then
                    (1301210, -1645580, 369)
                  else
                    (1305500, 1225050, 369)
            else
              if i < 356 then
                if i < 354 then
                  (1305540, -1206280, 369)
                else
                  if i < 355 then
                    (1305540, -859510, 369)
                  else
                    (1305540, -512750, 369)
              else
                if i < 358 then
                  if i < 357 then
                    (1305540, -165990, 369)
                  else
                    (1305540, 180770, 369)
                else
                  if i < 359 then
                    (1305540, 527530, 369)
                  else
                    (1305540, 874290, 369)
      else
        if i < 386 then
          if i < 373 then
            if i < 366 then
              if i < 363 then
                if i < 361 then
                  (1370550, 1511590, 378)
                else
                  if i < 362 then
                    (1385990, -1464210, 379)
                  else
                    (1405640, -1032890, 379)
              else
                if i < 364 then
                  (1405640, -339370, 379)
                else
                  if i < 365 then
                    (1405640, 7390, 379)
                  else
                    (1405640, 354150, 379)
            else
              if i < 369 then
                if i < 367 then
                  (1405640, 700910, 379)
                else
                  if i < 368 then
                    (1405640, 1047680, 379)
                  else
                    (1405670, -686120, 379)
              else
                if i < 371 then
                  if i < 370 then
                    (1505660, 1221100, 386)
                  else
                    (1505740, -859510, 386)
                else
                  if i < 372 then
                    (1505740, 180770, 386)
                  else
                    (1505740, 527530, 386)
          else
            if i < 379 then
              if i < 376 then
                if i < 374 then
                  (1505740, 874290, 386)
                else
                  if i < 375 then
                    (1505770, -512740, 386)
                  else
                    (1507810, -164780, 390)
              else
                if i < 377 then
                  (1522510, -1195450, 390)
                else
                  if i < 378 then
                    (1547000, 1416990, 393)
                  else
                    (1571740, -1389500, 394)
            else
              if i < 382 then
                if i < 380 then
                  (1605840, -339340, 394)
                else
                  if i < 381 then
                    (1605840, 354150, 394)
                  else
                    (1605840, 700910, 394)
              else
                if i < 384 then
                  if i < 383 then
                    (1605840, 1047680, 394)
                  else
                    (1607030, -685450, 396)
                else
                  if i < 385 then
                    (1622610, -1022060, 397)
                  else
                    (1624560, -2150, 397)
        else
          if i < 399 then
            if i < 392 then
              if i < 389 then
                if i < 387 then
                  (1705870, 1221100, 402)
                else
                  if i < 388 then
                    (1705950, 180770, 402)
                  else
                    (1705950, 527530, 402)
              else
                if i < 390 then
                  (1707120, 874980, 402)
                else
                  if i < 391 then
                    (1722600, -176700, 404)
                  else
                    (1723210, -1195160, 404)
            else
              if i < 395 then
                if i < 393 then
                  (1729380, -852710, 405)
                else
                  if i < 394 then
                    (1753060, -475010, 405)
                  else
                    (1806050, 700920, 407)
              else
                if i < 397 then
                  if i < 396 then
                    (1806500, -667950, 407)
                  else
                    (1814480, 1052850, 407)
                else
                  if i < 398 then
                    (1829970, -1025800, 407)
                  else
                    (1871960, 68870, 410)
          else
            if i < 405 then
              if i < 402 then
                if i < 400 then
                  (1884500, -324000, 410)
                else
                  if i < 401 then
                    (1889290, 268320, 411)
                  else
                    (1897210, 468370, 411)
              else
                if i < 403 then
                  (1907310, 873630, 412)
                else
                  if i < 404 then
                    (1916360, -126350, 412)
                  else
                    (1927940, -827120, 412)
            else
              if i < 408 then
                if i < 406 then
                  (1997300, 641750, 412)
                else
                  if i < 407 then
                    (2002270, -626080, 412)
                  else
                    (2052840, -432360, 412)
              else
                if i < 410 then
                  if i < 409 then
                    (2058580, 161440, 412)
                  else
                    (2066490, 361490, 412)
                else
                  if i < 411 then
                    (2084700, -234710, 412)
                  else
                    (2097580, -34920, 412)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem pack22 : ∃ c : Fin 412 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ ≤ (22 : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let x (i : ℕ) : ℤ := (grid22 i).1
  let y (i : ℕ) : ℤ := (grid22 i).2.1
  let cut (i : ℕ) : ℕ := (grid22 i).2.2
  have sorted : Monotone (fun i : Fin 412 => x i.val) :=
    Fin.monotone_iff_le_succ.mpr (by decide +kernel)
  have cutoff : ∀ i : Fin 412, i.val < cut i.val ∧ cut i.val ≤ 412 := by decide +kernel
  have farCheck : ∀ i : Fin 412,
      (decide (412 ≤ cut i.val) || decide (2 * 100000 ≤ x (cut i.val) - x i.val)) = true := by
    decide +kernel
  have far : ∀ i : Fin 412, cut i.val < 412 → 2 * 100000 ≤ x (cut i.val) - x i.val := by
    intro i hi
    rcases Bool.or_eq_true_iff.mp (farCheck i) with beyond | clear
    · exact (not_le_of_gt hi (of_decide_eq_true beyond)).elim
    · exact of_decide_eq_true clear
  have nearCheck : ∀ i : Fin 412, ((List.range' (i.val + 1) (cut i.val - (i.val+1))).all fun j =>
      decide (4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2)) = true := by
    decide +kernel
  have near : ∀ i : Fin 412, ∀ j ∈ List.range' (i.val + 1) (cut i.val - (i.val + 1)),
      4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2 := by
    intro i j hj
    exact of_decide_eq_true (List.all_eq_true.mp (nearCheck i) j hj)
  exact packingOfFineGrid 22 412 (fun i => x i.val) (fun i => y i.val) (by decide)
    (by decide +kernel) (sepGrid 412 x y cut sorted cutoff far near)


private def grid23 (i : ℕ) : ℤ × ℤ × ℕ :=
  if i < 225 then
    if i < 112 then
      if i < 56 then
        if i < 28 then
          if i < 14 then
            if i < 7 then
              if i < 3 then
                if i < 1 then
                  (-2192560, -163970, 12)
                else
                  if i < 2 then
                    (-2187570, 220700, 12)
                  else
                    (-2168570, -362650, 12)
              else
                if i < 5 then
                  if i < 4 then
                    (-2158450, 418690, 13)
                  else
                    (-2134860, 27650, 16)
                else
                  if i < 6 then
                    (-2111440, 613210, 16)
                  else
                    (-2104650, -636130, 16)
            else
              if i < 10 then
                if i < 8 then
                  (-2038090, -824860, 20)
                else
                  if i < 9 then
                    (-2001600, 909830, 22)
                  else
                    (-1997770, -466940, 22)
              else
                if i < 12 then
                  if i < 11 then
                    (-1997760, -118130, 24)
                  else
                    (-1994070, 271740, 26)
                else
                  if i < 13 then
                    (-1964940, 469720, 27)
                  else
                    (-1954650, -1006750, 27)
          else
            if i < 21 then
              if i < 17 then
                if i < 15 then
                  (-1941530, 718940, 28)
                else
                  if i < 16 then
                    (-1938600, 78330, 28)
                  else
                    (-1902040, 1101970, 30)
              else
                if i < 19 then
                  if i < 18 then
                    (-1898900, -292940, 31)
                  else
                    (-1897710, -640250, 32)
                else
                  if i < 20 then
                    (-1849030, -1189660, 35)
                  else
                    (-1838070, -831270, 36)
            else
              if i < 24 then
                if i < 22 then
                  (-1801970, 923850, 39)
                else
                  if i < 23 then
                    (-1797770, 232850, 39)
                  else
                    (-1797770, 579730, 39)
              else
                if i < 26 then
                  if i < 25 then
                    (-1797650, -466940, 39)
                  else
                    (-1797650, -120320, 39)
                else
                  if i < 27 then
                    (-1789890, 1276900, 44)
                  else
                    (-1754630, -1013170, 45)
        else
          if i < 42 then
            if i < 35 then
              if i < 31 then
                if i < 29 then
                  (-1733180, -1352880, 46)
                else
                  if i < 30 then
                    (-1703540, 56290, 46)
                  else
                    (-1701910, 1097160, 47)
              else
                if i < 33 then
                  if i < 32 then
                    (-1697930, 406290, 48)
                  else
                    (-1697710, 753030, 48)
                else
                  if i < 34 then
                    (-1697590, -640250, 48)
                  else
                    (-1697590, -293630, 48)
            else
              if i < 38 then
                if i < 36 then
                  (-1638840, -1176390, 54)
                else
                  if i < 37 then
                    (-1637950, -831270, 54)
                  else
                    (-1632000, 1473350, 55)
              else
                if i < 40 then
                  if i < 39 then
                    (-1602990, -1504860, 56)
                  else
                    (-1597650, -113510, 58)
                else
                  if i < 41 then
                    (-1597650, 233110, 58)
                  else
                    (-1597650, 579730, 58)
          else
            if i < 49 then
              if i < 45 then
                if i < 43 then
                  (-1597650, 926340, 58)
                else
                  if i < 44 then
                    (-1597530, -466940, 58)
                  else
                    (-1589780, 1277740, 64)
              else
                if i < 47 then
                  if i < 46 then
                    (-1537050, -1004090, 65)
                  else
                    (-1503100, -1323430, 66)
                else
                  if i < 48 then
                    (-1498010, 1099900, 68)
                  else
                    (-1497580, -286820, 69)
            else
              if i < 52 then
                if i < 50 then
                  (-1497580, 59800, 69)
                else
                  if i < 51 then
                    (-1497580, 406420, 69)
                  else
                    (-1497580, 753040, 69)
              else
                if i < 54 then
                  if i < 53 then
                    (-1497470, -640250, 69)
                  else
                    (-1491280, 1615640, 74)
                else
                  if i < 55 then
                    (-1436740, -830930, 75)
                  else
                    (-1403040, -1496740, 75)
      else
        if i < 84 then
          if i < 70 then
            if i < 63 then
              if i < 59 then
                if i < 57 then
                  (-1401300, -1151140, 76)
                else
                  if i < 58 then
                    (-1398230, -1696800, 77)
                  else
                    (-1397530, 926340, 78)
              else
                if i < 61 then
                  if i < 60 then
                    (-1397520, -460130, 78)
                  else
                    (-1397520, -113510, 78)
                else
                  if i < 62 then
                    (-1397520, 233110, 78)
                  else
                    (-1397520, 579730, 78)
            else
              if i < 66 then
                if i < 64 then
                  (-1393330, 1315930, 84)
                else
                  if i < 65 then
                    (-1338200, 1744540, 86)
                  else
                    (-1325140, 1504070, 86)
              else
                if i < 68 then
                  if i < 67 then
                    (-1301240, -1324440, 86)
                  else
                    (-1300990, -977970, 88)
                else
                  if i < 69 then
                    (-1297890, 1099900, 88)
                  else
                    (-1297460, -633440, 90)
          else
            if i < 77 then
              if i < 73 then
                if i < 71 then
                  (-1297460, -286820, 90)
                else
                  if i < 72 then
                    (-1297460, 59800, 90)
                  else
                    (-1297460, 406420, 90)
              else
                if i < 75 then
                  if i < 74 then
                    (-1297460, 753040, 90)
                  else
                    (-1238160, -1816910, 97)
                else
                  if i < 76 then
                    (-1202590, -1498560, 97)
                  else
                    (-1200930, -1151280, 98)
            else
              if i < 80 then
                if i < 78 then
                  (-1197830, 1273210, 99)
                else
                  if i < 79 then
                    (-1197410, 926340, 100)
                  else
                    (-1197400, -806750, 100)
              else
                if i < 82 then
                  if i < 81 then
                    (-1197400, -460130, 100)
                  else
                    (-1197400, -113510, 100)
                else
                  if i < 83 then
                    (-1197400, 233110, 100)
                  else
                    (-1197400, 579730, 100)
        else
          if i < 98 then
            if i < 91 then
              if i < 87 then
                if i < 85 then
                  (-1171660, 1632490, 107)
                else
                  if i < 86 then
                    (-1158290, 1832170, 108)
                  else
                    (-1101140, -1671060, 110)
              else
                if i < 89 then
                  if i < 88 then
                    (-1101120, -1324730, 110)
                  else
                    (-1097770, 1099900, 110)
                else
                  if i < 90 then
                    (-1097770, 1446520, 110)
                  else
                    (-1097340, -980060, 112)
            else
              if i < 94 then
                if i < 92 then
                  (-1097340, -633440, 112)
                else
                  if i < 93 then
                    (-1097340, -286820, 112)
                  else
                    (-1097340, 59800, 112)
              else
                if i < 96 then
                  if i < 95 then
                    (-1097340, 406420, 112)
                  else
                    (-1097340, 753040, 112)
                else
                  if i < 97 then
                    (-1043340, -1862650, 120)
                  else
                    (-1001960, 1957110, 121)
          else
            if i < 105 then
              if i < 101 then
                if i < 99 then
                  (-1000810, -1497900, 121)
                else
                  if i < 100 then
                    (-997710, 1273210, 122)
                  else
                    (-997310, -1153380, 123)
              else
                if i < 103 then
                  if i < 102 then
                    (-997280, -806750, 123)
                  else
                    (-997280, -460130, 123)
                else
                  if i < 104 then
                    (-997280, -113510, 123)
                  else
                    (-997280, 233110, 123)
            else
              if i < 108 then
                if i < 106 then
                  (-997280, 579730, 123)
                else
                  if i < 107 then
                    (-997280, 926340, 123)
                  else
                    (-971300, 1633240, 130)
              else
                if i < 110 then
                  if i < 109 then
                    (-902570, -2004890, 133)
                  else
                    (-902010, -1718550, 133)
                else
                  if i < 111 then
                    (-897650, 1099900, 133)
                  else
                    (-897650, 1446920, 133)
    else
      if i < 168 then
        if i < 140 then
          if i < 126 then
            if i < 119 then
              if i < 115 then
                if i < 113 then
                  (-897220, -1326680, 135)
                else
                  if i < 114 then
                    (-897220, -980060, 135)
                  else
                    (-897220, -633440, 135)
              else
                if i < 117 then
                  if i < 116 then
                    (-897220, -286820, 135)
                  else
                    (-897220, 59800, 135)
                else
                  if i < 118 then
                    (-897220, 406420, 135)
                  else
                    (-897220, 753040, 135)
            else
              if i < 122 then
                if i < 120 then
                  (-870340, 1806360, 143)
                else
                  if i < 121 then
                    (-819860, 2040100, 145)
                  else
                    (-800730, -1502000, 145)
              else
                if i < 124 then
                  if i < 123 then
                    (-797590, 1273210, 145)
                  else
                    (-797160, -1153370, 146)
                else
                  if i < 125 then
                    (-797160, -806750, 146)
                  else
                    (-797160, -460130, 146)
          else
            if i < 133 then
              if i < 129 then
                if i < 127 then
                  (-797160, -113510, 146)
                else
                  if i < 128 then
                    (-797160, 233110, 146)
                  else
                    (-797160, 579730, 146)
              else
                if i < 131 then
                  if i < 130 then
                    (-797160, 926340, 146)
                  else
                    (-770880, 1632710, 155)
                else
                  if i < 132 then
                    (-761790, -1862650, 156)
                  else
                    (-716530, -2078650, 157)
            else
              if i < 136 then
                if i < 134 then
                  (-697530, 1099900, 157)
                else
                  if i < 135 then
                    (-697530, 1446520, 157)
                  else
                    (-697190, -1673250, 159)
              else
                if i < 138 then
                  if i < 137 then
                    (-697100, -1326680, 159)
                  else
                    (-697100, -980060, 159)
                else
                  if i < 139 then
                    (-697100, -633440, 159)
                  else
                    (-697100, -286820, 159)
        else
          if i < 154 then
            if i < 147 then
              if i < 143 then
                if i < 141 then
                  (-697100, 59800, 159)
                else
                  if i < 142 then
                    (-697100, 406420, 159)
                  else
                    (-697100, 753040, 159)
              else
                if i < 145 then
                  if i < 144 then
                    (-670220, 1806360, 168)
                  else
                    (-623610, 2000970, 169)
                else
                  if i < 146 then
                    (-597470, 1273210, 169)
                  else
                    (-597040, -1499980, 170)
            else
              if i < 150 then
                if i < 148 then
                  (-597040, -1153370, 170)
                else
                  if i < 149 then
                    (-597040, -806750, 170)
                  else
                    (-597040, -460130, 170)
              else
                if i < 152 then
                  if i < 151 then
                    (-597040, -113510, 170)
                  else
                    (-597040, 233110, 170)
                else
                  if i < 153 then
                    (-597040, 579730, 170)
                  else
                    (-597040, 926340, 170)
          else
            if i < 161 then
              if i < 157 then
                if i < 155 then
                  (-575760, -1936410, 179)
                else
                  if i < 156 then
                    (-570760, 1632710, 179)
                  else
                    (-524570, -2135190, 182)
              else
                if i < 159 then
                  if i < 158 then
                    (-497410, 1099900, 182)
                  else
                    (-497410, 1446520, 182)
                else
                  if i < 160 then
                    (-497070, -1673340, 184)
                  else
                    (-496980, -1326680, 184)
            else
              if i < 164 then
                if i < 162 then
                  (-496980, -980060, 184)
                else
                  if i < 163 then
                    (-496980, -633440, 184)
                  else
                    (-496980, -286820, 184)
              else
                if i < 166 then
                  if i < 165 then
                    (-496980, 59800, 184)
                  else
                    (-496980, 406420, 184)
                else
                  if i < 167 then
                    (-496980, 753040, 184)
                  else
                    (-484330, 2144670, 193)
      else
        if i < 196 then
          if i < 182 then
            if i < 175 then
              if i < 171 then
                if i < 169 then
                  (-470100, 1806360, 193)
                else
                  if i < 170 then
                    (-397350, 1273210, 195)
                  else
                    (-396920, -1846600, 196)
              else
                if i < 173 then
                  if i < 172 then
                    (-396920, -1499980, 196)
                  else
                    (-396920, -1153370, 196)
                else
                  if i < 174 then
                    (-396920, -806750, 196)
                  else
                    (-396920, -460130, 196)
            else
              if i < 178 then
                if i < 176 then
                  (-396920, -113510, 196)
                else
                  if i < 177 then
                    (-396920, 233110, 196)
                  else
                    (-396920, 579730, 196)
              else
                if i < 180 then
                  if i < 179 then
                    (-396920, 926340, 196)
                  else
                    (-370640, 1632710, 206)
                else
                  if i < 181 then
                    (-370610, 1980000, 206)
                  else
                    (-348160, -2040690, 207)
          else
            if i < 189 then
              if i < 185 then
                if i < 183 then
                  (-297290, 1099900, 208)
                else
                  if i < 184 then
                    (-297290, 1446520, 208)
                  else
                    (-296860, -1673290, 210)
              else
                if i < 187 then
                  if i < 186 then
                    (-296860, -1326680, 210)
                  else
                    (-296860, -980060, 210)
                else
                  if i < 188 then
                    (-296860, -633440, 210)
                  else
                    (-296860, -286820, 210)
            else
              if i < 192 then
                if i < 190 then
                  (-296860, 59800, 210)
                else
                  if i < 191 then
                    (-296860, 406420, 210)
                  else
                    (-296860, 753040, 210)
              else
                if i < 194 then
                  if i < 193 then
                    (-287320, 2179830, 219)
                  else
                    (-269980, 1806360, 220)
                else
                  if i < 195 then
                    (-213070, -2188330, 220)
                  else
                    (-197230, 1273210, 220)
        else
          if i < 210 then
            if i < 203 then
              if i < 199 then
                if i < 197 then
                  (-196800, -1846600, 221)
                else
                  if i < 198 then
                    (-196800, -1499980, 221)
                  else
                    (-196800, -1153370, 221)
              else
                if i < 201 then
                  if i < 200 then
                    (-196800, -806750, 221)
                  else
                    (-196800, -460130, 221)
                else
                  if i < 202 then
                    (-196800, -113510, 221)
                  else
                    (-196800, 233110, 221)
            else
              if i < 206 then
                if i < 204 then
                  (-196800, 579730, 221)
                else
                  if i < 205 then
                    (-196800, 926340, 221)
                  else
                    (-173600, 2015150, 233)
              else
                if i < 208 then
                  if i < 207 then
                    (-170520, 1632710, 233)
                  else
                    (-101190, -2022400, 233)
                else
                  if i < 209 then
                    (-97170, 1099900, 234)
                  else
                    (-97170, 1446520, 234)
          else
            if i < 217 then
              if i < 213 then
                if i < 211 then
                  (-96740, -1673290, 235)
                else
                  if i < 212 then
                    (-96740, -1326680, 235)
                  else
                    (-96740, -980060, 235)
              else
                if i < 215 then
                  if i < 214 then
                    (-96740, -633440, 235)
                  else
                    (-96740, -286820, 235)
                else
                  if i < 216 then
                    (-96740, 59800, 235)
                  else
                    (-96740, 406420, 235)
            else
              if i < 221 then
                if i < 219 then
                  if i < 218 then
                    (-96740, 753040, 235)
                  else
                    (-87900, 2196640, 244)
                else
                  if i < 220 then
                    (-73080, 1842110, 244)
                  else
                    (2890, 1273210, 246)
              else
                if i < 223 then
                  if i < 222 then
                    (3320, -1846600, 247)
                  else
                    (3320, -1499980, 247)
                else
                  if i < 224 then
                    (3320, -1153370, 247)
                  else
                    (3320, -806750, 247)
  else
    if i < 338 then
      if i < 281 then
        if i < 253 then
          if i < 239 then
            if i < 232 then
              if i < 228 then
                if i < 226 then
                  (3320, -460130, 247)
                else
                  if i < 227 then
                    (3320, -113510, 247)
                  else
                    (3320, 233110, 247)
              else
                if i < 230 then
                  if i < 229 then
                    (3320, 579730, 247)
                  else
                    (3320, 926340, 247)
                else
                  if i < 231 then
                    (3840, -2198570, 256)
                  else
                    (26290, 2024650, 258)
            else
              if i < 235 then
                if i < 233 then
                  (26380, 1668460, 259)
                else
                  if i < 234 then
                    (98930, -2022400, 259)
                  else
                    (102950, 1099900, 259)
              else
                if i < 237 then
                  if i < 236 then
                    (103380, -1326680, 261)
                  else
                    (103380, -980060, 261)
                else
                  if i < 238 then
                    (103380, -633440, 261)
                  else
                    (103380, -286820, 261)
          else
            if i < 246 then
              if i < 242 then
                if i < 240 then
                  (103380, 59800, 261)
                else
                  if i < 241 then
                    (103380, 406420, 261)
                  else
                    (103380, 753040, 261)
              else
                if i < 244 then
                  if i < 243 then
                    (103550, -1673400, 268)
                  else
                    (103810, 1465020, 268)
                else
                  if i < 245 then
                    (127020, 1844610, 271)
                  else
                    (131740, 2194730, 271)
            else
              if i < 249 then
                if i < 247 then
                  (203010, 1273210, 272)
                else
                  if i < 248 then
                    (203440, -1846980, 273)
                  else
                    (203440, -1499980, 273)
              else
                if i < 251 then
                  if i < 250 then
                    (203440, -1153370, 273)
                  else
                    (203440, -806750, 273)
                else
                  if i < 252 then
                    (203440, -460130, 273)
                  else
                    (203440, -113510, 273)
        else
          if i < 267 then
            if i < 260 then
              if i < 256 then
                if i < 254 then
                  (203440, 233110, 273)
                else
                  if i < 255 then
                    (203440, 579730, 273)
                  else
                    (203440, 926340, 273)
              else
                if i < 258 then
                  if i < 257 then
                    (210430, -2188590, 281)
                  else
                    (222730, 1629800, 282)
                else
                  if i < 259 then
                    (226310, 2018360, 283)
                  else
                    (303070, 1099900, 285)
            else
              if i < 263 then
                if i < 261 then
                  (303070, 1446520, 285)
                else
                  if i < 262 then
                    (303500, -1326680, 287)
                  else
                    (303500, -980060, 287)
              else
                if i < 265 then
                  if i < 264 then
                    (303500, -633440, 287)
                  else
                    (303500, -286820, 287)
                else
                  if i < 266 then
                    (303500, 59800, 287)
                  else
                    (303500, 406420, 287)
          else
            if i < 274 then
              if i < 270 then
                if i < 268 then
                  (303500, 753040, 287)
                else
                  if i < 269 then
                    (305900, -1675090, 294)
                  else
                    (311130, -2015650, 295)
              else
                if i < 272 then
                  if i < 271 then
                    (322790, 1803110, 295)
                  else
                    (357590, 2169410, 297)
                else
                  if i < 273 then
                    (403130, 1273210, 297)
                  else
                    (403560, -1500410, 298)
            else
              if i < 277 then
                if i < 275 then
                  (403560, -1153370, 298)
                else
                  if i < 276 then
                    (403560, -806750, 298)
                  else
                    (403560, -460130, 298)
              else
                if i < 279 then
                  if i < 278 then
                    (403560, -113510, 298)
                  else
                    (403560, 233110, 298)
                else
                  if i < 280 then
                    (403560, 579730, 298)
                  else
                    (403560, 926340, 298)
      else
        if i < 309 then
          if i < 295 then
            if i < 288 then
              if i < 284 then
                if i < 282 then
                  (422080, 1976860, 306)
                else
                  if i < 283 then
                    (422850, 1629800, 306)
                  else
                    (444250, -1866190, 308)
              else
                if i < 286 then
                  if i < 285 then
                    (459300, -2150170, 309)
                  else
                    (503190, 1099900, 309)
                else
                  if i < 287 then
                    (503190, 1446520, 309)
                  else
                    (503620, -1327100, 311)
            else
              if i < 291 then
                if i < 289 then
                  (503620, -980060, 311)
                else
                  if i < 290 then
                    (503620, -633440, 311)
                  else
                    (503620, -286820, 311)
              else
                if i < 293 then
                  if i < 292 then
                    (503620, 59800, 311)
                  else
                    (503620, 406420, 311)
                else
                  if i < 294 then
                    (503620, 753040, 311)
                  else
                    (506020, -1675840, 318)
          else
            if i < 302 then
              if i < 298 then
                if i < 296 then
                  (522910, 1803990, 320)
                else
                  if i < 297 then
                    (553360, 2127910, 321)
                  else
                    (603250, 1273210, 321)
              else
                if i < 300 then
                  if i < 299 then
                    (603680, -1153790, 322)
                  else
                    (603680, -806750, 322)
                else
                  if i < 301 then
                    (603680, -460130, 322)
                  else
                    (603680, -113510, 322)
            else
              if i < 305 then
                if i < 303 then
                  (603680, 233110, 322)
                else
                  if i < 304 then
                    (603680, 579730, 322)
                  else
                    (603680, 926340, 322)
              else
                if i < 307 then
                  if i < 306 then
                    (604030, -1501310, 329)
                  else
                    (622970, 1629800, 330)
                else
                  if i < 308 then
                    (641560, -1899700, 333)
                  else
                    (652900, -2099500, 333)
        else
          if i < 323 then
            if i < 316 then
              if i < 312 then
                if i < 310 then
                  (703310, 1099900, 333)
                else
                  if i < 311 then
                    (703310, 1446520, 333)
                  else
                    (703740, -1327800, 335)
              else
                if i < 314 then
                  if i < 313 then
                    (703740, -980480, 335)
                  else
                    (703740, -633440, 335)
                else
                  if i < 315 then
                    (703740, -286820, 335)
                  else
                    (703740, 59800, 335)
            else
              if i < 319 then
                if i < 317 then
                  (703740, 406420, 335)
                else
                  if i < 318 then
                    (703740, 753040, 335)
                  else
                    (706140, -1675090, 342)
              else
                if i < 321 then
                  if i < 320 then
                    (709530, 2002770, 342)
                  else
                    (723030, 1803110, 343)
                else
                  if i < 322 then
                    (803370, 1273210, 345)
                  else
                    (803800, -1153790, 346)
          else
            if i < 330 then
              if i < 326 then
                if i < 324 then
                  (803800, -807170, 346)
                else
                  if i < 325 then
                    (803800, -460130, 346)
                  else
                    (803800, -113510, 346)
              else
                if i < 328 then
                  if i < 327 then
                    (803800, 233110, 346)
                  else
                    (803800, 579730, 346)
                else
                  if i < 329 then
                    (803800, 926340, 346)
                  else
                    (804400, -1500760, 353)
            else
              if i < 334 then
                if i < 332 then
                  if i < 331 then
                    (823090, 1629800, 354)
                  else
                    (830880, -1831580, 355)
                else
                  if i < 333 then
                    (841090, -2031440, 356)
                  else
                    (903430, 1099900, 357)
              else
                if i < 336 then
                  if i < 335 then
                    (903430, 1446520, 357)
                  else
                    (903850, -1327100, 359)
                else
                  if i < 337 then
                    (903860, -980480, 359)
                  else
                    (903860, -633860, 359)
    else
      if i < 394 then
        if i < 366 then
          if i < 352 then
            if i < 345 then
              if i < 341 then
                if i < 339 then
                  (903860, -286820, 359)
                else
                  if i < 340 then
                    (903860, 59800, 359)
                  else
                    (903860, 406420, 359)
              else
                if i < 343 then
                  if i < 342 then
                    (903860, 753040, 359)
                  else
                    (909650, 2001680, 365)
                else
                  if i < 344 then
                    (924820, 1802140, 365)
                  else
                    (929130, -1657250, 366)
            else
              if i < 348 then
                if i < 346 then
                  (1003490, 1273210, 368)
                else
                  if i < 347 then
                    (1003920, -1153790, 369)
                  else
                    (1003920, -807170, 369)
              else
                if i < 350 then
                  if i < 349 then
                    (1003920, -460550, 369)
                  else
                    (1003920, -113510, 369)
                else
                  if i < 351 then
                    (1003920, 233110, 369)
                  else
                    (1003920, 579730, 369)
          else
            if i < 359 then
              if i < 355 then
                if i < 353 then
                  (1003920, 926340, 369)
                else
                  if i < 354 then
                    (1022310, -1946550, 375)
                  else
                    (1028590, -1483590, 375)
              else
                if i < 357 then
                  if i < 356 then
                    (1033030, 1633800, 378)
                  else
                    (1095780, 1906160, 379)
                else
                  if i < 358 then
                    (1103550, 1099900, 379)
                  else
                    (1103550, 1446520, 379)
            else
              if i < 362 then
                if i < 360 then
                  (1103980, -980480, 380)
                else
                  if i < 361 then
                    (1103980, -633860, 380)
                  else
                    (1103980, -287240, 380)
              else
                if i < 364 then
                  if i < 363 then
                    (1103980, 59800, 380)
                  else
                    (1103980, 406420, 380)
                else
                  if i < 365 then
                    (1103980, 753040, 380)
                  else
                    (1128650, -1310280, 385)
        else
          if i < 380 then
            if i < 373 then
              if i < 369 then
                if i < 367 then
                  (1129250, -1656550, 386)
                else
                  if i < 368 then
                    (1195060, -1845540, 389)
                  else
                    (1203610, 1273210, 389)
              else
                if i < 371 then
                  if i < 370 then
                    (1204040, -807170, 390)
                  else
                    (1204040, -460550, 390)
                else
                  if i < 372 then
                    (1204040, -113930, 390)
                  else
                    (1204040, 233110, 390)
            else
              if i < 376 then
                if i < 374 then
                  (1204040, 579730, 390)
                else
                  if i < 375 then
                    (1204040, 926340, 390)
                  else
                    (1228710, -1136970, 397)
              else
                if i < 378 then
                  if i < 377 then
                    (1229310, -1483240, 397)
                  else
                    (1230520, 1601430, 398)
                else
                  if i < 379 then
                    (1264560, 1798640, 399)
                  else
                    (1303670, 1099900, 399)
          else
            if i < 387 then
              if i < 383 then
                if i < 381 then
                  (1304100, -287240, 400)
                else
                  if i < 382 then
                    (1304100, 59370, 400)
                  else
                    (1304100, 406420, 400)
              else
                if i < 385 then
                  if i < 384 then
                    (1304100, 753040, 400)
                  else
                    (1320710, -642440, 404)
                else
                  if i < 386 then
                    (1328770, -963660, 405)
                  else
                    (1329370, -1309930, 405)
            else
              if i < 390 then
                if i < 388 then
                  (1357920, -1729230, 406)
                else
                  if i < 389 then
                    (1383390, 1472290, 408)
                  else
                    (1403740, 1273210, 409)
              else
                if i < 392 then
                  if i < 391 then
                    (1404160, -460550, 409)
                  else
                    (1404160, -113930, 409)
                else
                  if i < 393 then
                    (1404160, 232680, 409)
                  else
                    (1404160, 579730, 409)
      else
        if i < 422 then
          if i < 408 then
            if i < 401 then
              if i < 397 then
                if i < 395 then
                  (1404160, 926340, 409)
                else
                  if i < 396 then
                    (1421380, -1539440, 414)
                  else
                    (1422860, 1676210, 414)
              else
                if i < 399 then
                  if i < 398 then
                    (1429430, -1136620, 415)
                  else
                    (1458180, -811020, 415)
                else
                  if i < 400 then
                    (1503800, 1099900, 417)
                  else
                    (1504220, -287240, 418)
            else
              if i < 404 then
                if i < 402 then
                  (1504220, 59370, 418)
                else
                  if i < 403 then
                    (1504220, 405990, 418)
                  else
                    (1504220, 753030, 418)
              else
                if i < 406 then
                  if i < 405 then
                    (1522890, -621650, 421)
                  else
                    (1529490, -1310660, 423)
                else
                  if i < 407 then
                    (1558850, -983980, 424)
                  else
                    (1573060, 1536120, 425)
          else
            if i < 415 then
              if i < 411 then
                if i < 409 then
                  (1593400, 1337040, 426)
                else
                  if i < 410 then
                    (1604280, -113930, 426)
                  else
                    (1604280, 232680, 426)
              else
                if i < 413 then
                  if i < 412 then
                    (1604280, 579300, 426)
                  else
                    (1604280, 926340, 426)
                else
                  if i < 414 then
                    (1615620, -1491290, 429)
                  else
                    (1622950, -448340, 429)
            else
              if i < 418 then
                if i < 416 then
                  (1658400, -1157580, 431)
                else
                  if i < 417 then
                    (1661090, -811950, 432)
                  else
                    (1703920, 1099900, 433)
              else
                if i < 420 then
                  if i < 419 then
                    (1704340, 59370, 434)
                  else
                    (1704340, 405990, 434)
                else
                  if i < 421 then
                    (1704340, 752610, 434)
                  else
                    (1723010, -621650, 434)
        else
          if i < 436 then
            if i < 429 then
              if i < 425 then
                if i < 423 then
                  (1723010, -275030, 434)
                else
                  if i < 424 then
                    (1744520, -1338220, 437)
                  else
                    (1766710, -989310, 439)
              else
                if i < 427 then
                  if i < 426 then
                    (1785930, 1282440, 440)
                  else
                    (1804400, 232680, 442)
                else
                  if i < 428 then
                    (1804400, 579300, 442)
                  else
                    (1804400, 925920, 442)
            else
              if i < 432 then
                if i < 430 then
                  (1823070, -101720, 442)
                else
                  if i < 431 then
                    (1823820, -448770, 443)
                  else
                    (1858700, -1173860, 444)
              else
                if i < 434 then
                  if i < 433 then
                    (1861210, -812900, 444)
                  else
                    (1904040, 1099470, 445)
                else
                  if i < 435 then
                    (1923130, -622600, 447)
                  else
                    (1923130, -275030, 447)
          else
            if i < 443 then
              if i < 439 then
                if i < 437 then
                  (1931340, 77980, 447)
                else
                  if i < 438 then
                    (1954530, 711620, 447)
                  else
                    (1966650, 462160, 448)
              else
                if i < 441 then
                  if i < 440 then
                    (1966730, -982940, 448)
                  else
                    (2002020, 265190, 451)
                else
                  if i < 442 then
                    (2003490, 905660, 451)
                  else
                    (2023180, -99820, 451)
            else
              if i < 447 then
                if i < 445 then
                  if i < 444 then
                    (2057660, -774750, 451)
                  else
                    (2089230, -386650, 451)
                else
                  if i < 446 then
                    (2116790, 594480, 451)
                  else
                    (2119580, -584450, 451)
              else
                if i < 449 then
                  if i < 448 then
                    (2162980, 394580, 451)
                  else
                    (2188360, -212810, 451)
                else
                  if i < 450 then
                    (2189900, 196270, 451)
                  else
                    (2198680, -3650, 451)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem pack23 : ∃ c : Fin 451 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ ≤ (23 : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let x (i : ℕ) : ℤ := (grid23 i).1
  let y (i : ℕ) : ℤ := (grid23 i).2.1
  let cut (i : ℕ) : ℕ := (grid23 i).2.2
  have sorted : Monotone (fun i : Fin 451 => x i.val) :=
    Fin.monotone_iff_le_succ.mpr (by decide +kernel)
  have cutoff : ∀ i : Fin 451, i.val < cut i.val ∧ cut i.val ≤ 451 := by decide +kernel
  have farCheck : ∀ i : Fin 451,
      (decide (451 ≤ cut i.val) || decide (2 * 100000 ≤ x (cut i.val) - x i.val)) = true := by
    decide +kernel
  have far : ∀ i : Fin 451, cut i.val < 451 → 2 * 100000 ≤ x (cut i.val) - x i.val := by
    intro i hi
    rcases Bool.or_eq_true_iff.mp (farCheck i) with beyond | clear
    · exact (not_le_of_gt hi (of_decide_eq_true beyond)).elim
    · exact of_decide_eq_true clear
  have nearCheck : ∀ i : Fin 451, ((List.range' (i.val + 1) (cut i.val - (i.val+1))).all fun j =>
      decide (4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2)) = true := by
    decide +kernel
  have near : ∀ i : Fin 451, ∀ j ∈ List.range' (i.val + 1) (cut i.val - (i.val + 1)),
      4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2 := by
    intro i j hj
    exact of_decide_eq_true (List.all_eq_true.mp (nearCheck i) j hj)
  exact packingOfFineGrid 23 451 (fun i => x i.val) (fun i => y i.val) (by decide)
    (by decide +kernel) (sepGrid 451 x y cut sorted cutoff far near)


private def grid24 (i : ℕ) : ℤ × ℤ × ℕ :=
  if i < 246 then
    if i < 123 then
      if i < 61 then
        if i < 30 then
          if i < 15 then
            if i < 7 then
              if i < 3 then
                if i < 1 then
                  (-2289690, 172540, 11)
                else
                  if i < 2 then
                    (-2289540, -174530, 11)
                  else
                    (-2265940, 371460, 13)
              else
                if i < 5 then
                  if i < 4 then
                    (-2265610, -373430, 13)
                  else
                    (-2190810, 687620, 15)
                else
                  if i < 6 then
                    (-2189530, -950, 16)
                  else
                    (-2187780, -697200, 20)
            else
              if i < 11 then
                if i < 9 then
                  if i < 8 then
                    (-2122530, 875960, 21)
                  else
                    (-2118680, -885240, 23)
                else
                  if i < 10 then
                    (-2118370, -509270, 23)
                  else
                    (-2114360, 502450, 24)
              else
                if i < 13 then
                  if i < 12 then
                    (-2089360, 172540, 26)
                  else
                    (-2089210, -174810, 26)
                else
                  if i < 14 then
                    (-2037780, 1058050, 28)
                  else
                    (-2031800, -1069660, 29)
          else
            if i < 22 then
              if i < 18 then
                if i < 16 then
                  (-1990740, 698010, 32)
                else
                  if i < 17 then
                    (-1989200, -356150, 33)
                  else
                    (-1989190, -1230, 33)
              else
                if i < 20 then
                  if i < 19 then
                    (-1989190, 346030, 33)
                  else
                    (-1988320, -715910, 36)
                else
                  if i < 21 then
                    (-1931170, 1242190, 37)
                  else
                    (-1922470, 886350, 37)
            else
              if i < 26 then
                if i < 24 then
                  if i < 23 then
                    (-1919220, -903950, 39)
                  else
                    (-1917290, -1263520, 41)
                else
                  if i < 25 then
                    (-1894260, 522440, 41)
                  else
                    (-1890510, -530910, 41)
              else
                if i < 28 then
                  if i < 27 then
                    (-1889030, -182660, 42)
                  else
                    (-1889030, 172260, 42)
                else
                  if i < 29 then
                    (-1834880, 1066520, 47)
                  else
                    (-1829880, -1083260, 47)
        else
          if i < 45 then
            if i < 37 then
              if i < 33 then
                if i < 31 then
                  (-1815550, 1405790, 49)
                else
                  if i < 32 then
                    (-1792760, -1434730, 49)
                  else
                    (-1790040, 693530, 49)
              else
                if i < 35 then
                  if i < 34 then
                    (-1789010, -9080, 51)
                  else
                    (-1788870, -357420, 51)
                else
                  if i < 36 then
                    (-1788860, 345760, 51)
                  else
                    (-1788300, -704730, 54)
            else
              if i < 41 then
                if i < 39 then
                  if i < 38 then
                    (-1722180, 882020, 56)
                  else
                    (-1719260, 1230120, 57)
                else
                  if i < 40 then
                    (-1719200, -892770, 57)
                  else
                    (-1717470, -1249090, 57)
              else
                if i < 43 then
                  if i < 42 then
                    (-1689970, 519980, 59)
                  else
                    (-1688850, 164420, 61)
                else
                  if i < 44 then
                    (-1688700, -530910, 61)
                  else
                    (-1688700, -183920, 61)
          else
            if i < 53 then
              if i < 49 then
                if i < 47 then
                  if i < 46 then
                    (-1686110, 1558690, 65)
                  else
                    (-1660880, -1585540, 66)
                else
                  if i < 48 then
                    (-1626730, -1070480, 67)
                  else
                    (-1621530, 1055240, 67)
              else
                if i < 51 then
                  if i < 50 then
                    (-1589810, 1383010, 67)
                  else
                    (-1589710, 693420, 67)
                else
                  if i < 52 then
                    (-1588690, -10340, 70)
                  else
                    (-1588680, 337910, 70)
            else
              if i < 57 then
                if i < 55 then
                  if i < 54 then
                    (-1588530, -357420, 70)
                  else
                    (-1588250, -715390, 72)
                else
                  if i < 56 then
                    (-1585600, -1399890, 75)
                  else
                    (-1521370, 881740, 77)
              else
                if i < 59 then
                  if i < 58 then
                    (-1517250, -902720, 77)
                  else
                    (-1494740, -1221330, 77)
                else
                  if i < 60 then
                    (-1489790, 512140, 77)
                  else
                    (-1489680, 1206070, 77)
      else
        if i < 92 then
          if i < 76 then
            if i < 68 then
              if i < 64 then
                if i < 62 then
                  (-1488520, 163150, 82)
                else
                  if i < 63 then
                    (-1488370, -531260, 82)
                  else
                    (-1488370, -183920, 82)
              else
                if i < 66 then
                  if i < 65 then
                    (-1487330, 1583590, 86)
                  else
                    (-1470850, -1648940, 88)
                else
                  if i < 67 then
                    (-1450030, 1780420, 88)
                  else
                    (-1389530, 685570, 89)
            else
              if i < 72 then
                if i < 70 then
                  if i < 69 then
                    (-1389530, 1032570, 89)
                  else
                    (-1389510, 1379550, 89)
                else
                  if i < 71 then
                    (-1388350, -10340, 93)
                  else
                    (-1388350, 336640, 93)
              else
                if i < 74 then
                  if i < 73 then
                    (-1388200, -704760, 93)
                  else
                    (-1388200, -357770, 93)
                else
                  if i < 75 then
                    (-1386240, -1830520, 97)
                  else
                    (-1385260, -1400410, 97)
          else
            if i < 84 then
              if i < 80 then
                if i < 78 then
                  if i < 77 then
                    (-1385260, -1053430, 97)
                  else
                    (-1289460, 510880, 100)
                else
                  if i < 79 then
                    (-1289370, 859070, 100)
                  else
                    (-1289350, 1206060, 100)
              else
                if i < 82 then
                  if i < 81 then
                    (-1289340, 1553040, 100)
                  else
                    (-1289320, 1900030, 100)
                else
                  if i < 83 then
                    (-1288190, 163150, 105)
                  else
                    (-1288030, -878270, 105)
            else
              if i < 88 then
                if i < 86 then
                  if i < 85 then
                    (-1288030, -531260, 105)
                  else
                    (-1288030, -184280, 105)
                else
                  if i < 87 then
                    (-1285100, -1573910, 109)
                  else
                    (-1285100, -1226920, 109)
              else
                if i < 90 then
                  if i < 89 then
                    (-1221410, -1944380, 112)
                  else
                    (-1189200, 684320, 112)
                else
                  if i < 91 then
                    (-1189190, 1032560, 112)
                  else
                    (-1189180, 1379550, 112)
        else
          if i < 107 then
            if i < 99 then
              if i < 95 then
                if i < 93 then
                  (-1189160, 1726530, 112)
                else
                  if i < 94 then
                    (-1188020, -10700, 116)
                  else
                    (-1188020, 336640, 116)
              else
                if i < 97 then
                  if i < 96 then
                    (-1187870, -704780, 116)
                  else
                    (-1187870, -357770, 116)
                else
                  if i < 98 then
                    (-1184930, -1747400, 121)
                  else
                    (-1184930, -1400410, 121)
            else
              if i < 103 then
                if i < 101 then
                  if i < 100 then
                    (-1184930, -1053430, 121)
                  else
                    (-1089040, 510820, 124)
                else
                  if i < 102 then
                    (-1089040, 857810, 124)
                  else
                    (-1089020, 1206050, 124)
              else
                if i < 105 then
                  if i < 104 then
                    (-1089000, 1553030, 124)
                  else
                    (-1088990, 1900020, 124)
                else
                  if i < 106 then
                    (-1087850, 162800, 128)
                  else
                    (-1087700, -878270, 128)
          else
            if i < 115 then
              if i < 111 then
                if i < 109 then
                  if i < 108 then
                    (-1087700, -531280, 128)
                  else
                    (-1087700, -184280, 128)
                else
                  if i < 110 then
                    (-1084760, -1573910, 134)
                  else
                    (-1084760, -1226920, 134)
              else
                if i < 113 then
                  if i < 112 then
                    (-1047280, -2043450, 137)
                  else
                    (-988860, 684310, 138)
                else
                  if i < 114 then
                    (-988860, 1031300, 138)
                  else
                    (-988840, 1379540, 138)
            else
              if i < 119 then
                if i < 117 then
                  if i < 116 then
                    (-988830, 1726520, 138)
                  else
                    (-987730, 2072880, 141)
                else
                  if i < 118 then
                    (-987690, -10700, 141)
                  else
                    (-987690, 336290, 141)
              else
                if i < 121 then
                  if i < 120 then
                    (-987540, -704780, 141)
                  else
                    (-987540, -357790, 141)
                else
                  if i < 122 then
                    (-984610, -1749220, 146)
                  else
                    (-984600, -1400410, 146)
    else
      if i < 184 then
        if i < 153 then
          if i < 138 then
            if i < 130 then
              if i < 126 then
                if i < 124 then
                  (-984600, -1053430, 146)
                else
                  if i < 125 then
                    (-888710, 510470, 149)
                  else
                    (-888710, 857800, 149)
              else
                if i < 128 then
                  if i < 127 then
                    (-888690, 1204790, 149)
                  else
                    (-888670, 1553030, 149)
                else
                  if i < 129 then
                    (-887580, 1899380, 153)
                  else
                    (-887520, 162800, 153)
            else
              if i < 134 then
                if i < 132 then
                  if i < 131 then
                    (-887370, -878270, 153)
                  else
                    (-887370, -531280, 153)
                else
                  if i < 133 then
                    (-887370, -184300, 153)
                  else
                    (-885550, -1923360, 158)
              else
                if i < 136 then
                  if i < 135 then
                    (-884430, -1573920, 158)
                  else
                    (-884430, -1226920, 158)
                else
                  if i < 137 then
                    (-865180, -2126950, 161)
                  else
                    (-803300, 2151090, 163)
          else
            if i < 145 then
              if i < 141 then
                if i < 139 then
                  (-788530, 683960, 163)
                else
                  if i < 140 then
                    (-788530, 1031290, 163)
                  else
                    (-788520, 1378280, 163)
              else
                if i < 143 then
                  if i < 142 then
                    (-787420, 1725890, 166)
                  else
                    (-787350, -10710, 166)
                else
                  if i < 144 then
                    (-787350, 336290, 166)
                  else
                    (-787200, -704780, 166)
            else
              if i < 149 then
                if i < 147 then
                  if i < 146 then
                    (-787200, -357790, 166)
                  else
                    (-784280, -1747420, 171)
                else
                  if i < 148 then
                    (-784260, -1400420, 171)
                  else
                    (-784260, -1053430, 171)
              else
                if i < 151 then
                  if i < 150 then
                    (-688370, 510460, 176)
                  else
                    (-688370, 857460, 176)
                else
                  if i < 152 then
                    (-688360, 1204780, 176)
                  else
                    (-688340, 1551770, 176)
        else
          if i < 168 then
            if i < 160 then
              if i < 156 then
                if i < 154 then
                  (-687240, 1899380, 180)
                else
                  if i < 155 then
                    (-687190, 162780, 180)
                  else
                    (-687040, -878270, 180)
              else
                if i < 158 then
                  if i < 157 then
                    (-687040, -531280, 180)
                  else
                    (-687040, -184300, 180)
                else
                  if i < 159 then
                    (-684100, -1920900, 185)
                  else
                    (-684100, -1573920, 185)
            else
              if i < 164 then
                if i < 162 then
                  if i < 161 then
                    (-684100, -1226930, 185)
                  else
                    (-664960, -2120320, 188)
                else
                  if i < 163 then
                    (-613900, 2085800, 188)
                  else
                    (-588200, 683950, 188)
              else
                if i < 166 then
                  if i < 165 then
                    (-588200, 1030950, 188)
                  else
                    (-588180, 1378270, 188)
                else
                  if i < 167 then
                    (-587080, 1725880, 191)
                  else
                    (-587020, -10710, 191)
          else
            if i < 176 then
              if i < 172 then
                if i < 170 then
                  if i < 169 then
                    (-587020, 336270, 191)
                  else
                    (-586870, -704780, 191)
                else
                  if i < 171 then
                    (-586870, -357790, 191)
                  else
                    (-583930, -1747410, 196)
              else
                if i < 174 then
                  if i < 173 then
                    (-583930, -1400420, 196)
                  else
                    (-583930, -1053440, 196)
                else
                  if i < 175 then
                    (-504380, -2240100, 201)
                  else
                    (-490070, 2243280, 202)
            else
              if i < 180 then
                if i < 178 then
                  if i < 177 then
                    (-488040, 510450, 202)
                  else
                    (-488040, 857450, 202)
                else
                  if i < 179 then
                    (-488020, 1204440, 202)
                  else
                    (-488010, 1551760, 202)
              else
                if i < 182 then
                  if i < 181 then
                    (-486900, 1899490, 206)
                  else
                    (-486850, 162780, 206)
                else
                  if i < 183 then
                    (-486700, -878280, 206)
                  else
                    (-486700, -531280, 206)
      else
        if i < 215 then
          if i < 199 then
            if i < 191 then
              if i < 187 then
                if i < 185 then
                  (-486700, -184300, 206)
                else
                  if i < 186 then
                    (-483900, -1928280, 211)
                  else
                    (-483760, -1573920, 211)
              else
                if i < 189 then
                  if i < 188 then
                    (-483760, -1226930, 211)
                  else
                    (-387870, 683940, 215)
                else
                  if i < 190 then
                    (-387870, 1030940, 215)
                  else
                    (-387850, 1377930, 215)
            else
              if i < 195 then
                if i < 193 then
                  if i < 192 then
                    (-386750, 1725530, 218)
                  else
                    (-386690, -10710, 218)
                else
                  if i < 194 then
                    (-386690, 336270, 218)
                  else
                    (-386540, -704780, 218)
              else
                if i < 197 then
                  if i < 196 then
                    (-386540, -357790, 218)
                  else
                    (-383600, -1747410, 222)
                else
                  if i < 198 then
                    (-383600, -1400420, 222)
                  else
                    (-383600, -1053440, 222)
          else
            if i < 207 then
              if i < 203 then
                if i < 201 then
                  if i < 200 then
                    (-379290, 2076360, 227)
                  else
                    (-353150, -2108710, 227)
                else
                  if i < 202 then
                    (-292670, 2277460, 229)
                  else
                    (-287710, 510440, 230)
              else
                if i < 205 then
                  if i < 204 then
                    (-287710, 857440, 230)
                  else
                    (-287690, 1204430, 230)
                else
                  if i < 206 then
                    (-287680, 1551410, 230)
                  else
                    (-286520, 162780, 234)
            else
              if i < 211 then
                if i < 209 then
                  if i < 208 then
                    (-286370, -878280, 234)
                  else
                    (-286370, -531290, 234)
                else
                  if i < 210 then
                    (-286370, -184300, 234)
                  else
                    (-286350, 1898890, 234)
              else
                if i < 213 then
                  if i < 212 then
                    (-283430, -1920900, 238)
                  else
                    (-283430, -1573920, 238)
                else
                  if i < 214 then
                    (-283430, -1226930, 238)
                  else
                    (-252990, -2282200, 242)
        else
          if i < 230 then
            if i < 222 then
              if i < 218 then
                if i < 216 then
                  (-187530, 683930, 242)
                else
                  if i < 217 then
                    (-187530, 1030930, 242)
                  else
                    (-187520, 1377920, 242)
              else
                if i < 220 then
                  if i < 219 then
                    (-186350, -10710, 245)
                  else
                    (-186350, 336270, 245)
                else
                  if i < 221 then
                    (-186200, -704780, 245)
                  else
                    (-186200, -357800, 245)
            else
              if i < 226 then
                if i < 224 then
                  if i < 223 then
                    (-183270, -1747410, 250)
                  else
                    (-183270, -1400420, 250)
                else
                  if i < 225 then
                    (-183270, -1053440, 250)
                  else
                    (-181890, 2110540, 254)
              else
                if i < 228 then
                  if i < 227 then
                    (-180980, 1728510, 254)
                  else
                    (-152820, -2108710, 255)
                else
                  if i < 229 then
                    (-93050, 2294300, 255)
                  else
                    (-88950, 1933070, 255)
          else
            if i < 238 then
              if i < 234 then
                if i < 232 then
                  if i < 231 then
                    (-87370, 510440, 256)
                  else
                    (-87370, 857430, 256)
                else
                  if i < 233 then
                    (-87360, 1204420, 256)
                  else
                    (-87340, 1551410, 256)
              else
                if i < 236 then
                  if i < 235 then
                    (-86190, 162780, 260)
                  else
                    (-86040, -878280, 260)
                else
                  if i < 237 then
                    (-86040, -531290, 260)
                  else
                    (-86040, -184300, 260)
            else
              if i < 242 then
                if i < 240 then
                  if i < 239 then
                    (-83100, -1920900, 265)
                  else
                    (-83100, -1573920, 265)
                else
                  if i < 241 then
                    (-83100, -1226930, 265)
                  else
                    (-53100, -2295570, 268)
              else
                if i < 244 then
                  if i < 243 then
                    (12800, 683930, 269)
                  else
                    (12800, 1030920, 269)
                else
                  if i < 245 then
                    (12820, 1377910, 269)
                  else
                    (13980, -10720, 273)
  else
    if i < 369 then
      if i < 307 then
        if i < 276 then
          if i < 261 then
            if i < 253 then
              if i < 249 then
                if i < 247 then
                  (13980, 336270, 273)
                else
                  if i < 248 then
                    (14130, -704780, 273)
                  else
                    (14130, -357800, 273)
              else
                if i < 251 then
                  if i < 250 then
                    (16420, 1762690, 277)
                  else
                    (17070, -1747410, 277)
                else
                  if i < 252 then
                    (17070, -1400420, 277)
                  else
                    (17070, -1053440, 277)
            else
              if i < 257 then
                if i < 255 then
                  if i < 254 then
                    (17730, 2127380, 281)
                  else
                    (47070, -2122080, 281)
                else
                  if i < 256 then
                    (111320, 1939530, 283)
                  else
                    (112970, 510440, 283)
              else
                if i < 259 then
                  if i < 258 then
                    (112970, 857430, 283)
                  else
                    (112970, 1204410, 283)
                else
                  if i < 260 then
                    (112990, 1551410, 283)
                  else
                    (114140, 162770, 287)
          else
            if i < 268 then
              if i < 264 then
                if i < 262 then
                  (114300, -878280, 287)
                else
                  if i < 263 then
                    (114300, -531290, 287)
                  else
                    (114300, -184300, 287)
              else
                if i < 266 then
                  if i < 265 then
                    (116790, -1934270, 292)
                  else
                    (117230, -1573920, 292)
                else
                  if i < 267 then
                    (117230, -1226930, 292)
                  else
                    (131270, 2292430, 294)
            else
              if i < 272 then
                if i < 270 then
                  if i < 269 then
                    (155080, -2290940, 295)
                  else
                    (213130, 683930, 296)
                else
                  if i < 271 then
                    (213140, 1030920, 296)
                  else
                    (213150, 1377910, 296)
              else
                if i < 274 then
                  if i < 273 then
                    (213160, 1724900, 296)
                  else
                    (214310, -10720, 301)
                else
                  if i < 275 then
                    (214310, 336260, 301)
                  else
                    (214460, -704780, 301)
        else
          if i < 291 then
            if i < 283 then
              if i < 279 then
                if i < 277 then
                  (214460, -357800, 301)
                else
                  if i < 278 then
                    (217320, 2110130, 305)
                  else
                    (217400, -1747410, 305)
              else
                if i < 281 then
                  if i < 280 then
                    (217400, -1400420, 305)
                  else
                    (217400, -1053440, 305)
                else
                  if i < 282 then
                    (247180, -2112790, 309)
                  else
                    (308060, 1901710, 309)
            else
              if i < 287 then
                if i < 285 then
                  if i < 284 then
                    (313300, 510430, 309)
                  else
                    (313310, 857420, 309)
                else
                  if i < 286 then
                    (313310, 1204410, 309)
                  else
                    (313320, 1551410, 309)
              else
                if i < 289 then
                  if i < 288 then
                    (314480, 162770, 314)
                  else
                    (314630, -878280, 314)
                else
                  if i < 290 then
                    (314630, -531290, 314)
                  else
                    (314630, -184300, 314)
          else
            if i < 299 then
              if i < 295 then
                if i < 293 then
                  if i < 292 then
                    (316710, -1921400, 318)
                  else
                    (317570, -1573920, 318)
                else
                  if i < 294 then
                    (317570, -1226930, 318)
                  else
                    (336100, 2271450, 321)
              else
                if i < 297 then
                  if i < 296 then
                    (377510, -2264940, 321)
                  else
                    (413470, 683920, 323)
                else
                  if i < 298 then
                    (413470, 1030920, 323)
                  else
                    (413480, 1377910, 323)
            else
              if i < 303 then
                if i < 301 then
                  if i < 300 then
                    (413490, 1724900, 323)
                  else
                    (414030, 2072190, 327)
                else
                  if i < 302 then
                    (414640, -10720, 327)
                  else
                    (414640, 336260, 327)
              else
                if i < 305 then
                  if i < 304 then
                    (414800, -704780, 327)
                  else
                    (414800, -357800, 327)
                else
                  if i < 306 then
                    (417730, -1747870, 331)
                  else
                    (417730, -1400420, 331)
      else
        if i < 338 then
          if i < 322 then
            if i < 314 then
              if i < 310 then
                if i < 308 then
                  (417730, -1053440, 331)
                else
                  if i < 309 then
                    (444110, -2076000, 334)
                  else
                    (513630, 510430, 335)
              else
                if i < 312 then
                  if i < 311 then
                    (513640, 857420, 335)
                  else
                    (513640, 1204410, 335)
                else
                  if i < 313 then
                    (513660, 1551410, 335)
                  else
                    (513660, 1898390, 335)
            else
              if i < 318 then
                if i < 316 then
                  if i < 315 then
                    (514810, 162770, 340)
                  else
                    (514960, -878280, 340)
                else
                  if i < 317 then
                    (514960, -531290, 340)
                  else
                    (514960, -184300, 340)
              else
                if i < 320 then
                  if i < 319 then
                    (517900, -1573920, 344)
                  else
                    (517900, -1226930, 344)
                else
                  if i < 321 then
                    (532810, 2233510, 346)
                  else
                    (582180, -2221160, 347)
          else
            if i < 330 then
              if i < 326 then
                if i < 324 then
                  if i < 323 then
                    (597050, -1946610, 348)
                  else
                    (613800, 683920, 348)
                else
                  if i < 325 then
                    (613810, 1030920, 348)
                  else
                    (613810, 1377910, 348)
              else
                if i < 328 then
                  if i < 327 then
                    (613820, 1724900, 348)
                  else
                    (614980, -10720, 352)
                else
                  if i < 329 then
                    (614980, 336260, 352)
                  else
                    (615130, -704780, 352)
            else
              if i < 334 then
                if i < 332 then
                  if i < 331 then
                    (615130, -357800, 352)
                  else
                    (618070, -1400420, 357)
                else
                  if i < 333 then
                    (618070, -1053440, 357)
                  else
                    (618110, -1747390, 357)
              else
                if i < 336 then
                  if i < 335 then
                    (677990, 2095460, 360)
                  else
                    (713970, 510430, 360)
                else
                  if i < 337 then
                    (713970, 857420, 360)
                  else
                    (713970, 1204410, 360)
        else
          if i < 353 then
            if i < 345 then
              if i < 341 then
                if i < 339 then
                  (713990, 1551410, 360)
                else
                  if i < 340 then
                    (713990, 1898390, 360)
                  else
                    (715140, 162770, 365)
              else
                if i < 343 then
                  if i < 342 then
                    (715290, -878280, 365)
                  else
                    (715290, -531290, 365)
                else
                  if i < 344 then
                    (715290, -184300, 365)
                  else
                    (718230, -1226930, 369)
            else
              if i < 349 then
                if i < 347 then
                  if i < 346 then
                    (720730, -1575340, 371)
                  else
                    (773560, -2161960, 372)
                else
                  if i < 348 then
                    (796720, -1962970, 373)
                  else
                    (814130, 683920, 373)
              else
                if i < 351 then
                  if i < 350 then
                    (814140, 1030920, 373)
                  else
                    (814150, 1377910, 373)
                else
                  if i < 352 then
                    (814160, 1724900, 373)
                  else
                    (815310, -10720, 376)
          else
            if i < 361 then
              if i < 357 then
                if i < 355 then
                  if i < 354 then
                    (815310, 336260, 376)
                  else
                    (815460, -704780, 376)
                else
                  if i < 356 then
                    (815460, -357800, 376)
                  else
                    (817770, -1763740, 380)
              else
                if i < 359 then
                  if i < 358 then
                    (818400, -1400420, 380)
                  else
                    (818400, -1053440, 380)
                else
                  if i < 360 then
                    (876510, 2122310, 384)
                  else
                    (914300, 510430, 384)
            else
              if i < 365 then
                if i < 363 then
                  if i < 362 then
                    (914310, 857420, 384)
                  else
                    (914310, 1204410, 384)
                else
                  if i < 364 then
                    (914320, 1551410, 384)
                  else
                    (914320, 1898390, 384)
              else
                if i < 367 then
                  if i < 366 then
                    (915480, 162770, 388)
                  else
                    (915630, -878280, 388)
                else
                  if i < 368 then
                    (915630, -531290, 388)
                  else
                    (915630, -184300, 388)
    else
      if i < 430 then
        if i < 399 then
          if i < 384 then
            if i < 376 then
              if i < 372 then
                if i < 370 then
                  (918570, -1226930, 392)
                else
                  if i < 371 then
                    (920400, -1591690, 393)
                  else
                    (959060, -2086300, 395)
              else
                if i < 374 then
                  if i < 373 then
                    (982210, -1887310, 396)
                  else
                    (1014460, 683920, 396)
                else
                  if i < 375 then
                    (1014470, 1030920, 396)
                  else
                    (1014480, 1377910, 396)
            else
              if i < 380 then
                if i < 378 then
                  if i < 377 then
                    (1015640, -10720, 399)
                  else
                    (1015640, 336260, 399)
                else
                  if i < 379 then
                    (1015790, -704780, 399)
                  else
                    (1015790, -357800, 399)
              else
                if i < 382 then
                  if i < 381 then
                    (1018550, -1409010, 403)
                  else
                    (1018730, -1053440, 403)
                else
                  if i < 383 then
                    (1019240, 1727730, 404)
                  else
                    (1058160, 2037830, 407)
          else
            if i < 391 then
              if i < 387 then
                if i < 385 then
                  (1114630, 510430, 408)
                else
                  if i < 386 then
                    (1114640, 857420, 408)
                  else
                    (1114640, 1204410, 408)
              else
                if i < 389 then
                  if i < 388 then
                    (1114660, 1551410, 408)
                  else
                    (1115810, 162770, 412)
                else
                  if i < 390 then
                    (1115960, -878280, 412)
                  else
                    (1115960, -531290, 412)
            else
              if i < 395 then
                if i < 393 then
                  if i < 392 then
                    (1115960, -184300, 412)
                  else
                    (1118710, -1235510, 416)
                else
                  if i < 394 then
                    (1120470, -1581480, 417)
                  else
                    (1151040, -1779460, 418)
              else
                if i < 397 then
                  if i < 396 then
                    (1159820, -1981740, 418)
                  else
                    (1214800, 683920, 419)
                else
                  if i < 398 then
                    (1214810, 1030920, 419)
                  else
                    (1214810, 1377910, 419)
        else
          if i < 414 then
            if i < 406 then
              if i < 402 then
                if i < 400 then
                  (1215980, -10720, 421)
                else
                  if i < 401 then
                    (1215980, 336260, 421)
                  else
                    (1216130, -704780, 421)
              else
                if i < 404 then
                  if i < 403 then
                    (1216130, -357800, 421)
                  else
                    (1218880, -1062020, 426)
                else
                  if i < 405 then
                    (1219580, 1728150, 427)
                  else
                    (1231760, 1937840, 428)
            else
              if i < 410 then
                if i < 408 then
                  if i < 407 then
                    (1236040, -1417840, 428)
                  else
                    (1309250, -1656570, 430)
                else
                  if i < 409 then
                    (1314960, 510430, 430)
                  else
                    (1314970, 1204410, 430)
              else
                if i < 412 then
                  if i < 411 then
                    (1314990, 1552000, 430)
                  else
                    (1315490, 857720, 432)
                else
                  if i < 413 then
                    (1316110, -886860, 432)
                  else
                    (1316140, 162770, 432)
          else
            if i < 422 then
              if i < 418 then
                if i < 416 then
                  if i < 415 then
                    (1316290, -531290, 432)
                  else
                    (1316290, -184300, 432)
                else
                  if i < 417 then
                    (1319050, -1235510, 436)
                  else
                    (1328140, -1873100, 437)
              else
                if i < 420 then
                  if i < 419 then
                    (1395980, 1823100, 438)
                  else
                    (1415130, 683930, 439)
                else
                  if i < 421 then
                    (1415150, 1378500, 439)
                  else
                    (1416280, -713370, 441)
            else
              if i < 426 then
                if i < 424 then
                  if i < 423 then
                    (1416310, -10720, 441)
                  else
                    (1416310, 336260, 441)
                else
                  if i < 425 then
                    (1416460, -357800, 441)
                  else
                    (1416960, 1030460, 445)
              else
                if i < 428 then
                  if i < 427 then
                    (1419210, -1062020, 445)
                  else
                    (1422430, -1491270, 446)
                else
                  if i < 429 then
                    (1486350, -1750210, 449)
                  else
                    (1491390, 1646950, 449)
      else
        if i < 461 then
          if i < 445 then
            if i < 437 then
              if i < 433 then
                if i < 431 then
                  (1515300, 510430, 449)
                else
                  if i < 432 then
                    (1515300, 1205000, 449)
                  else
                    (1516440, -886860, 450)
              else
                if i < 435 then
                  if i < 434 then
                    (1516440, -539880, 450)
                  else
                    (1516480, 162770, 450)
                else
                  if i < 436 then
                    (1516630, -184300, 450)
                  else
                    (1519380, -1235510, 454)
            else
              if i < 441 then
                if i < 439 then
                  if i < 438 then
                    (1532220, 866610, 455)
                  else
                    (1607790, -1415280, 457)
                else
                  if i < 440 then
                    (1615460, 683920, 459)
                  else
                    (1615480, 1378490, 459)
              else
                if i < 443 then
                  if i < 442 then
                    (1616610, -713370, 460)
                  else
                    (1616610, -366380, 460)
                else
                  if i < 444 then
                    (1616640, -10720, 460)
                  else
                    (1616640, 336260, 460)
          else
            if i < 453 then
              if i < 449 then
                if i < 447 then
                  if i < 446 then
                    (1619580, -1062040, 463)
                  else
                    (1633250, -1613990, 465)
                else
                  if i < 448 then
                    (1640200, 1048370, 465)
                  else
                    (1676120, 1569430, 466)
              else
                if i < 451 then
                  if i < 450 then
                    (1715630, 510430, 466)
                  else
                    (1716780, -886860, 467)
                else
                  if i < 452 then
                    (1716780, -539880, 467)
                  else
                    (1716780, -192890, 467)
            else
              if i < 457 then
                if i < 455 then
                  if i < 454 then
                    (1716810, 162770, 467)
                  else
                    (1719710, -1235550, 470)
                else
                  if i < 456 then
                    (1732520, 870570, 472)
                  else
                    (1740370, 1221850, 473)
              else
                if i < 459 then
                  if i < 458 then
                    (1808130, -1415320, 474)
                  else
                    (1813580, 1408330, 474)
                else
                  if i < 460 then
                    (1815750, 688350, 474)
                  else
                    (1816790, -19310, 475)
        else
          if i < 476 then
            if i < 468 then
              if i < 464 then
                if i < 462 then
                  (1816940, -713370, 475)
                else
                  if i < 463 then
                    (1816940, -366380, 475)
                  else
                    (1824780, 333770, 477)
              else
                if i < 466 then
                  if i < 465 then
                    (1831630, -1069400, 477)
                  else
                    (1845270, 1051180, 478)
                else
                  if i < 467 then
                    (1915910, 514850, 483)
                  else
                    (1916960, 154180, 483)
            else
              if i < 472 then
                if i < 470 then
                  if i < 469 then
                    (1917100, -888210, 483)
                  else
                    (1917720, -540230, 484)
                else
                  if i < 471 then
                    (1920050, -190980, 484)
                  else
                    (1928130, -1246300, 484)
              else
                if i < 474 then
                  if i < 473 then
                    (1932850, 871010, 485)
                  else
                    (1940630, 1227360, 485)
                else
                  if i < 475 then
                    (2016080, 688780, 488)
                  else
                    (2017270, -714720, 488)
          else
            if i < 484 then
              if i < 480 then
                if i < 478 then
                  if i < 477 then
                    (2017270, -366140, 488)
                  else
                    (2031960, -1069400, 488)
                else
                  if i < 479 then
                    (2049620, 1034670, 488)
                  else
                    (2088380, 257850, 490)
              else
                if i < 482 then
                  if i < 481 then
                    (2090880, 53050, 490)
                  else
                    (2107780, 457240, 492)
                else
                  if i < 483 then
                    (2115420, -146700, 492)
                  else
                    (2117440, -888210, 492)
            else
              if i < 488 then
                if i < 486 then
                  if i < 485 then
                    (2132280, 851970, 492)
                  else
                    (2202420, -442660, 492)
                else
                  if i < 487 then
                    (2204320, -642990, 492)
                  else
                    (2207840, 630800, 492)
              else
                if i < 490 then
                  if i < 489 then
                    (2270760, 340740, 492)
                  else
                    (2281570, -258630, 492)
                else
                  if i < 491 then
                    (2291820, 141520, 492)
                  else
                    (2295430, -58780, 492)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem pack24 : ∃ c : Fin 492 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ ≤ (24 : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let x (i : ℕ) : ℤ := (grid24 i).1
  let y (i : ℕ) : ℤ := (grid24 i).2.1
  let cut (i : ℕ) : ℕ := (grid24 i).2.2
  have sorted : Monotone (fun i : Fin 492 => x i.val) :=
    Fin.monotone_iff_le_succ.mpr (by decide +kernel)
  have cutoff : ∀ i : Fin 492, i.val < cut i.val ∧ cut i.val ≤ 492 := by decide +kernel
  have farCheck : ∀ i : Fin 492,
      (decide (492 ≤ cut i.val) || decide (2 * 100000 ≤ x (cut i.val) - x i.val)) = true := by
    decide +kernel
  have far : ∀ i : Fin 492, cut i.val < 492 → 2 * 100000 ≤ x (cut i.val) - x i.val := by
    intro i hi
    rcases Bool.or_eq_true_iff.mp (farCheck i) with beyond | clear
    · exact (not_le_of_gt hi (of_decide_eq_true beyond)).elim
    · exact of_decide_eq_true clear
  have nearCheck : ∀ i : Fin 492, ((List.range' (i.val + 1) (cut i.val - (i.val+1))).all fun j =>
      decide (4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2)) = true := by
    decide +kernel
  have near : ∀ i : Fin 492, ∀ j ∈ List.range' (i.val + 1) (cut i.val - (i.val + 1)),
      4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2 := by
    intro i j hj
    exact of_decide_eq_true (List.all_eq_true.mp (nearCheck i) j hj)
  exact packingOfFineGrid 24 492 (fun i => x i.val) (fun i => y i.val) (by decide)
    (by decide +kernel) (sepGrid 492 x y cut sorted cutoff far near)


private def grid25 (i : ℕ) : ℤ × ℤ × ℕ :=
  if i < 267 then
    if i < 133 then
      if i < 66 then
        if i < 33 then
          if i < 16 then
            if i < 8 then
              if i < 4 then
                if i < 2 then
                  if i < 1 then
                    (-2397400, 71470, 12)
                  else
                    (-2395010, -128650, 12)
                else
                  if i < 3 then
                    (-2383100, 271080, 12)
                  else
                    (-2375950, -327860, 13)
              else
                if i < 6 then
                  if i < 5 then
                    (-2317750, 617000, 15)
                  else
                    (-2293870, -700570, 19)
                else
                  if i < 7 then
                    (-2276000, -501250, 20)
                  else
                    (-2258240, 808080, 21)
            else
              if i < 12 then
                if i < 10 then
                  if i < 9 then
                    (-2256850, 426370, 21)
                  else
                    (-2205600, -942320, 25)
                else
                  if i < 11 then
                    (-2204220, -225100, 25)
                  else
                    (-2204210, 123700, 25)
              else
                if i < 14 then
                  if i < 13 then
                    (-2180110, 999830, 27)
                  else
                    (-2120070, 648220, 29)
                else
                  if i < 15 then
                    (-2119360, -1122910, 30)
                  else
                    (-2106050, -50710, 31)
          else
            if i < 24 then
              if i < 20 then
                if i < 18 then
                  if i < 17 then
                    (-2105760, -768870, 31)
                  else
                    (-2104160, -398680, 34)
                else
                  if i < 19 then
                    (-2104140, 297010, 34)
                  else
                    (-2079300, 1195470, 36)
              else
                if i < 22 then
                  if i < 21 then
                    (-2060560, 839300, 37)
                  else
                    (-2026070, -584930, 39)
                else
                  if i < 23 then
                    (-2016550, 476950, 39)
                  else
                    (-2008310, -1310750, 40)
            else
              if i < 28 then
                if i < 26 then
                  if i < 25 then
                    (-2005610, -949810, 41)
                  else
                    (-2004090, -225360, 44)
                else
                  if i < 27 then
                    (-2004090, 121500, 44)
                  else
                    (-1979230, 1022160, 45)
              else
                if i < 30 then
                  if i < 29 then
                    (-1963930, 1376770, 46)
                  else
                    (-1919380, -1130400, 47)
                else
                  if i < 31 then
                    (-1907570, 644800, 48)
                  else
                    if i < 32 then
                      (-1905640, -770630, 49)
                    else
                      (-1905640, -423990, 49)
        else
          if i < 49 then
            if i < 41 then
              if i < 37 then
                if i < 35 then
                  if i < 34 then
                    (-1904230, -51930, 51)
                  else
                    (-1904030, 294820, 51)
                else
                  if i < 36 then
                    (-1889970, -1476700, 55)
                  else
                    (-1879170, 1195470, 55)
              else
                if i < 39 then
                  if i < 38 then
                    (-1860430, 839300, 56)
                  else
                    (-1837740, 1541220, 58)
                else
                  if i < 40 then
                    (-1808720, 470790, 58)
                  else
                    (-1805760, -1295150, 58)
            else
              if i < 45 then
                if i < 43 then
                  if i < 42 then
                    (-1805570, -943940, 59)
                  else
                    (-1805570, -597310, 59)
                else
                  if i < 44 then
                    (-1805570, -250680, 59)
                  else
                    (-1803960, 121270, 64)
              else
                if i < 47 then
                  if i < 46 then
                    (-1779110, 1022160, 65)
                  else
                    (-1760480, 1356610, 65)
                else
                  if i < 48 then
                    (-1709680, -1119600, 68)
                  else
                    (-1705650, -77280, 68)
          else
            if i < 57 then
              if i < 53 then
                if i < 51 then
                  if i < 50 then
                    (-1705510, -770630, 69)
                  else
                    (-1705510, -423990, 69)
                else
                  if i < 52 then
                    (-1703910, 641280, 76)
                  else
                    (-1703900, 294590, 76)
              else
                if i < 55 then
                  if i < 54 then
                    (-1702850, 1689060, 77)
                  else
                    (-1695950, -1525770, 77)
                else
                  if i < 56 then
                    (-1667590, -1723880, 78)
                  else
                    (-1660410, 1183290, 78)
            else
              if i < 61 then
                if i < 59 then
                  if i < 58 then
                    (-1660320, 836610, 78)
                  else
                    (-1605690, -1290590, 79)
                else
                  if i < 60 then
                    (-1605460, 1483180, 79)
                  else
                    (-1605440, -944100, 79)
              else
                if i < 63 then
                  if i < 62 then
                    (-1605440, -597310, 79)
                  else
                    (-1605440, -250680, 79)
                else
                  if i < 64 then
                    (-1605440, 95950, 79)
                  else
                    if i < 65 then
                      (-1603900, 467940, 87)
                    else
                      (-1560350, 1009970, 87)
      else
        if i < 99 then
          if i < 82 then
            if i < 74 then
              if i < 70 then
                if i < 68 then
                  if i < 67 then
                    (-1518980, 1856160, 90)
                  else
                    (-1516390, -1858280, 90)
                else
                  if i < 69 then
                    (-1505620, -1463900, 90)
                  else
                    (-1505390, 1309860, 90)
              else
                if i < 72 then
                  if i < 71 then
                    (-1505390, 1656490, 90)
                  else
                    (-1505380, -1117410, 91)
                else
                  if i < 73 then
                    (-1505380, -770780, 91)
                  else
                    (-1505380, -423990, 91)
            else
              if i < 78 then
                if i < 76 then
                  if i < 75 then
                    (-1505380, -77360, 91)
                  else
                    (-1505380, 269270, 91)
                else
                  if i < 77 then
                    (-1503790, 641230, 100)
                  else
                    (-1477270, -1662010, 100)
              else
                if i < 80 then
                  if i < 79 then
                    (-1460200, 836550, 100)
                  else
                    (-1405360, 442610, 101)
                else
                  if i < 81 then
                    (-1405330, 1136550, 101)
                  else
                    (-1405330, 1483180, 101)
          else
            if i < 90 then
              if i < 86 then
                if i < 84 then
                  if i < 83 then
                    (-1405320, -1290730, 101)
                  else
                    (-1405320, -944100, 101)
                else
                  if i < 85 then
                    (-1405320, -597470, 101)
                  else
                    (-1405320, -250680, 101)
              else
                if i < 88 then
                  if i < 87 then
                    (-1405320, 95950, 101)
                  else
                    (-1358950, 1976330, 113)
                else
                  if i < 89 then
                    (-1332800, -1994060, 113)
                  else
                    (-1326850, -1794020, 113)
            else
              if i < 94 then
                if i < 92 then
                  if i < 91 then
                    (-1305390, -1465960, 114)
                  else
                    (-1305270, 615910, 114)
                else
                  if i < 93 then
                    (-1305270, 963230, 114)
                  else
                    (-1305270, 1309860, 114)
              else
                if i < 96 then
                  if i < 95 then
                    (-1305270, 1656490, 114)
                  else
                    (-1305250, -1117410, 114)
                else
                  if i < 97 then
                    (-1305250, -770780, 114)
                  else
                    if i < 98 then
                      (-1305250, -424150, 114)
                    else
                      (-1305250, -77360, 114)
        else
          if i < 116 then
            if i < 107 then
              if i < 103 then
                if i < 101 then
                  if i < 100 then
                    (-1305250, 269270, 114)
                  else
                    (-1205780, 789560, 125)
                else
                  if i < 102 then
                    (-1205200, 442600, 125)
                  else
                    (-1205200, 1136550, 125)
              else
                if i < 105 then
                  if i < 104 then
                    (-1205200, 1483180, 125)
                  else
                    (-1205200, 1829810, 125)
                else
                  if i < 106 then
                    (-1205190, -1290730, 125)
                  else
                    (-1205190, -944100, 125)
            else
              if i < 111 then
                if i < 109 then
                  if i < 108 then
                    (-1205190, -597470, 125)
                  else
                    (-1205190, -250830, 125)
                else
                  if i < 110 then
                    (-1205190, 95950, 125)
                  else
                    (-1196720, -1641980, 135)
              else
                if i < 113 then
                  if i < 112 then
                    (-1165050, 2025870, 138)
                  else
                    (-1161920, -2098230, 138)
                else
                  if i < 114 then
                    (-1109810, -1822280, 138)
                  else
                    if i < 115 then
                      (-1105140, 615910, 138)
                    else
                      (-1105140, 962540, 138)
          else
            if i < 124 then
              if i < 120 then
                if i < 118 then
                  if i < 117 then
                    (-1105140, 1309860, 138)
                  else
                    (-1105140, 1656490, 138)
                else
                  if i < 119 then
                    (-1105120, -1464050, 138)
                  else
                    (-1105120, -1117410, 138)
              else
                if i < 122 then
                  if i < 121 then
                    (-1105120, -770780, 138)
                  else
                    (-1105120, -424150, 138)
                else
                  if i < 123 then
                    (-1105120, -77520, 138)
                  else
                    (-1105120, 269270, 138)
            else
              if i < 128 then
                if i < 126 then
                  if i < 125 then
                    (-1024720, 2168550, 151)
                  else
                    (-1005160, 1835810, 151)
                else
                  if i < 127 then
                    (-1005070, 442600, 152)
                  else
                    (-1005070, 789230, 152)
              else
                if i < 130 then
                  if i < 129 then
                    (-1005070, 1135860, 152)
                  else
                    (-1005070, 1483180, 152)
                else
                  if i < 131 then
                    (-1005060, -1290730, 152)
                  else
                    if i < 132 then
                      (-1005060, -944100, 152)
                    else
                      (-1005060, -597470, 152)
    else
      if i < 200 then
        if i < 166 then
          if i < 149 then
            if i < 141 then
              if i < 137 then
                if i < 135 then
                  if i < 134 then
                    (-1005060, -250830, 152)
                  else
                    (-1005060, 95800, 152)
                else
                  if i < 136 then
                    (-996600, -1641980, 161)
                  else
                    (-993270, -1990490, 162)
              else
                if i < 139 then
                  if i < 138 then
                    (-977960, -2190030, 163)
                  else
                    (-905010, 615910, 164)
                else
                  if i < 140 then
                    (-905010, 962540, 164)
                  else
                    (-905010, 1309170, 164)
            else
              if i < 145 then
                if i < 143 then
                  if i < 142 then
                    (-905010, 1656490, 164)
                  else
                    (-905000, -1464050, 164)
                else
                  if i < 144 then
                    (-905000, -1117410, 164)
                  else
                    (-905000, -770780, 164)
              else
                if i < 147 then
                  if i < 146 then
                    (-905000, -424150, 164)
                  else
                    (-905000, -77520, 164)
                else
                  if i < 148 then
                    (-905000, 269110, 164)
                  else
                    (-904330, 2008680, 174)
          else
            if i < 157 then
              if i < 153 then
                if i < 151 then
                  if i < 150 then
                    (-896530, -1815300, 175)
                  else
                    (-840360, 2246430, 177)
                else
                  if i < 152 then
                    (-805120, 1829910, 178)
                  else
                    (-804950, 442440, 178)
              else
                if i < 155 then
                  if i < 154 then
                    (-804950, 789230, 178)
                  else
                    (-804950, 1135860, 178)
                else
                  if i < 156 then
                    (-804950, 1482490, 178)
                  else
                    (-804930, -1290730, 178)
            else
              if i < 161 then
                if i < 159 then
                  if i < 158 then
                    (-804930, -944100, 178)
                  else
                    (-804930, -597470, 178)
                else
                  if i < 160 then
                    (-804930, -250830, 178)
                  else
                    (-804930, 95800, 178)
              else
                if i < 163 then
                  if i < 162 then
                    (-796470, -1641980, 188)
                  else
                    (-793140, -1990490, 189)
                else
                  if i < 164 then
                    (-777830, -2190030, 190)
                  else
                    if i < 165 then
                      (-704880, 615750, 191)
                    else
                      (-704880, 962540, 191)
        else
          if i < 183 then
            if i < 174 then
              if i < 170 then
                if i < 168 then
                  if i < 167 then
                    (-704880, 1309170, 191)
                  else
                    (-704880, 1655810, 191)
                else
                  if i < 169 then
                    (-704870, -1464050, 191)
                  else
                    (-704870, -1117410, 191)
              else
                if i < 172 then
                  if i < 171 then
                    (-704870, -770780, 191)
                  else
                    (-704870, -424150, 191)
                else
                  if i < 173 then
                    (-704870, -77520, 191)
                  else
                    (-704870, 269110, 191)
            else
              if i < 178 then
                if i < 176 then
                  if i < 175 then
                    (-704290, 2002780, 201)
                  else
                    (-696400, -1815300, 202)
                else
                  if i < 177 then
                    (-647070, 2194560, 204)
                  else
                    (-622530, -2316270, 205)
              else
                if i < 180 then
                  if i < 179 then
                    (-604820, 442440, 205)
                  else
                    (-604820, 789070, 205)
                else
                  if i < 181 then
                    (-604820, 1135860, 205)
                  else
                    if i < 182 then
                      (-604820, 1482490, 205)
                    else
                      (-604820, 1829120, 205)
          else
            if i < 191 then
              if i < 187 then
                if i < 185 then
                  if i < 184 then
                    (-604800, -1290730, 205)
                  else
                    (-604800, -944100, 205)
                else
                  if i < 186 then
                    (-604800, -597470, 205)
                  else
                    (-604800, -250830, 205)
              else
                if i < 189 then
                  if i < 188 then
                    (-604800, 95800, 205)
                  else
                    (-596340, -1641980, 216)
                else
                  if i < 190 then
                    (-593010, -1990700, 217)
                  else
                    (-512850, 2343000, 219)
            else
              if i < 195 then
                if i < 193 then
                  if i < 192 then
                    (-504750, 615750, 219)
                  else
                    (-504750, 962390, 219)
                else
                  if i < 194 then
                    (-504750, 1309170, 219)
                  else
                    (-504750, 1655810, 219)
              else
                if i < 197 then
                  if i < 196 then
                    (-504740, -1464050, 219)
                  else
                    (-504740, -1117410, 219)
                else
                  if i < 198 then
                    (-504740, -770780, 219)
                  else
                    if i < 199 then
                      (-504740, -424150, 219)
                    else
                      (-504740, -77520, 219)
      else
        if i < 233 then
          if i < 216 then
            if i < 208 then
              if i < 204 then
                if i < 202 then
                  if i < 201 then
                    (-504740, 269110, 219)
                  else
                    (-504280, 2009630, 229)
                else
                  if i < 203 then
                    (-496280, -1815340, 231)
                  else
                    (-492770, -2163910, 232)
              else
                if i < 206 then
                  if i < 205 then
                    (-427270, -2360100, 232)
                  else
                    (-404690, 442440, 233)
                else
                  if i < 207 then
                    (-404690, 789070, 233)
                  else
                    (-404690, 1135700, 233)
            else
              if i < 212 then
                if i < 210 then
                  if i < 209 then
                    (-404690, 1482490, 233)
                  else
                    (-404690, 1829160, 233)
                else
                  if i < 211 then
                    (-404680, -1290730, 233)
                  else
                    (-404680, -944100, 233)
              else
                if i < 214 then
                  if i < 213 then
                    (-404680, -597470, 233)
                  else
                    (-404680, -250830, 233)
                else
                  if i < 215 then
                    (-404680, 95800, 233)
                  else
                    (-397920, 2179160, 244)
          else
            if i < 224 then
              if i < 220 then
                if i < 218 then
                  if i < 217 then
                    (-396210, -1641980, 245)
                  else
                    (-392880, -1990490, 246)
                else
                  if i < 219 then
                    (-315730, 2377590, 246)
                  else
                    (-304630, 615750, 248)
              else
                if i < 222 then
                  if i < 221 then
                    (-304630, 962390, 248)
                  else
                    (-304630, 1309020, 248)
                else
                  if i < 223 then
                    (-304630, 1655850, 248)
                  else
                    (-304610, -1464050, 248)
            else
              if i < 228 then
                if i < 226 then
                  if i < 225 then
                    (-304610, -1117410, 248)
                  else
                    (-304610, -770780, 248)
                else
                  if i < 227 then
                    (-304610, -424150, 248)
                  else
                    (-304610, -77520, 248)
              else
                if i < 230 then
                  if i < 229 then
                    (-304610, 269110, 248)
                  else
                    (-304280, 2002280, 258)
                else
                  if i < 231 then
                    (-297500, -2207750, 260)
                  else
                    if i < 232 then
                      (-296150, -1815300, 260)
                    else
                      (-212690, -2389020, 260)
        else
          if i < 250 then
            if i < 241 then
              if i < 237 then
                if i < 235 then
                  if i < 234 then
                    (-204560, 442440, 260)
                  else
                    (-204560, 789070, 260)
                else
                  if i < 236 then
                    (-204560, 1135700, 260)
                  else
                    (-204560, 1482330, 260)
              else
                if i < 239 then
                  if i < 238 then
                    (-204550, -1290730, 260)
                  else
                    (-204550, -944100, 260)
                else
                  if i < 240 then
                    (-204550, -597470, 260)
                  else
                    (-204550, -250830, 260)
            else
              if i < 245 then
                if i < 243 then
                  if i < 242 then
                    (-204550, 95800, 260)
                  else
                    (-200800, 2213760, 271)
                else
                  if i < 244 then
                    (-199350, 1831870, 272)
                  else
                    (-197620, -2034330, 274)
              else
                if i < 247 then
                  if i < 246 then
                    (-196080, -1641980, 274)
                  else
                    (-111260, 2395360, 274)
                else
                  if i < 248 then
                    (-107170, 2036880, 274)
                  else
                    if i < 249 then
                      (-104500, 615750, 275)
                    else
                      (-104500, 962390, 275)
          else
            if i < 258 then
              if i < 254 then
                if i < 252 then
                  if i < 251 then
                    (-104500, 1309020, 275)
                  else
                    (-104500, 1655650, 275)
                else
                  if i < 253 then
                    (-104480, -1464050, 275)
                  else
                    (-104480, -1117410, 275)
              else
                if i < 256 then
                  if i < 255 then
                    (-104480, -770780, 275)
                  else
                    (-104480, -424150, 275)
                else
                  if i < 257 then
                    (-104480, -77520, 275)
                  else
                    (-104480, 269110, 275)
            else
              if i < 262 then
                if i < 260 then
                  if i < 259 then
                    (-100880, -1859130, 285)
                  else
                    (-98110, -2224940, 286)
                else
                  if i < 261 then
                    (-4430, 442440, 288)
                  else
                    (-4430, 789070, 288)
              else
                if i < 264 then
                  if i < 263 then
                    (-4430, 1135700, 288)
                  else
                    (-4430, 1482330, 288)
                else
                  if i < 265 then
                    (-4420, -1290730, 288)
                  else
                    if i < 266 then
                      (-4420, -944100, 288)
                    else
                      (-4420, -597470, 288)
  else
    if i < 401 then
      if i < 334 then
        if i < 300 then
          if i < 283 then
            if i < 275 then
              if i < 271 then
                if i < 269 then
                  if i < 268 then
                    (-4420, -250830, 288)
                  else
                    (-4420, 95800, 288)
                else
                  if i < 270 then
                    (-1590, 1862580, 300)
                  else
                    (-1060, 2226150, 300)
              else
                if i < 273 then
                  if i < 272 then
                    (290, -1680540, 300)
                  else
                    (1580, -2398460, 301)
                else
                  if i < 274 then
                    (1770, -2051520, 301)
                  else
                    (92950, 2038970, 303)
            else
              if i < 279 then
                if i < 277 then
                  if i < 276 then
                    (95630, 615750, 304)
                  else
                    (95630, 962390, 304)
                else
                  if i < 278 then
                    (95630, 1309020, 304)
                  else
                    (95630, 1655650, 304)
              else
                if i < 281 then
                  if i < 280 then
                    (95650, -1464050, 304)
                  else
                    (95650, -1117410, 304)
                else
                  if i < 282 then
                    (95650, -770780, 304)
                  else
                    (95650, -424150, 304)
          else
            if i < 291 then
              if i < 287 then
                if i < 285 then
                  if i < 284 then
                    (95650, -77520, 304)
                  else
                    (95650, 269110, 304)
                else
                  if i < 286 then
                    (99200, -1854520, 314)
                  else
                    (102020, -2225360, 315)
              else
                if i < 289 then
                  if i < 288 then
                    (104480, 2396190, 316)
                  else
                    (195690, 442440, 317)
                else
                  if i < 290 then
                    (195690, 789070, 317)
                  else
                    (195690, 1135700, 317)
            else
              if i < 295 then
                if i < 293 then
                  if i < 292 then
                    (195690, 1482330, 317)
                  else
                    (195690, 1828970, 317)
                else
                  if i < 294 then
                    (195710, -1637360, 317)
                  else
                    (195710, -1290730, 317)
              else
                if i < 297 then
                  if i < 296 then
                    (195710, -944100, 317)
                  else
                    (195710, -597470, 317)
                else
                  if i < 298 then
                    (195710, -250830, 317)
                  else
                    if i < 299 then
                      (195710, 95800, 317)
                    else
                      (198340, 2209100, 329)
        else
          if i < 317 then
            if i < 308 then
              if i < 304 then
                if i < 302 then
                  if i < 301 then
                    (200410, -2027170, 329)
                  else
                    (219180, -2387990, 329)
                else
                  if i < 303 then
                    (290230, 2005360, 330)
                  else
                    (294610, -1811340, 330)
              else
                if i < 306 then
                  if i < 305 then
                    (295760, 615750, 330)
                  else
                    (295760, 962390, 330)
                else
                  if i < 307 then
                    (295760, 1309020, 330)
                  else
                    (295760, 1655650, 330)
            else
              if i < 312 then
                if i < 310 then
                  if i < 309 then
                    (295770, -1464050, 330)
                  else
                    (295770, -1117410, 330)
                else
                  if i < 311 then
                    (295770, -770780, 330)
                  else
                    (295770, -424150, 330)
              else
                if i < 314 then
                  if i < 313 then
                    (295770, -77520, 330)
                  else
                    (295770, 269110, 330)
                else
                  if i < 315 then
                    (300580, -2200420, 343)
                  else
                    if i < 316 then
                      (303880, 2379140, 344)
                    else
                      (395630, 2175490, 344)
          else
            if i < 325 then
              if i < 321 then
                if i < 319 then
                  if i < 318 then
                    (395820, 442440, 344)
                  else
                    (395820, 789070, 344)
                else
                  if i < 320 then
                    (395820, 1135700, 344)
                  else
                    (395820, 1482330, 344)
              else
                if i < 323 then
                  if i < 322 then
                    (395820, 1828970, 344)
                  else
                    (395830, -1983990, 344)
                else
                  if i < 324 then
                    (395840, -1637360, 344)
                  else
                    (395840, -1290730, 344)
            else
              if i < 329 then
                if i < 327 then
                  if i < 326 then
                    (395840, -944100, 344)
                  else
                    (395840, -597470, 344)
                else
                  if i < 328 then
                    (395840, -250830, 344)
                  else
                    (395840, 95800, 344)
              else
                if i < 331 then
                  if i < 330 then
                    (419310, -2361530, 357)
                  else
                    (495890, 615750, 358)
                else
                  if i < 332 then
                    (495890, 962390, 358)
                  else
                    if i < 333 then
                      (495890, 1309020, 358)
                    else
                      (495890, 1655650, 358)
      else
        if i < 367 then
          if i < 350 then
            if i < 342 then
              if i < 338 then
                if i < 336 then
                  if i < 335 then
                    (495890, 2002280, 358)
                  else
                    (495900, -1810680, 358)
                else
                  if i < 337 then
                    (495900, -1464050, 358)
                  else
                    (495900, -1117410, 358)
              else
                if i < 340 then
                  if i < 339 then
                    (495900, -770780, 358)
                  else
                    (495900, -424150, 358)
                else
                  if i < 341 then
                    (495900, -77520, 358)
                  else
                    (495900, 269110, 358)
            else
              if i < 346 then
                if i < 344 then
                  if i < 343 then
                    (496000, -2157240, 358)
                  else
                    (501170, 2345520, 369)
                else
                  if i < 345 then
                    (595950, 442440, 371)
                  else
                    (595950, 789070, 371)
              else
                if i < 348 then
                  if i < 347 then
                    (595950, 1135700, 371)
                  else
                    (595950, 1482330, 371)
                else
                  if i < 349 then
                    (595950, 1828970, 371)
                  else
                    (595970, -1637360, 371)
          else
            if i < 358 then
              if i < 354 then
                if i < 352 then
                  if i < 351 then
                    (595970, -1290730, 371)
                  else
                    (595970, -944100, 371)
                else
                  if i < 353 then
                    (595970, -597470, 371)
                  else
                    (595970, -250830, 371)
              else
                if i < 356 then
                  if i < 355 then
                    (595970, 95800, 371)
                  else
                    (596070, -1983930, 371)
                else
                  if i < 357 then
                    (614720, -2318350, 382)
                  else
                    (627520, 2190330, 383)
            else
              if i < 362 then
                if i < 360 then
                  if i < 359 then
                    (696010, 615750, 384)
                  else
                    (696010, 962390, 384)
                else
                  if i < 361 then
                    (696010, 1309020, 384)
                  else
                    (696010, 1655650, 384)
              else
                if i < 364 then
                  if i < 363 then
                    (696010, 2002280, 384)
                  else
                    (696030, -1464050, 385)
                else
                  if i < 365 then
                    (696030, -1117410, 385)
                  else
                    if i < 366 then
                      (696030, -770780, 385)
                    else
                      (696030, -424150, 385)
        else
          if i < 384 then
            if i < 375 then
              if i < 371 then
                if i < 369 then
                  if i < 368 then
                    (696030, -77520, 385)
                  else
                    (696030, 269110, 385)
                else
                  if i < 370 then
                    (708980, -1818700, 396)
                  else
                    (714790, -2145040, 397)
              else
                if i < 373 then
                  if i < 372 then
                    (796080, 442440, 397)
                  else
                    (796080, 789070, 397)
                else
                  if i < 374 then
                    (796080, 1135700, 397)
                  else
                    (796080, 1482330, 397)
            else
              if i < 379 then
                if i < 377 then
                  if i < 376 then
                    (796080, 1828970, 397)
                  else
                    (796090, -1638520, 397)
                else
                  if i < 378 then
                    (796090, -1290730, 397)
                  else
                    (796090, -944100, 397)
              else
                if i < 381 then
                  if i < 380 then
                    (796090, -597470, 397)
                  else
                    (796090, -250830, 397)
                else
                  if i < 382 then
                    (796090, 95800, 397)
                  else
                    if i < 383 then
                      (816890, 2255070, 409)
                    else
                      (867440, -2015090, 410)
          else
            if i < 392 then
              if i < 388 then
                if i < 386 then
                  if i < 385 then
                    (896020, 2009380, 411)
                  else
                    (896140, 615750, 412)
                else
                  if i < 387 then
                    (896140, 962390, 412)
                  else
                    (896140, 1309020, 412)
              else
                if i < 390 then
                  if i < 389 then
                    (896140, 1655650, 412)
                  else
                    (896150, -1465210, 412)
                else
                  if i < 391 then
                    (896160, -1117410, 412)
                  else
                    (896160, -770780, 412)
            else
              if i < 396 then
                if i < 394 then
                  if i < 393 then
                    (896160, -424150, 412)
                  else
                    (896160, -77520, 412)
                else
                  if i < 395 then
                    (896160, 269110, 412)
                  else
                    (898830, -2223680, 422)
              else
                if i < 398 then
                  if i < 397 then
                    (909110, -1818700, 422)
                  else
                    (996210, 442440, 423)
                else
                  if i < 399 then
                    (996210, 789070, 423)
                  else
                    if i < 400 then
                      (996210, 1135700, 423)
                    else
                      (996210, 1482330, 423)
    else
      if i < 468 then
        if i < 434 then
          if i < 417 then
            if i < 409 then
              if i < 405 then
                if i < 403 then
                  if i < 402 then
                    (996210, 1828970, 423)
                  else
                    (996220, -1638520, 423)
                else
                  if i < 404 then
                    (996220, -1291890, 423)
                  else
                    (996220, -944100, 423)
              else
                if i < 407 then
                  if i < 406 then
                    (996220, -597470, 423)
                  else
                    (996220, -250830, 423)
                else
                  if i < 408 then
                    (996220, 95800, 423)
                  else
                    (1002050, 2179120, 432)
            else
              if i < 413 then
                if i < 411 then
                  if i < 410 then
                    (1067240, -1941360, 435)
                  else
                    (1081080, -2141010, 435)
                else
                  if i < 412 then
                    (1096020, 2002420, 436)
                  else
                    (1096270, 615750, 436)
              else
                if i < 415 then
                  if i < 414 then
                    (1096270, 962390, 436)
                  else
                    (1096270, 1309020, 436)
                else
                  if i < 416 then
                    (1096270, 1655650, 436)
                  else
                    (1096290, -1117410, 436)
          else
            if i < 425 then
              if i < 421 then
                if i < 419 then
                  if i < 418 then
                    (1096290, -770780, 436)
                  else
                    (1096290, -424150, 436)
                else
                  if i < 420 then
                    (1096290, -77520, 436)
                  else
                    (1096290, 269110, 436)
              else
                if i < 423 then
                  if i < 422 then
                    (1096890, -1465350, 445)
                  else
                    (1196070, -1648980, 446)
                else
                  if i < 424 then
                    (1196330, 442440, 447)
                  else
                    (1196330, 789070, 447)
            else
              if i < 429 then
                if i < 427 then
                  if i < 426 then
                    (1196330, 1135700, 447)
                  else
                    (1196330, 1482330, 447)
                else
                  if i < 428 then
                    (1196340, -1290730, 447)
                  else
                    (1196350, -944100, 447)
              else
                if i < 431 then
                  if i < 430 then
                    (1196350, -597470, 447)
                  else
                    (1196350, -250830, 447)
                else
                  if i < 432 then
                    (1196350, 95800, 447)
                  else
                    if i < 433 then
                      (1210690, 1836910, 456)
                    else
                      (1241970, -1843780, 457)
        else
          if i < 451 then
            if i < 442 then
              if i < 438 then
                if i < 436 then
                  if i < 435 then
                    (1255810, -2043430, 457)
                  else
                    (1295510, 2018490, 460)
                else
                  if i < 437 then
                    (1296400, 615750, 460)
                  else
                    (1296400, 962390, 460)
              else
                if i < 440 then
                  if i < 439 then
                    (1296400, 1309020, 460)
                  else
                    (1296400, 1655650, 460)
                else
                  if i < 441 then
                    (1296410, -1117420, 460)
                  else
                    (1296410, -770780, 460)
            else
              if i < 446 then
                if i < 444 then
                  if i < 443 then
                    (1296410, -424150, 460)
                  else
                    (1296410, -77520, 460)
                else
                  if i < 445 then
                    (1296410, 269110, 460)
                  else
                    (1300090, -1478010, 467)
              else
                if i < 448 then
                  if i < 447 then
                    (1396130, -1302430, 471)
                  else
                    (1396460, 442440, 471)
                else
                  if i < 449 then
                    (1396460, 789070, 471)
                  else
                    if i < 450 then
                      (1396460, 1135700, 471)
                    else
                      (1396460, 1482330, 471)
          else
            if i < 459 then
              if i < 455 then
                if i < 453 then
                  if i < 452 then
                    (1396480, -944100, 471)
                  else
                    (1396480, -597470, 471)
                else
                  if i < 454 then
                    (1396480, -250830, 471)
                  else
                    (1396480, 95800, 471)
              else
                if i < 457 then
                  if i < 456 then
                    (1398050, -1718520, 478)
                  else
                    (1421790, -1931620, 478)
                else
                  if i < 458 then
                    (1459270, 1903460, 478)
                  else
                    (1490110, -1540820, 479)
            else
              if i < 463 then
                if i < 461 then
                  if i < 460 then
                    (1490160, 1705730, 479)
                  else
                    (1496530, 615750, 480)
                else
                  if i < 462 then
                    (1496530, 962390, 480)
                  else
                    (1496540, -1117410, 480)
              else
                if i < 465 then
                  if i < 464 then
                    (1496540, -770780, 480)
                  else
                    (1496540, -424150, 480)
                else
                  if i < 466 then
                    (1496540, -77520, 480)
                  else
                    if i < 467 then
                      (1496540, 269110, 480)
                    else
                      (1519940, 1324790, 487)
      else
        if i < 501 then
          if i < 484 then
            if i < 476 then
              if i < 472 then
                if i < 470 then
                  if i < 469 then
                    (1577870, -1806360, 489)
                  else
                    (1591390, 1527670, 490)
                else
                  if i < 471 then
                    (1595940, -1291110, 491)
                  else
                    (1596590, 442440, 491)
              else
                if i < 474 then
                  if i < 473 then
                    (1596590, 789070, 491)
                  else
                    (1596590, 1135700, 491)
                else
                  if i < 475 then
                    (1596610, -944100, 491)
                  else
                    (1596610, -597470, 491)
            else
              if i < 480 then
                if i < 478 then
                  if i < 477 then
                    (1596610, -250830, 491)
                  else
                    (1596610, 95800, 491)
                else
                  if i < 479 then
                    (1678540, -1473400, 499)
                  else
                    (1690250, 1701680, 499)
              else
                if i < 482 then
                  if i < 481 then
                    (1696650, 615750, 499)
                  else
                    (1696670, -770780, 499)
                else
                  if i < 483 then
                    (1696670, -424150, 499)
                  else
                    (1696670, -77520, 499)
          else
            if i < 492 then
              if i < 488 then
                if i < 486 then
                  if i < 485 then
                    (1696670, 269110, 499)
                  else
                    (1708220, -1124370, 504)
                else
                  if i < 487 then
                    (1712870, 972780, 504)
                  else
                    (1720840, 1375050, 505)
              else
                if i < 490 then
                  if i < 489 then
                    (1722970, -1668530, 506)
                  else
                    (1789970, 1187240, 508)
                else
                  if i < 491 then
                    (1795180, -1309880, 508)
                  else
                    (1796720, 442440, 509)
            else
              if i < 496 then
                if i < 494 then
                  if i < 493 then
                    (1796720, 789070, 509)
                  else
                    (1796730, -944100, 509)
                else
                  if i < 495 then
                    (1796730, -597470, 509)
                  else
                    (1796730, -250830, 509)
              else
                if i < 498 then
                  if i < 497 then
                    (1796730, 95800, 509)
                  else
                    (1826230, 1554840, 514)
                else
                  if i < 499 then
                    (1877780, -1492170, 515)
                  else
                    if i < 500 then
                      (1896800, -770780, 516)
                    else
                      (1896800, -424150, 516)
        else
          if i < 518 then
            if i < 509 then
              if i < 505 then
                if i < 503 then
                  if i < 502 then
                    (1896800, -77520, 516)
                  else
                    (1896800, 269110, 516)
                else
                  if i < 504 then
                    (1907730, -1144400, 519)
                  else
                    (1913970, 626260, 520)
              else
                if i < 507 then
                  if i < 506 then
                    (1920940, 1378550, 520)
                  else
                    (1948260, 1064790, 520)
                else
                  if i < 508 then
                    (1980910, 867340, 523)
                  else
                    (1995800, -964690, 523)
            else
              if i < 513 then
                if i < 511 then
                  if i < 510 then
                    (1996850, 442440, 524)
                  else
                    (1996860, -250830, 524)
                else
                  if i < 512 then
                    (1996860, 95800, 524)
                  else
                    (1998110, -1325410, 525)
              else
                if i < 515 then
                  if i < 514 then
                    (2011610, -605590, 526)
                  else
                    (2057640, 1232380, 527)
                else
                  if i < 516 then
                    (2095870, -791330, 529)
                  else
                    if i < 517 then
                      (2096930, -424150, 529)
                    else
                      (2099960, 706480, 530)
          else
            if i < 526 then
              if i < 522 then
                if i < 520 then
                  if i < 519 then
                    (2100640, -79720, 530)
                  else
                    (2107860, -1144360, 530)
                else
                  if i < 521 then
                    (2153220, 1056550, 531)
                  else
                    (2159820, 320310, 532)
              else
                if i < 524 then
                  if i < 523 then
                    (2180020, 523060, 533)
                  else
                    (2195930, -964650, 534)
                else
                  if i < 525 then
                    (2196990, 95690, 534)
                  else
                    (2200700, -253030, 535)
            else
              if i < 530 then
                if i < 528 then
                  if i < 527 then
                    (2233800, 873360, 535)
                  else
                    (2267980, -528030, 535)
                else
                  if i < 529 then
                    (2285510, -727390, 535)
                  else
                    (2298840, 684100, 535)
              else
                if i < 532 then
                  if i < 531 then
                    (2341540, 234100, 535)
                  else
                    (2358970, 433470, 535)
                else
                  if i < 533 then
                    (2371760, -356910, 535)
                  else
                    if i < 534 then
                      (2393260, -157940, 535)
                    else
                      (2398100, 42130, 535)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem pack25 : ∃ c : Fin 535 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ ≤ (25 : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let x (i : ℕ) : ℤ := (grid25 i).1
  let y (i : ℕ) : ℤ := (grid25 i).2.1
  let cut (i : ℕ) : ℕ := (grid25 i).2.2
  have sorted : Monotone (fun i : Fin 535 => x i.val) :=
    Fin.monotone_iff_le_succ.mpr (by decide +kernel)
  have cutoff : ∀ i : Fin 535, i.val < cut i.val ∧ cut i.val ≤ 535 := by decide +kernel
  have farCheck : ∀ i : Fin 535,
      (decide (535 ≤ cut i.val) || decide (2 * 100000 ≤ x (cut i.val) - x i.val)) = true := by
    decide +kernel
  have far : ∀ i : Fin 535, cut i.val < 535 → 2 * 100000 ≤ x (cut i.val) - x i.val := by
    intro i hi
    rcases Bool.or_eq_true_iff.mp (farCheck i) with beyond | clear
    · exact (not_le_of_gt hi (of_decide_eq_true beyond)).elim
    · exact of_decide_eq_true clear
  have nearCheck : ∀ i : Fin 535, ((List.range' (i.val + 1) (cut i.val - (i.val+1))).all fun j =>
      decide (4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2)) = true := by
    decide +kernel
  have near : ∀ i : Fin 535, ∀ j ∈ List.range' (i.val + 1) (cut i.val - (i.val + 1)),
      4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2 := by
    intro i j hj
    exact of_decide_eq_true (List.all_eq_true.mp (nearCheck i) j hj)
  exact packingOfFineGrid 25 535 (fun i => x i.val) (fun i => y i.val) (by decide)
    (by decide +kernel) (sepGrid 535 x y cut sorted cutoff far near)


private def grid26 (i : ℕ) : ℤ × ℤ × ℕ :=
  if i < 290 then
    if i < 145 then
      if i < 72 then
        if i < 36 then
          if i < 18 then
            if i < 9 then
              if i < 4 then
                if i < 2 then
                  if i < 1 then
                    (-2491980, -164070, 13)
                  else
                    (-2488020, 215910, 13)
                else
                  if i < 3 then
                    (-2470830, -363160, 13)
                  else
                    (-2462730, 414520, 13)
              else
                if i < 6 then
                  if i < 5 then
                    (-2426890, 25260, 15)
                  else
                    (-2402440, -682020, 15)
                else
                  if i < 7 then
                    (-2400700, 688140, 16)
                  else
                    if i < 8 then
                      (-2340090, -872270, 22)
                    else
                      (-2323040, -498230, 23)
            else
              if i < 13 then
                if i < 11 then
                  if i < 10 then
                    (-2300590, 861530, 23)
                  else
                    (-2292400, 519740, 23)
                else
                  if i < 12 then
                    (-2291990, -173570, 24)
                  else
                    (-2291990, 173210, 24)
              else
                if i < 15 then
                  if i < 14 then
                    (-2262180, 1058020, 29)
                  else
                    (-2244140, -1047990, 31)
                else
                  if i < 16 then
                    (-2202300, -687290, 32)
                  else
                    if i < 17 then
                      (-2192300, 693130, 33)
                    else
                      (-2191890, -346960, 33)
          else
            if i < 27 then
              if i < 22 then
                if i < 20 then
                  if i < 19 then
                    (-2191890, -180, 33)
                  else
                    (-2191890, 346590, 33)
                else
                  if i < 21 then
                    (-2171000, -1234370, 37)
                  else
                    (-2170160, 1235830, 38)
              else
                if i < 24 then
                  if i < 23 then
                    (-2139400, -877360, 39)
                  else
                    (-2092190, 866520, 41)
                else
                  if i < 25 then
                    (-2091780, -520340, 42)
                  else
                    if i < 26 then
                      (-2091780, -173570, 42)
                    else
                      (-2091780, 173210, 42)
            else
              if i < 31 then
                if i < 29 then
                  if i < 28 then
                    (-2091780, 519980, 42)
                  else
                    (-2065140, -1404300, 47)
                else
                  if i < 30 then
                    (-2062080, 1064450, 47)
                  else
                    (-2052580, 1397870, 47)
              else
                if i < 33 then
                  if i < 32 then
                    (-2009000, -1029280, 51)
                  else
                    (-2002250, -699840, 52)
                else
                  if i < 34 then
                    (-1991680, -346960, 52)
                  else
                    if i < 35 then
                      (-1991680, -180, 52)
                    else
                      (-1991680, 346590, 52)
        else
          if i < 54 then
            if i < 45 then
              if i < 40 then
                if i < 38 then
                  if i < 37 then
                    (-1991680, 693370, 52)
                  else
                    (-1970970, -1225840, 58)
                else
                  if i < 39 then
                    (-1944870, 1566640, 58)
                  else
                    (-1924860, -1547150, 59)
              else
                if i < 42 then
                  if i < 41 then
                    (-1913610, 1198780, 61)
                  else
                    (-1891930, 866960, 61)
                else
                  if i < 43 then
                    (-1891570, -867120, 61)
                  else
                    if i < 44 then
                      (-1891570, -520340, 61)
                    else
                      (-1891570, -173570, 61)
            else
              if i < 49 then
                if i < 47 then
                  if i < 46 then
                    (-1891570, 173210, 61)
                  else
                    (-1891570, 519980, 61)
                else
                  if i < 48 then
                    (-1852000, 1389270, 68)
                  else
                    (-1825050, -1362930, 68)
              else
                if i < 51 then
                  if i < 50 then
                    (-1815520, -1714870, 68)
                  else
                    (-1813130, 1717400, 69)
                else
                  if i < 52 then
                    (-1808270, -1050910, 70)
                  else
                    if i < 53 then
                      (-1791470, -693730, 72)
                    else
                      (-1791470, -346960, 72)
          else
            if i < 63 then
              if i < 58 then
                if i < 56 then
                  if i < 55 then
                    (-1791470, -180, 72)
                  else
                    (-1791470, 346590, 72)
                else
                  if i < 57 then
                    (-1791470, 693370, 72)
                  else
                    (-1791470, 1040140, 72)
              else
                if i < 60 then
                  if i < 59 then
                    (-1724940, -1536320, 81)
                  else
                    (-1720260, 1540030, 81)
                else
                  if i < 61 then
                    (-1715490, 1229830, 81)
                  else
                    if i < 62 then
                      (-1691360, -1213890, 81)
                    else
                      (-1691360, -867120, 81)
            else
              if i < 67 then
                if i < 65 then
                  if i < 64 then
                    (-1691360, -520340, 81)
                  else
                    (-1691360, -173570, 81)
                else
                  if i < 66 then
                    (-1691360, 173210, 81)
                  else
                    (-1691360, 519980, 81)
              else
                if i < 69 then
                  if i < 68 then
                    (-1691360, 866760, 81)
                  else
                    (-1615330, -1717720, 93)
                else
                  if i < 70 then
                    (-1612920, 1719230, 94)
                  else
                    if i < 71 then
                      (-1600200, -1917360, 95)
                    else
                      (-1598340, 1918900, 95)
      else
        if i < 108 then
          if i < 90 then
            if i < 81 then
              if i < 76 then
                if i < 74 then
                  if i < 73 then
                    (-1591260, -1387280, 95)
                  else
                    (-1591260, -1040510, 95)
                else
                  if i < 75 then
                    (-1591260, -693730, 95)
                  else
                    (-1591260, -346960, 95)
              else
                if i < 78 then
                  if i < 77 then
                    (-1591260, -180, 95)
                  else
                    (-1591260, 346590, 95)
                else
                  if i < 79 then
                    (-1591260, 693370, 95)
                  else
                    if i < 80 then
                      (-1591260, 1040140, 95)
                    else
                      (-1591260, 1386920, 95)
            else
              if i < 85 then
                if i < 83 then
                  if i < 82 then
                    (-1491150, -1560670, 104)
                  else
                    (-1491150, -1213890, 104)
                else
                  if i < 84 then
                    (-1491150, -867120, 104)
                  else
                    (-1491150, -520340, 104)
              else
                if i < 87 then
                  if i < 86 then
                    (-1491150, -173570, 104)
                  else
                    (-1491150, 173210, 104)
                else
                  if i < 88 then
                    (-1491150, 519980, 104)
                  else
                    if i < 89 then
                      (-1491150, 866760, 104)
                    else
                      (-1491150, 1213530, 104)
          else
            if i < 99 then
              if i < 94 then
                if i < 92 then
                  if i < 91 then
                    (-1491150, 1560300, 104)
                  else
                    (-1441470, -2039380, 118)
                else
                  if i < 93 then
                    (-1439490, 2040770, 118)
                  else
                    (-1414490, -1746410, 118)
              else
                if i < 96 then
                  if i < 95 then
                    (-1409450, 1743920, 118)
                  else
                    (-1391050, -1387280, 118)
                else
                  if i < 97 then
                    (-1391050, -1040510, 118)
                  else
                    if i < 98 then
                      (-1391050, -693730, 118)
                    else
                      (-1391050, -346960, 118)
            else
              if i < 103 then
                if i < 101 then
                  if i < 100 then
                    (-1391050, -180, 118)
                  else
                    (-1391050, 346590, 118)
                else
                  if i < 102 then
                    (-1391050, 693370, 118)
                  else
                    (-1391050, 1040140, 118)
              else
                if i < 105 then
                  if i < 104 then
                    (-1391050, 1386920, 118)
                  else
                    (-1290940, -1560670, 131)
                else
                  if i < 106 then
                    (-1290940, -1213890, 131)
                  else
                    if i < 107 then
                      (-1290940, -867120, 131)
                    else
                      (-1290940, -520340, 131)
        else
          if i < 126 then
            if i < 117 then
              if i < 112 then
                if i < 110 then
                  if i < 109 then
                    (-1290940, -173570, 131)
                  else
                    (-1290940, 173210, 131)
                else
                  if i < 111 then
                    (-1290940, 519980, 131)
                  else
                    (-1290940, 866760, 131)
              else
                if i < 114 then
                  if i < 113 then
                    (-1290940, 1213530, 131)
                  else
                    (-1290940, 1560300, 131)
                else
                  if i < 115 then
                    (-1290810, -1907520, 132)
                  else
                    if i < 116 then
                      (-1289950, 1907650, 143)
                    else
                      (-1251950, -2103920, 143)
            else
              if i < 121 then
                if i < 119 then
                  if i < 118 then
                    (-1249430, 2103720, 143)
                  else
                    (-1190840, -1734050, 143)
                else
                  if i < 120 then
                    (-1190840, -1387280, 143)
                  else
                    (-1190840, -1040510, 143)
              else
                if i < 123 then
                  if i < 122 then
                    (-1190840, -693730, 143)
                  else
                    (-1190840, -346960, 143)
                else
                  if i < 124 then
                    (-1190840, -180, 143)
                  else
                    if i < 125 then
                      (-1190840, 346590, 143)
                    else
                      (-1190840, 693370, 143)
          else
            if i < 135 then
              if i < 130 then
                if i < 128 then
                  if i < 127 then
                    (-1190840, 1040140, 143)
                  else
                    (-1190840, 1386920, 143)
                else
                  if i < 129 then
                    (-1190840, 1733690, 143)
                  else
                    (-1104810, -2239700, 158)
              else
                if i < 132 then
                  if i < 131 then
                    (-1103220, 2240490, 158)
                  else
                    (-1090890, -1921070, 158)
                else
                  if i < 133 then
                    (-1090730, -1560670, 158)
                  else
                    if i < 134 then
                      (-1090730, -1213890, 158)
                    else
                      (-1090730, -867120, 158)
            else
              if i < 140 then
                if i < 137 then
                  if i < 136 then
                    (-1090730, -520340, 158)
                  else
                    (-1090730, -173570, 158)
                else
                  if i < 138 then
                    (-1090730, 173210, 158)
                  else
                    if i < 139 then
                      (-1090730, 519980, 158)
                    else
                      (-1090730, 866760, 158)
              else
                if i < 142 then
                  if i < 141 then
                    (-1090730, 1213530, 158)
                  else
                    (-1090730, 1560300, 158)
                else
                  if i < 143 then
                    (-1090150, 1922630, 170)
                  else
                    if i < 144 then
                      (-990630, -1734050, 170)
                    else
                      (-990630, -1387280, 170)
    else
      if i < 217 then
        if i < 181 then
          if i < 163 then
            if i < 154 then
              if i < 149 then
                if i < 147 then
                  if i < 146 then
                    (-990630, -1040510, 170)
                  else
                    (-990630, -693730, 170)
                else
                  if i < 148 then
                    (-990630, -346960, 170)
                  else
                    (-990630, -180, 170)
              else
                if i < 151 then
                  if i < 150 then
                    (-990630, 346590, 170)
                  else
                    (-990630, 693370, 170)
                else
                  if i < 152 then
                    (-990630, 1040140, 170)
                  else
                    if i < 153 then
                      (-990630, 1386920, 170)
                    else
                      (-990630, 1733690, 170)
            else
              if i < 158 then
                if i < 156 then
                  if i < 155 then
                    (-971030, -2090750, 181)
                  else
                    (-970430, 2090650, 182)
                else
                  if i < 157 then
                    (-921850, -2321010, 185)
                  else
                    (-920200, 2321660, 185)
              else
                if i < 160 then
                  if i < 159 then
                    (-890520, -1907440, 185)
                  else
                    (-890520, -1560670, 185)
                else
                  if i < 161 then
                    (-890520, -1213890, 185)
                  else
                    if i < 162 then
                      (-890520, -867120, 185)
                    else
                      (-890520, -520340, 185)
          else
            if i < 172 then
              if i < 167 then
                if i < 165 then
                  if i < 164 then
                    (-890520, -173570, 185)
                  else
                    (-890520, 173210, 185)
                else
                  if i < 166 then
                    (-890520, 519980, 185)
                  else
                    (-890520, 866760, 185)
              else
                if i < 169 then
                  if i < 168 then
                    (-890520, 1213530, 185)
                  else
                    (-890520, 1560300, 185)
                else
                  if i < 170 then
                    (-890520, 1907080, 185)
                  else
                    if i < 171 then
                      (-790420, -1734050, 197)
                    else
                      (-790420, -1387280, 197)
            else
              if i < 176 then
                if i < 174 then
                  if i < 173 then
                    (-790420, -1040510, 197)
                  else
                    (-790420, -693730, 197)
                else
                  if i < 175 then
                    (-790420, -346960, 197)
                  else
                    (-790420, -180, 197)
              else
                if i < 178 then
                  if i < 177 then
                    (-790420, 346590, 197)
                  else
                    (-790420, 693370, 197)
                else
                  if i < 179 then
                    (-790420, 1040140, 197)
                  else
                    if i < 180 then
                      (-790420, 1386920, 197)
                    else
                      (-790420, 1733690, 197)
        else
          if i < 199 then
            if i < 190 then
              if i < 185 then
                if i < 183 then
                  if i < 182 then
                    (-770820, -2090750, 210)
                  else
                    (-770220, 2090650, 211)
                else
                  if i < 184 then
                    (-724800, -2285600, 212)
                  else
                    (-723320, 2285290, 212)
              else
                if i < 187 then
                  if i < 186 then
                    (-690310, -1907440, 212)
                  else
                    (-690310, -1560670, 212)
                else
                  if i < 188 then
                    (-690310, -1213890, 212)
                  else
                    if i < 189 then
                      (-690310, -867120, 212)
                    else
                      (-690310, -520340, 212)
            else
              if i < 194 then
                if i < 192 then
                  if i < 191 then
                    (-690310, -173570, 212)
                  else
                    (-690310, 173210, 212)
                else
                  if i < 193 then
                    (-690310, 519980, 212)
                  else
                    (-690310, 866760, 212)
              else
                if i < 196 then
                  if i < 195 then
                    (-690310, 1213530, 212)
                  else
                    (-690310, 1560300, 212)
                else
                  if i < 197 then
                    (-690310, 1907080, 212)
                  else
                    if i < 198 then
                      (-590210, -1734050, 226)
                    else
                      (-590210, -1387280, 226)
          else
            if i < 208 then
              if i < 203 then
                if i < 201 then
                  if i < 200 then
                    (-590210, -1040510, 226)
                  else
                    (-590210, -693730, 226)
                else
                  if i < 202 then
                    (-590210, -346960, 226)
                  else
                    (-590210, -180, 226)
              else
                if i < 205 then
                  if i < 204 then
                    (-590210, 346590, 226)
                  else
                    (-590210, 693370, 226)
                else
                  if i < 206 then
                    (-590210, 1040140, 226)
                  else
                    if i < 207 then
                      (-590210, 1386920, 226)
                    else
                      (-590210, 1733690, 226)
            else
              if i < 212 then
                if i < 210 then
                  if i < 209 then
                    (-584160, -2428090, 238)
                  else
                    (-583220, 2428320, 239)
                else
                  if i < 211 then
                    (-570480, -2090990, 239)
                  else
                    (-569820, 2091800, 239)
              else
                if i < 214 then
                  if i < 213 then
                    (-490100, -1907490, 241)
                  else
                    (-490100, -1560670, 241)
                else
                  if i < 215 then
                    (-490100, -1213890, 241)
                  else
                    if i < 216 then
                      (-490100, -867120, 241)
                    else
                      (-490100, -520340, 241)
      else
        if i < 253 then
          if i < 235 then
            if i < 226 then
              if i < 221 then
                if i < 219 then
                  if i < 218 then
                    (-490100, -173570, 241)
                  else
                    (-490100, 173210, 241)
                else
                  if i < 220 then
                    (-490100, 519980, 241)
                  else
                    (-490100, 866760, 241)
              else
                if i < 223 then
                  if i < 222 then
                    (-490100, 1213530, 241)
                  else
                    (-490100, 1560300, 241)
                else
                  if i < 224 then
                    (-490100, 1907990, 241)
                  else
                    if i < 225 then
                      (-466100, -2266400, 253)
                    else
                      (-465720, 2266210, 254)
            else
              if i < 230 then
                if i < 228 then
                  if i < 227 then
                    (-389990, -1734050, 255)
                  else
                    (-389990, -1387280, 255)
                else
                  if i < 229 then
                    (-389990, -1040510, 255)
                  else
                    (-389990, -693730, 255)
              else
                if i < 232 then
                  if i < 231 then
                    (-389990, -346960, 255)
                  else
                    (-389990, -180, 255)
                else
                  if i < 233 then
                    (-389990, 346590, 255)
                  else
                    if i < 234 then
                      (-389990, 693370, 255)
                    else
                      (-389990, 1040140, 255)
          else
            if i < 244 then
              if i < 239 then
                if i < 237 then
                  if i < 236 then
                    (-389990, 1386920, 255)
                  else
                    (-389990, 1733690, 255)
                else
                  if i < 238 then
                    (-385570, -2454460, 268)
                  else
                    (-383860, 2449210, 268)
              else
                if i < 241 then
                  if i < 240 then
                    (-368580, -2091540, 268)
                  else
                    (-368360, 2091270, 269)
                else
                  if i < 242 then
                    (-289890, -1907440, 270)
                  else
                    if i < 243 then
                      (-289890, -1560670, 270)
                    else
                      (-289890, -1213890, 270)
            else
              if i < 248 then
                if i < 246 then
                  if i < 245 then
                    (-289890, -867120, 270)
                  else
                    (-289890, -520340, 270)
                else
                  if i < 247 then
                    (-289890, -173570, 270)
                  else
                    (-289890, 173210, 270)
              else
                if i < 250 then
                  if i < 249 then
                    (-289890, 519980, 270)
                  else
                    (-289890, 866760, 270)
                else
                  if i < 251 then
                    (-289890, 1213530, 270)
                  else
                    if i < 252 then
                      (-289890, 1560300, 270)
                    else
                      (-289890, 1907080, 270)
        else
          if i < 271 then
            if i < 262 then
              if i < 257 then
                if i < 255 then
                  if i < 254 then
                    (-265890, -2266400, 284)
                  else
                    (-265510, 2266210, 284)
                else
                  if i < 256 then
                    (-189780, -1734050, 284)
                  else
                    (-189780, -1387280, 284)
              else
                if i < 259 then
                  if i < 258 then
                    (-189780, -1040510, 284)
                  else
                    (-189780, -693730, 284)
                else
                  if i < 260 then
                    (-189780, -346960, 284)
                  else
                    if i < 261 then
                      (-189780, -180, 284)
                    else
                      (-189780, 346590, 284)
            else
              if i < 266 then
                if i < 264 then
                  if i < 263 then
                    (-189780, 693370, 284)
                  else
                    (-189780, 1040140, 284)
                else
                  if i < 265 then
                    (-189780, 1386920, 284)
                  else
                    (-189780, 1733690, 284)
              else
                if i < 268 then
                  if i < 267 then
                    (-188520, -2490230, 295)
                  else
                    (-187910, 2490290, 295)
                else
                  if i < 269 then
                    (-168370, -2091540, 299)
                  else
                    if i < 270 then
                      (-168150, 2091270, 299)
                    else
                      (-89680, -1907440, 299)
          else
            if i < 280 then
              if i < 275 then
                if i < 273 then
                  if i < 272 then
                    (-89680, -1560670, 299)
                  else
                    (-89680, -1213890, 299)
                else
                  if i < 274 then
                    (-89680, -867120, 299)
                  else
                    (-89680, -520340, 299)
              else
                if i < 277 then
                  if i < 276 then
                    (-89680, -173570, 299)
                  else
                    (-89680, 173210, 299)
                else
                  if i < 278 then
                    (-89680, 519980, 299)
                  else
                    if i < 279 then
                      (-89680, 866760, 299)
                    else
                      (-89680, 1213530, 299)
            else
              if i < 285 then
                if i < 282 then
                  if i < 281 then
                    (-89680, 1560300, 299)
                  else
                    (-89680, 1907080, 299)
                else
                  if i < 283 then
                    (-74550, -2325340, 311)
                  else
                    if i < 284 then
                      (-74260, 2325420, 312)
                    else
                      (10430, -1734050, 313)
              else
                if i < 287 then
                  if i < 286 then
                    (10430, -1387280, 313)
                  else
                    (10430, -1040510, 313)
                else
                  if i < 288 then
                    (10430, -693730, 313)
                  else
                    if i < 289 then
                      (10430, -346960, 313)
                    else
                      (10430, -180, 313)
  else
    if i < 435 then
      if i < 362 then
        if i < 326 then
          if i < 308 then
            if i < 299 then
              if i < 294 then
                if i < 292 then
                  if i < 291 then
                    (10430, 346590, 313)
                  else
                    (10430, 693370, 313)
                else
                  if i < 293 then
                    (10430, 1040140, 313)
                  else
                    (10430, 1386920, 313)
              else
                if i < 296 then
                  if i < 295 then
                    (10430, 1733690, 313)
                  else
                    (22970, -2150480, 326)
                else
                  if i < 297 then
                    (23110, 2150480, 326)
                  else
                    if i < 298 then
                      (28120, -2497220, 326)
                    else
                      (28560, 2497210, 326)
            else
              if i < 303 then
                if i < 301 then
                  if i < 300 then
                    (110530, -1907490, 328)
                  else
                    (110530, -1560670, 328)
                else
                  if i < 302 then
                    (110530, -1213890, 328)
                  else
                    (110530, -867120, 328)
              else
                if i < 305 then
                  if i < 304 then
                    (110530, -520340, 328)
                  else
                    (110530, -173570, 328)
                else
                  if i < 306 then
                    (110530, 173210, 328)
                  else
                    if i < 307 then
                      (110530, 519980, 328)
                    else
                      (110530, 866760, 328)
          else
            if i < 317 then
              if i < 312 then
                if i < 310 then
                  if i < 309 then
                    (110530, 1213530, 328)
                  else
                    (110530, 1560300, 328)
                else
                  if i < 311 then
                    (110530, 1907140, 328)
                  else
                    (125640, -2322360, 342)
              else
                if i < 314 then
                  if i < 313 then
                    (125930, 2322270, 342)
                  else
                    (210640, -1734050, 342)
                else
                  if i < 315 then
                    (210640, -1387280, 342)
                  else
                    if i < 316 then
                      (210640, -1040510, 342)
                    else
                      (210640, -693730, 342)
            else
              if i < 321 then
                if i < 319 then
                  if i < 318 then
                    (210640, -346960, 342)
                  else
                    (210640, -180, 342)
                else
                  if i < 320 then
                    (210640, 346590, 342)
                  else
                    (210640, 693370, 342)
              else
                if i < 323 then
                  if i < 322 then
                    (210640, 1040140, 342)
                  else
                    (210640, 1386920, 342)
                else
                  if i < 324 then
                    (210640, 1733690, 342)
                  else
                    if i < 325 then
                      (210680, -2080860, 342)
                    else
                      (210690, 2080500, 342)
        else
          if i < 344 then
            if i < 335 then
              if i < 330 then
                if i < 328 then
                  if i < 327 then
                    (241730, 2485620, 357)
                  else
                    (241760, -2485630, 357)
                else
                  if i < 329 then
                    (310740, -1907440, 357)
                  else
                    (310740, -1560670, 357)
              else
                if i < 332 then
                  if i < 331 then
                    (310740, -1213890, 357)
                  else
                    (310740, -867120, 357)
                else
                  if i < 333 then
                    (310740, -520340, 357)
                  else
                    if i < 334 then
                      (310740, -173570, 357)
                    else
                      (310740, 173210, 357)
            else
              if i < 339 then
                if i < 337 then
                  if i < 336 then
                    (310740, 519980, 357)
                  else
                    (310740, 866760, 357)
                else
                  if i < 338 then
                    (310740, 1213530, 357)
                  else
                    (310740, 1560300, 357)
              else
                if i < 341 then
                  if i < 340 then
                    (310740, 1907080, 357)
                  else
                    (314680, -2256440, 369)
                else
                  if i < 342 then
                    (314920, 2256200, 370)
                  else
                    if i < 343 then
                      (410850, -1734050, 371)
                    else
                      (410850, -1387280, 371)
          else
            if i < 353 then
              if i < 348 then
                if i < 346 then
                  if i < 345 then
                    (410850, -1040510, 371)
                  else
                    (410850, -693730, 371)
                else
                  if i < 347 then
                    (410850, -346960, 371)
                  else
                    (410850, -180, 371)
              else
                if i < 350 then
                  if i < 349 then
                    (410850, 346590, 371)
                  else
                    (410850, 693370, 371)
                else
                  if i < 351 then
                    (410850, 1040140, 371)
                  else
                    if i < 352 then
                      (410850, 1386920, 371)
                    else
                      (410850, 1733690, 371)
            else
              if i < 357 then
                if i < 355 then
                  if i < 354 then
                    (410890, -2080860, 371)
                  else
                    (410900, 2080500, 371)
                else
                  if i < 356 then
                    (439070, -2451610, 386)
                  else
                    (440030, 2457980, 386)
              else
                if i < 359 then
                  if i < 358 then
                    (510950, -1907440, 386)
                  else
                    (510950, -1560670, 386)
                else
                  if i < 360 then
                    (510950, -1213890, 386)
                  else
                    if i < 361 then
                      (510950, -867120, 386)
                    else
                      (510950, -520340, 386)
      else
        if i < 398 then
          if i < 380 then
            if i < 371 then
              if i < 366 then
                if i < 364 then
                  if i < 363 then
                    (510950, -173570, 386)
                  else
                    (510950, 173210, 386)
                else
                  if i < 365 then
                    (510950, 519980, 386)
                  else
                    (510950, 866760, 386)
              else
                if i < 368 then
                  if i < 367 then
                    (510950, 1213530, 386)
                  else
                    (510950, 1560300, 386)
                else
                  if i < 369 then
                    (510950, 1907080, 386)
                  else
                    if i < 370 then
                      (514890, -2256440, 398)
                    else
                      (515130, 2256200, 398)
            else
              if i < 375 then
                if i < 373 then
                  if i < 372 then
                    (611060, -1734050, 400)
                  else
                    (611060, -1387280, 400)
                else
                  if i < 374 then
                    (611060, -1040510, 400)
                  else
                    (611060, -693730, 400)
              else
                if i < 377 then
                  if i < 376 then
                    (611060, -346960, 400)
                  else
                    (611060, -180, 400)
                else
                  if i < 378 then
                    (611060, 346590, 400)
                  else
                    if i < 379 then
                      (611060, 693370, 400)
                    else
                      (611060, 1040140, 400)
          else
            if i < 389 then
              if i < 384 then
                if i < 382 then
                  if i < 381 then
                    (611060, 1386920, 400)
                  else
                    (611060, 1733690, 400)
                else
                  if i < 383 then
                    (611100, -2080860, 400)
                  else
                    (611110, 2080500, 400)
              else
                if i < 386 then
                  if i < 385 then
                    (637560, 2414620, 413)
                  else
                    (637650, -2414600, 413)
                else
                  if i < 387 then
                    (711160, -1907440, 413)
                  else
                    if i < 388 then
                      (711160, -1560670, 413)
                    else
                      (711160, -1213890, 413)
            else
              if i < 393 then
                if i < 391 then
                  if i < 390 then
                    (711160, -867120, 413)
                  else
                    (711160, -520340, 413)
                else
                  if i < 392 then
                    (711160, -173570, 413)
                  else
                    (711160, 173210, 413)
              else
                if i < 395 then
                  if i < 394 then
                    (711160, 519980, 413)
                  else
                    (711160, 866760, 413)
                else
                  if i < 396 then
                    (711160, 1213530, 413)
                  else
                    if i < 397 then
                      (711160, 1560300, 413)
                    else
                      (711160, 1907080, 413)
        else
          if i < 416 then
            if i < 407 then
              if i < 402 then
                if i < 400 then
                  if i < 399 then
                    (784780, 2278940, 426)
                  else
                    (785290, -2279370, 427)
                else
                  if i < 401 then
                    (811270, -1734050, 427)
                  else
                    (811270, -1387280, 427)
              else
                if i < 404 then
                  if i < 403 then
                    (811270, -1040510, 427)
                  else
                    (811270, -693730, 427)
                else
                  if i < 405 then
                    (811270, -346960, 427)
                  else
                    if i < 406 then
                      (811270, -180, 427)
                    else
                      (811270, 346590, 427)
            else
              if i < 411 then
                if i < 409 then
                  if i < 408 then
                    (811270, 693370, 427)
                  else
                    (811270, 1040140, 427)
                else
                  if i < 410 then
                    (811270, 1386920, 427)
                  else
                    (811270, 1733690, 427)
              else
                if i < 413 then
                  if i < 412 then
                    (811310, -2080860, 427)
                  else
                    (811320, 2080500, 427)
                else
                  if i < 414 then
                    (911370, -1907440, 440)
                  else
                    if i < 415 then
                      (911370, -1560670, 440)
                    else
                      (911370, -1213890, 440)
          else
            if i < 425 then
              if i < 420 then
                if i < 418 then
                  if i < 417 then
                    (911370, -867120, 440)
                  else
                    (911370, -520340, 440)
                else
                  if i < 419 then
                    (911370, -173570, 440)
                  else
                    (911370, 173210, 440)
              else
                if i < 422 then
                  if i < 421 then
                    (911370, 519980, 440)
                  else
                    (911370, 866760, 440)
                else
                  if i < 423 then
                    (911370, 1213530, 440)
                  else
                    if i < 424 then
                      (911370, 1560300, 440)
                    else
                      (911370, 1907080, 440)
            else
              if i < 430 then
                if i < 427 then
                  if i < 426 then
                    (984330, 2295210, 454)
                  else
                    (984890, -2294970, 454)
                else
                  if i < 428 then
                    (1011480, -1734050, 454)
                  else
                    if i < 429 then
                      (1011480, -1387280, 454)
                    else
                      (1011480, -1040510, 454)
              else
                if i < 432 then
                  if i < 431 then
                    (1011480, -693730, 454)
                  else
                    (1011480, -346960, 454)
                else
                  if i < 433 then
                    (1011480, -180, 454)
                  else
                    if i < 434 then
                      (1011480, 346590, 454)
                    else
                      (1011480, 693370, 454)
    else
      if i < 507 then
        if i < 471 then
          if i < 453 then
            if i < 444 then
              if i < 439 then
                if i < 437 then
                  if i < 436 then
                    (1011480, 1040140, 454)
                  else
                    (1011480, 1386920, 454)
                else
                  if i < 438 then
                    (1011480, 1733690, 454)
                  else
                    (1011520, -2080800, 454)
              else
                if i < 441 then
                  if i < 440 then
                    (1011530, 2080440, 454)
                  else
                    (1111580, -1560670, 465)
                else
                  if i < 442 then
                    (1111580, -1213890, 465)
                  else
                    if i < 443 then
                      (1111580, -867120, 465)
                    else
                      (1111580, -520340, 465)
            else
              if i < 448 then
                if i < 446 then
                  if i < 445 then
                    (1111580, -173570, 465)
                  else
                    (1111580, 173210, 465)
                else
                  if i < 447 then
                    (1111580, 519980, 465)
                  else
                    (1111580, 866760, 465)
              else
                if i < 450 then
                  if i < 449 then
                    (1111580, 1213530, 465)
                  else
                    (1111580, 1560300, 465)
                else
                  if i < 451 then
                    (1114210, -1908930, 475)
                  else
                    if i < 452 then
                      (1114350, 1908650, 475)
                    else
                      (1165020, 2208980, 479)
          else
            if i < 462 then
              if i < 457 then
                if i < 455 then
                  if i < 454 then
                    (1165560, -2208700, 479)
                  else
                    (1211690, -1734050, 479)
                else
                  if i < 456 then
                    (1211690, -1387280, 479)
                  else
                    (1211690, -1040510, 479)
              else
                if i < 459 then
                  if i < 458 then
                    (1211690, -693730, 479)
                  else
                    (1211690, -346960, 479)
                else
                  if i < 460 then
                    (1211690, -180, 479)
                  else
                    if i < 461 then
                      (1211690, 346590, 479)
                    else
                      (1211690, 693370, 479)
            else
              if i < 466 then
                if i < 464 then
                  if i < 463 then
                    (1211690, 1040140, 479)
                  else
                    (1211690, 1386920, 479)
                else
                  if i < 465 then
                    (1211690, 1733690, 479)
                  else
                    (1311790, -1560670, 492)
              else
                if i < 468 then
                  if i < 467 then
                    (1311790, -1213890, 492)
                  else
                    (1311790, -867120, 492)
                else
                  if i < 469 then
                    (1311790, -520340, 492)
                  else
                    if i < 470 then
                      (1311790, -173570, 492)
                    else
                      (1311790, 173210, 492)
        else
          if i < 489 then
            if i < 480 then
              if i < 475 then
                if i < 473 then
                  if i < 472 then
                    (1311790, 519980, 492)
                  else
                    (1311790, 866760, 492)
                else
                  if i < 474 then
                    (1311790, 1213530, 492)
                  else
                    (1311790, 1560300, 492)
              else
                if i < 477 then
                  if i < 476 then
                    (1314420, -1909510, 502)
                  else
                    (1314560, 1909750, 502)
                else
                  if i < 478 then
                    (1338230, 2108560, 502)
                  else
                    if i < 479 then
                      (1338740, -2108240, 502)
                    else
                      (1411900, -1734630, 504)
            else
              if i < 484 then
                if i < 482 then
                  if i < 481 then
                    (1411900, -1387280, 504)
                  else
                    (1411900, -1040510, 504)
                else
                  if i < 483 then
                    (1411900, -693730, 504)
                  else
                    (1411900, -346960, 504)
              else
                if i < 486 then
                  if i < 485 then
                    (1411900, -180, 504)
                  else
                    (1411900, 346590, 504)
                else
                  if i < 487 then
                    (1411900, 693370, 504)
                  else
                    if i < 488 then
                      (1411900, 1040140, 504)
                    else
                      (1411900, 1386920, 504)
          else
            if i < 498 then
              if i < 493 then
                if i < 491 then
                  if i < 490 then
                    (1411900, 1734800, 504)
                  else
                    (1502830, 1994590, 513)
                else
                  if i < 492 then
                    (1503320, -1994220, 513)
                  else
                    (1512000, -1561250, 513)
              else
                if i < 495 then
                  if i < 494 then
                    (1512000, -1213890, 513)
                  else
                    (1512000, -867120, 513)
                else
                  if i < 496 then
                    (1512000, -520340, 513)
                  else
                    if i < 497 then
                      (1512000, -173570, 513)
                    else
                      (1512000, 173210, 513)
            else
              if i < 502 then
                if i < 500 then
                  if i < 499 then
                    (1512000, 519980, 513)
                  else
                    (1512000, 866760, 513)
                else
                  if i < 501 then
                    (1512000, 1213530, 513)
                  else
                    (1512000, 1561410, 513)
              else
                if i < 504 then
                  if i < 503 then
                    (1594610, 1816650, 525)
                  else
                    (1594770, -1816120, 525)
                else
                  if i < 505 then
                    (1612110, -1387860, 525)
                  else
                    if i < 506 then
                      (1612110, -1040510, 525)
                    else
                      (1612110, -693730, 525)
      else
        if i < 543 then
          if i < 525 then
            if i < 516 then
              if i < 511 then
                if i < 509 then
                  if i < 508 then
                    (1612110, -346960, 525)
                  else
                    (1612110, -180, 525)
                else
                  if i < 510 then
                    (1612110, 346590, 525)
                  else
                    (1612110, 693370, 525)
              else
                if i < 513 then
                  if i < 512 then
                    (1612110, 1040140, 525)
                  else
                    (1612110, 1388030, 525)
                else
                  if i < 514 then
                    (1712210, -1561250, 534)
                  else
                    if i < 515 then
                      (1712210, -1214470, 534)
                    else
                      (1712210, 1214640, 534)
            else
              if i < 520 then
                if i < 518 then
                  if i < 517 then
                    (1712210, 1561410, 534)
                  else
                    (1712220, -520340, 534)
                else
                  if i < 519 then
                    (1712220, -173570, 534)
                  else
                    (1712220, 173210, 534)
              else
                if i < 522 then
                  if i < 521 then
                    (1712220, 519980, 534)
                  else
                    (1712690, -867390, 538)
                else
                  if i < 523 then
                    (1713130, 867290, 538)
                  else
                    if i < 524 then
                      (1782940, 1748710, 544)
                    else
                      (1783200, -1748450, 544)
          else
            if i < 534 then
              if i < 529 then
                if i < 527 then
                  if i < 526 then
                    (1812320, -1041080, 544)
                  else
                    (1812320, -693730, 544)
                else
                  if i < 528 then
                    (1812320, -346960, 544)
                  else
                    (1812320, -180, 544)
              else
                if i < 531 then
                  if i < 530 then
                    (1812320, 346590, 544)
                  else
                    (1812320, 693370, 544)
                else
                  if i < 532 then
                    (1812320, 1041250, 544)
                  else
                    if i < 533 then
                      (1846100, 1412560, 551)
                    else
                      (1846320, -1412580, 551)
            else
              if i < 538 then
                if i < 536 then
                  if i < 535 then
                    (1912220, -1223530, 553)
                  else
                    (1912220, 1223580, 553)
                else
                  if i < 537 then
                    (1912430, -173570, 553)
                  else
                    (1912430, 173210, 553)
              else
                if i < 540 then
                  if i < 539 then
                    (1914740, -521690, 555)
                  else
                    (1917010, 522700, 555)
                else
                  if i < 541 then
                    (1917310, 1600130, 555)
                  else
                    if i < 542 then
                      (1917610, -1599890, 555)
                    else
                      (1940460, 887420, 559)
        else
          if i < 561 then
            if i < 552 then
              if i < 547 then
                if i < 545 then
                  if i < 544 then
                    (1940680, -887430, 559)
                  else
                    (2012400, 700580, 563)
                else
                  if i < 546 then
                    (2012420, -700520, 563)
                  else
                    (2012530, -346960, 563)
              else
                if i < 549 then
                  if i < 548 then
                    (2012530, -180, 563)
                  else
                    (2012530, 346590, 563)
                else
                  if i < 550 then
                    (2045250, 1433110, 566)
                  else
                    if i < 551 then
                      (2045510, -1432750, 566)
                    else
                      (2059330, -1087720, 568)
            else
              if i < 556 then
                if i < 554 then
                  if i < 553 then
                    (2059460, 1087910, 568)
                  else
                    (2112640, -173570, 568)
                else
                  if i < 555 then
                    (2112640, 173210, 568)
                  else
                    (2126980, -536320, 570)
              else
                if i < 558 then
                  if i < 557 then
                    (2127010, 536420, 570)
                  else
                    (2139930, 904590, 571)
                else
                  if i < 559 then
                    (2140160, -904550, 571)
                  else
                    if i < 560 then
                      (2153480, 1264670, 572)
                    else
                      (2153710, -1264290, 572)
          else
            if i < 570 then
              if i < 565 then
                if i < 563 then
                  if i < 562 then
                    (2211870, 717750, 576)
                  else
                    (2211890, -717640, 576)
                else
                  if i < 564 then
                    (2212550, 355400, 576)
                  else
                    (2212570, -355330, 576)
              else
                if i < 567 then
                  if i < 566 then
                    (2220450, 630, 576)
                  else
                    (2258370, -1066140, 576)
                else
                  if i < 568 then
                    (2258460, 1065940, 576)
                  else
                    if i < 569 then
                      (2312650, 182010, 580)
                    else
                      (2312670, -181940, 580)
            else
              if i < 575 then
                if i < 572 then
                  if i < 571 then
                    (2339260, 874260, 580)
                  else
                    (2340260, -871750, 580)
                else
                  if i < 573 then
                    (2375900, 471160, 580)
                  else
                    if i < 574 then
                      (2375940, -471060, 580)
                    else
                      (2406080, 669080, 580)
              else
                if i < 577 then
                  if i < 576 then
                    (2406100, -668990, 580)
                  else
                    (2479320, 299720, 580)
                else
                  if i < 578 then
                    (2479340, -299620, 580)
                  else
                    if i < 579 then
                      (2495370, -100050, 580)
                    else
                      (2495370, 100160, 580)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem pack26 : ∃ c : Fin 580 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ ≤ (26 : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let x (i : ℕ) : ℤ := (grid26 i).1
  let y (i : ℕ) : ℤ := (grid26 i).2.1
  let cut (i : ℕ) : ℕ := (grid26 i).2.2
  have sorted : Monotone (fun i : Fin 580 => x i.val) :=
    Fin.monotone_iff_le_succ.mpr (by decide +kernel)
  have cutoff : ∀ i : Fin 580, i.val < cut i.val ∧ cut i.val ≤ 580 := by decide +kernel
  have farCheck : ∀ i : Fin 580,
      (decide (580 ≤ cut i.val) || decide (2 * 100000 ≤ x (cut i.val) - x i.val)) = true := by
    decide +kernel
  have far : ∀ i : Fin 580, cut i.val < 580 → 2 * 100000 ≤ x (cut i.val) - x i.val := by
    intro i hi
    rcases Bool.or_eq_true_iff.mp (farCheck i) with beyond | clear
    · exact (not_le_of_gt hi (of_decide_eq_true beyond)).elim
    · exact of_decide_eq_true clear
  have nearCheck : ∀ i : Fin 580, ((List.range' (i.val + 1) (cut i.val - (i.val+1))).all fun j =>
      decide (4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2)) = true := by
    decide +kernel
  have near : ∀ i : Fin 580, ∀ j ∈ List.range' (i.val + 1) (cut i.val - (i.val + 1)),
      4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2 := by
    intro i j hj
    exact of_decide_eq_true (List.all_eq_true.mp (nearCheck i) j hj)
  exact packingOfFineGrid 26 580 (fun i => x i.val) (fun i => y i.val) (by decide)
    (by decide +kernel) (sepGrid 580 x y cut sorted cutoff far near)


private def grid27 (i : ℕ) : ℤ × ℤ × ℕ :=
  if i < 313 then
    if i < 156 then
      if i < 78 then
        if i < 39 then
          if i < 19 then
            if i < 9 then
              if i < 4 then
                if i < 2 then
                  if i < 1 then
                    (-2599241, -61584, 12)
                  else
                    (-2596285, 138396, 12)
                else
                  if i < 3 then
                    (-2586817, -261200, 13)
                  else
                    (-2577965, 337557, 13)
              else
                if i < 6 then
                  if i < 5 then
                    (-2557227, -469510, 14)
                  else
                    (-2541068, 550292, 17)
                else
                  if i < 7 then
                    (-2513570, -664690, 17)
                  else
                    if i < 8 then
                      (-2491250, 743991, 20)
                    else
                      (-2426690, 933287, 22)
            else
              if i < 14 then
                if i < 11 then
                  if i < 10 then
                    (-2422437, 31910, 23)
                  else
                    (-2403613, -341433, 28)
                else
                  if i < 12 then
                    (-2400680, -998289, 28)
                  else
                    if i < 13 then
                      (-2393629, 415153, 28)
                    else
                      (-2367299, -801092, 29)
              else
                if i < 16 then
                  if i < 15 then
                    (-2353044, -541594, 29)
                  else
                    (-2352739, 219375, 29)
                else
                  if i < 17 then
                    (-2341939, -151177, 29)
                  else
                    if i < 18 then
                      (-2303400, -1205900, 36)
                    else
                      (-2303200, 1206282, 37)
          else
            if i < 29 then
              if i < 24 then
                if i < 21 then
                  if i < 20 then
                    (-2298128, 590881, 37)
                  else
                    (-2286592, 790551, 37)
                else
                  if i < 22 then
                    (-2244220, 1015174, 39)
                  else
                    if i < 23 then
                      (-2223630, 10080, 39)
                    else
                      (-2203725, -1379530, 41)
              else
                if i < 26 then
                  if i < 25 then
                    (-2203636, -1032557, 41)
                  else
                    (-2203636, -686134, 41)
                else
                  if i < 27 then
                    (-2203635, 352675, 41)
                  else
                    if i < 28 then
                      (-2203632, -338509, 46)
                    else
                      (-2183987, 1410690, 48)
            else
              if i < 34 then
                if i < 31 then
                  if i < 30 then
                    (-2116209, -158626, 49)
                  else
                    (-2111055, 175391, 49)
                else
                  if i < 32 then
                    (-2108134, 528404, 49)
                  else
                    if i < 33 then
                      (-2104689, -512323, 49)
                    else
                      (-2104300, 1227248, 50)
              else
                if i < 36 then
                  if i < 35 then
                    (-2104122, 872438, 50)
                  else
                    (-2103642, -859345, 51)
                else
                  if i < 37 then
                    (-2103398, -1205900, 56)
                  else
                    if i < 38 then
                      (-2075791, -1565548, 58)
                    else
                      (-2057953, 1588923, 58)
        else
          if i < 58 then
            if i < 48 then
              if i < 43 then
                if i < 41 then
                  if i < 40 then
                    (-2005457, 1046983, 59)
                  else
                    (-2004121, 699231, 60)
                else
                  if i < 42 then
                    (-2003634, -1032557, 61)
                  else
                    (-2003634, -686143, 61)
              else
                if i < 45 then
                  if i < 44 then
                    (-2003634, -339729, 61)
                  else
                    (-2003634, 6685, 61)
                else
                  if i < 46 then
                    (-2003634, 353100, 61)
                  else
                    if i < 47 then
                      (-2003397, -1379107, 67)
                    else
                      (-1984131, 1403043, 69)
            else
              if i < 53 then
                if i < 50 then
                  if i < 49 then
                    (-1929727, 1742413, 70)
                  else
                    (-1904444, 1219602, 71)
                else
                  if i < 51 then
                    (-1904120, 873001, 72)
                  else
                    if i < 52 then
                      (-1903632, -859350, 73)
                    else
                      (-1903632, -512936, 73)
              else
                if i < 55 then
                  if i < 54 then
                    (-1903632, -166522, 73)
                  else
                    (-1903632, 179892, 73)
                else
                  if i < 56 then
                    (-1903632, 526307, 73)
                  else
                    if i < 57 then
                      (-1903395, -1205900, 78)
                    else
                      (-1886195, -1629221, 80)
          else
            if i < 68 then
              if i < 63 then
                if i < 60 then
                  if i < 59 then
                    (-1850770, -1826061, 81)
                  else
                    (-1804443, 1046395, 83)
                else
                  if i < 61 then
                    (-1804119, 699794, 85)
                  else
                    if i < 62 then
                      (-1803631, -1032557, 86)
                    else
                      (-1803631, -686143, 86)
              else
                if i < 65 then
                  if i < 64 then
                    (-1803631, -339729, 86)
                  else
                    (-1803631, 6685, 86)
                else
                  if i < 66 then
                    (-1803631, 353100, 86)
                  else
                    if i < 67 then
                      (-1803407, -1381333, 91)
                    else
                      (-1792562, 1460506, 92)
            else
              if i < 73 then
                if i < 70 then
                  if i < 69 then
                    (-1790082, 1885591, 92)
                  else
                    (-1749448, 1655806, 93)
                else
                  if i < 71 then
                    (-1704928, -1962923, 95)
                  else
                    if i < 72 then
                      (-1704442, 1219712, 95)
                    else
                      (-1704118, 873001, 96)
              else
                if i < 75 then
                  if i < 74 then
                    (-1703630, -859350, 97)
                  else
                    (-1703630, -512936, 97)
                else
                  if i < 76 then
                    (-1703630, -166522, 97)
                  else
                    if i < 77 then
                      (-1703630, 179892, 97)
                    else
                      (-1703630, 526307, 97)
      else
        if i < 117 then
          if i < 97 then
            if i < 87 then
              if i < 82 then
                if i < 80 then
                  if i < 79 then
                    (-1703393, -1205900, 102)
                  else
                    (-1701012, -1553667, 104)
                else
                  if i < 81 then
                    (-1665143, -1751251, 105)
                  else
                    (-1639844, 2017612, 106)
              else
                if i < 84 then
                  if i < 83 then
                    (-1609803, 1798985, 107)
                  else
                    (-1604440, 1046395, 107)
                else
                  if i < 85 then
                    (-1604345, 1392864, 109)
                  else
                    if i < 86 then
                      (-1604117, 699794, 109)
                    else
                      (-1603629, -1032557, 110)
            else
              if i < 92 then
                if i < 89 then
                  if i < 88 then
                    (-1603629, -686143, 110)
                  else
                    (-1603629, -339729, 110)
                else
                  if i < 90 then
                    (-1603629, 6685, 110)
                  else
                    if i < 91 then
                      (-1603629, 353100, 110)
                    else
                      (-1603392, -1379107, 116)
              else
                if i < 94 then
                  if i < 93 then
                    (-1561073, 1588607, 118)
                  else
                    (-1548998, -2088170, 118)
                else
                  if i < 95 then
                    (-1518496, -1890507, 118)
                  else
                    if i < 96 then
                      (-1504439, 1219602, 120)
                    else
                      (-1504116, 873001, 122)
          else
            if i < 107 then
              if i < 102 then
                if i < 99 then
                  if i < 98 then
                    (-1503628, -859350, 123)
                  else
                    (-1503628, -512936, 123)
                else
                  if i < 100 then
                    (-1503628, -166522, 123)
                  else
                    if i < 101 then
                      (-1503628, 179892, 123)
                    else
                      (-1503628, 526307, 123)
              else
                if i < 104 then
                  if i < 103 then
                    (-1503391, -1205900, 128)
                  else
                    (-1501142, -1560922, 130)
                else
                  if i < 105 then
                    (-1479891, 2137702, 130)
                  else
                    if i < 106 then
                      (-1459566, 1931006, 131)
                    else
                      (-1421049, 1732858, 131)
            else
              if i < 112 then
                if i < 109 then
                  if i < 108 then
                    (-1404438, 1046395, 134)
                  else
                    (-1404390, 1397197, 136)
                else
                  if i < 110 then
                    (-1404115, 699794, 136)
                  else
                    if i < 111 then
                      (-1403627, -1032557, 137)
                    else
                      (-1403627, -686143, 137)
              else
                if i < 114 then
                  if i < 113 then
                    (-1403627, -339729, 137)
                  else
                    (-1403627, 6685, 137)
                else
                  if i < 115 then
                    (-1403627, 353100, 137)
                  else
                    if i < 116 then
                      (-1403401, -1381270, 142)
                    else
                      (-1396975, -1731656, 144)
        else
          if i < 136 then
            if i < 126 then
              if i < 121 then
                if i < 119 then
                  if i < 118 then
                    (-1383902, -2201059, 144)
                  else
                    (-1315762, -1921580, 145)
                else
                  if i < 120 then
                    (-1311191, 2245133, 146)
                  else
                    (-1304437, 1219602, 146)
              else
                if i < 123 then
                  if i < 122 then
                    (-1304389, 1570404, 148)
                  else
                    (-1304114, 873001, 148)
                else
                  if i < 124 then
                    (-1303626, -859350, 149)
                  else
                    if i < 125 then
                      (-1303626, -512936, 149)
                    else
                      (-1303626, -166522, 149)
            else
              if i < 131 then
                if i < 128 then
                  if i < 127 then
                    (-1303626, 179892, 149)
                  else
                    (-1303626, 526307, 149)
                else
                  if i < 129 then
                    (-1303389, -1205900, 154)
                  else
                    if i < 130 then
                      (-1301277, -1553517, 156)
                    else
                      (-1276667, 2011933, 158)
              else
                if i < 133 then
                  if i < 132 then
                    (-1220503, 1751964, 159)
                  else
                    (-1214593, -2094591, 160)
                else
                  if i < 134 then
                    (-1210616, -2300925, 160)
                  else
                    if i < 135 then
                      (-1204436, 1046395, 160)
                    else
                      (-1204436, 1392809, 160)
          else
            if i < 146 then
              if i < 141 then
                if i < 138 then
                  if i < 137 then
                    (-1204112, 699794, 163)
                  else
                    (-1203624, -1032557, 164)
                else
                  if i < 139 then
                    (-1203624, -686143, 164)
                  else
                    if i < 140 then
                      (-1203624, -339729, 164)
                    else
                      (-1203624, 6685, 164)
              else
                if i < 143 then
                  if i < 142 then
                    (-1203624, 353100, 164)
                  else
                    (-1203388, -1379107, 169)
                else
                  if i < 144 then
                    (-1198761, -1758340, 171)
                  else
                    if i < 145 then
                      (-1133501, 2151591, 172)
                    else
                      (-1111548, 2350385, 173)
            else
              if i < 151 then
                if i < 148 then
                  if i < 147 then
                    (-1104435, 1219602, 173)
                  else
                    (-1104435, 1566016, 173)
                else
                  if i < 149 then
                    (-1104111, 873001, 175)
                  else
                    if i < 150 then
                      (-1103623, -859350, 176)
                    else
                      (-1103623, -512936, 176)
              else
                if i < 153 then
                  if i < 152 then
                    (-1103623, -166522, 176)
                  else
                    (-1103623, 179892, 176)
                else
                  if i < 154 then
                    (-1103623, 526307, 176)
                  else
                    if i < 155 then
                      (-1103386, -1205900, 182)
                    else
                      (-1102568, 1913495, 183)
    else
      if i < 234 then
        if i < 195 then
          if i < 175 then
            if i < 165 then
              if i < 160 then
                if i < 158 then
                  if i < 157 then
                    (-1101274, -1553517, 183)
                  else
                    (-1098760, -1931547, 185)
                else
                  if i < 159 then
                    (-1030167, -2387175, 187)
                  else
                    (-1015476, -2113384, 187)
              else
                if i < 162 then
                  if i < 161 then
                    (-1004434, 1046395, 187)
                  else
                    (-1004434, 1392809, 187)
                else
                  if i < 163 then
                    (-1004434, 1739223, 187)
                  else
                    if i < 164 then
                      (-1004110, 699794, 190)
                    else
                      (-1003622, -1032557, 191)
            else
              if i < 170 then
                if i < 167 then
                  if i < 166 then
                    (-1003622, -686143, 191)
                  else
                    (-1003622, -339729, 191)
                else
                  if i < 168 then
                    (-1003622, 6685, 191)
                  else
                    if i < 169 then
                      (-1003622, 353100, 191)
                    else
                      (-1003385, -1379107, 196)
              else
                if i < 172 then
                  if i < 171 then
                    (-1001273, -1726724, 197)
                  else
                    (-949543, 2230079, 201)
                else
                  if i < 173 then
                    (-927590, 2428873, 202)
                  else
                    if i < 174 then
                      (-904433, 1219602, 202)
                    else
                      (-904433, 1566016, 202)
          else
            if i < 185 then
              if i < 180 then
                if i < 177 then
                  if i < 176 then
                    (-904109, 873001, 205)
                  else
                    (-903621, -859350, 206)
                else
                  if i < 178 then
                    (-903621, -512936, 206)
                  else
                    if i < 179 then
                      (-903621, -166522, 206)
                    else
                      (-903621, 179892, 206)
              else
                if i < 182 then
                  if i < 181 then
                    (-903621, 526307, 206)
                  else
                    (-903447, 1932258, 211)
                else
                  if i < 183 then
                    (-903384, -1205900, 211)
                  else
                    if i < 184 then
                      (-901272, -1899931, 212)
                    else
                      (-901272, -1553517, 212)
            else
              if i < 190 then
                if i < 187 then
                  if i < 186 then
                    (-877406, -2258082, 215)
                  else
                    (-843622, -2459298, 216)
                else
                  if i < 188 then
                    (-804431, 1046395, 216)
                  else
                    if i < 189 then
                      (-804431, 1392809, 216)
                    else
                      (-804431, 1739223, 216)
              else
                if i < 192 then
                  if i < 191 then
                    (-804108, 699794, 219)
                  else
                    (-803620, -1032557, 220)
                else
                  if i < 193 then
                    (-803620, -686143, 220)
                  else
                    if i < 194 then
                      (-803620, -339729, 220)
                    else
                      (-803620, 6685, 220)
        else
          if i < 214 then
            if i < 204 then
              if i < 199 then
                if i < 197 then
                  if i < 196 then
                    (-803620, 353100, 220)
                  else
                    (-803383, -1379107, 225)
                else
                  if i < 198 then
                    (-801271, -2073138, 226)
                  else
                    (-801271, -1726724, 226)
              else
                if i < 201 then
                  if i < 200 then
                    (-789025, 2096296, 229)
                  else
                    (-760096, 2294195, 230)
                else
                  if i < 202 then
                    (-738143, 2492989, 231)
                  else
                    if i < 203 then
                      (-704430, 1219602, 231)
                    else
                      (-704430, 1566016, 231)
            else
              if i < 209 then
                if i < 206 then
                  if i < 205 then
                    (-704430, 1912430, 231)
                  else
                    (-704107, 873001, 234)
                else
                  if i < 207 then
                    (-703619, -859350, 235)
                  else
                    if i < 208 then
                      (-703619, -512936, 235)
                    else
                      (-703619, -166522, 235)
              else
                if i < 211 then
                  if i < 210 then
                    (-703619, 179892, 235)
                  else
                    (-703619, 526307, 235)
                else
                  if i < 212 then
                    (-703382, -1205900, 240)
                  else
                    if i < 213 then
                      (-701270, -1899931, 241)
                    else
                      (-701270, -1553517, 241)
          else
            if i < 224 then
              if i < 219 then
                if i < 216 then
                  if i < 215 then
                    (-687222, -2319978, 244)
                  else
                    (-652085, -2516870, 245)
                else
                  if i < 217 then
                    (-604429, 1046395, 245)
                  else
                    if i < 218 then
                      (-604429, 1392809, 245)
                    else
                      (-604429, 1739223, 245)
              else
                if i < 221 then
                  if i < 220 then
                    (-604106, 699794, 249)
                  else
                    (-603618, -1032557, 250)
                else
                  if i < 222 then
                    (-603618, -686143, 250)
                  else
                    if i < 223 then
                      (-603618, -339729, 250)
                    else
                      (-603618, 6685, 250)
            else
              if i < 229 then
                if i < 226 then
                  if i < 225 then
                    (-603618, 353100, 250)
                  else
                    (-603381, -1379107, 255)
                else
                  if i < 227 then
                    (-601269, -2073138, 256)
                  else
                    if i < 228 then
                      (-601269, -1726724, 256)
                    else
                      (-595210, 2145659, 258)
              else
                if i < 231 then
                  if i < 230 then
                    (-566282, 2343558, 259)
                  else
                    (-544328, 2542352, 260)
                else
                  if i < 232 then
                    (-504428, 1219602, 261)
                  else
                    if i < 233 then
                      (-504428, 1566016, 261)
                    else
                      (-504428, 1912430, 261)
      else
        if i < 273 then
          if i < 253 then
            if i < 243 then
              if i < 238 then
                if i < 236 then
                  if i < 235 then
                    (-504105, 873001, 264)
                  else
                    (-503617, -859350, 265)
                else
                  if i < 237 then
                    (-503617, -512936, 265)
                  else
                    (-503617, -166522, 265)
              else
                if i < 240 then
                  if i < 239 then
                    (-503617, 179892, 265)
                  else
                    (-503617, 526307, 265)
                else
                  if i < 241 then
                    (-503380, -1205900, 270)
                  else
                    if i < 242 then
                      (-501268, -2246345, 271)
                    else
                      (-501268, -1899931, 271)
            else
              if i < 248 then
                if i < 245 then
                  if i < 244 then
                    (-501268, -1553517, 271)
                  else
                    (-466131, -2443237, 274)
                else
                  if i < 246 then
                    (-404427, 1046395, 275)
                  else
                    if i < 247 then
                      (-404427, 1392809, 275)
                    else
                      (-404427, 1739223, 275)
              else
                if i < 250 then
                  if i < 249 then
                    (-404427, 2085637, 275)
                  else
                    (-404103, 699794, 279)
                else
                  if i < 251 then
                    (-403615, -1032557, 280)
                  else
                    if i < 252 then
                      (-403615, -686143, 280)
                    else
                      (-403615, -339729, 280)
          else
            if i < 263 then
              if i < 258 then
                if i < 255 then
                  if i < 254 then
                    (-403615, 6685, 280)
                  else
                    (-403615, 353100, 280)
                else
                  if i < 256 then
                    (-403378, -1379107, 285)
                  else
                    if i < 257 then
                      (-401267, -2073138, 286)
                    else
                      (-401267, -1726724, 286)
              else
                if i < 260 then
                  if i < 259 then
                    (-375498, 2283536, 289)
                  else
                    (-347293, 2576671, 289)
                else
                  if i < 261 then
                    (-320347, -2580160, 290)
                  else
                    if i < 262 then
                      (-304426, 1219602, 291)
                    else
                      (-304426, 1566016, 291)
            else
              if i < 268 then
                if i < 265 then
                  if i < 264 then
                    (-304426, 1912430, 291)
                  else
                    (-304102, 873001, 295)
                else
                  if i < 266 then
                    (-303614, -859350, 296)
                  else
                    if i < 267 then
                      (-303614, -512936, 296)
                    else
                      (-303614, -166522, 296)
              else
                if i < 270 then
                  if i < 269 then
                    (-303614, 179892, 296)
                  else
                    (-303614, 526307, 296)
                else
                  if i < 271 then
                    (-303377, -1205900, 301)
                  else
                    if i < 272 then
                      (-301266, -2246877, 302)
                    else
                      (-301265, -1899931, 302)
        else
          if i < 293 then
            if i < 283 then
              if i < 278 then
                if i < 275 then
                  if i < 274 then
                    (-301265, -1553517, 302)
                  else
                    (-226667, 2417140, 305)
                else
                  if i < 276 then
                    (-204425, 1046395, 306)
                  else
                    if i < 277 then
                      (-204425, 1392809, 306)
                    else
                      (-204425, 1739223, 306)
              else
                if i < 280 then
                  if i < 279 then
                    (-204425, 2085637, 306)
                  else
                    (-204101, 699794, 310)
                else
                  if i < 281 then
                    (-203613, -1032557, 311)
                  else
                    if i < 282 then
                      (-203613, -686143, 311)
                    else
                      (-203613, -339729, 311)
            else
              if i < 288 then
                if i < 285 then
                  if i < 284 then
                    (-203613, 6685, 311)
                  else
                    (-203613, 353100, 311)
                else
                  if i < 286 then
                    (-203376, -1379107, 316)
                  else
                    if i < 287 then
                      (-201264, -2073138, 317)
                    else
                      (-201264, -1726724, 317)
              else
                if i < 290 then
                  if i < 289 then
                    (-200794, -2419823, 320)
                  else
                    (-137803, 2596316, 320)
                else
                  if i < 291 then
                    (-109304, -2597672, 320)
                  else
                    if i < 292 then
                      (-104424, 1219602, 320)
                    else
                      (-104424, 1566016, 320)
          else
            if i < 303 then
              if i < 298 then
                if i < 295 then
                  if i < 294 then
                    (-104424, 1912430, 320)
                  else
                    (-104424, 2258844, 320)
                else
                  if i < 296 then
                    (-104100, 873001, 324)
                  else
                    if i < 297 then
                      (-103612, -859350, 325)
                    else
                      (-103612, -512936, 325)
              else
                if i < 300 then
                  if i < 299 then
                    (-103612, -166522, 325)
                  else
                    (-103612, 179892, 325)
                else
                  if i < 301 then
                    (-103612, 526307, 325)
                  else
                    if i < 302 then
                      (-103375, -1205900, 330)
                    else
                      (-101263, -2246345, 331)
            else
              if i < 308 then
                if i < 305 then
                  if i < 304 then
                    (-101263, -1899931, 331)
                  else
                    (-101263, -1553517, 331)
                else
                  if i < 306 then
                    (-15560, 2438020, 336)
                  else
                    if i < 307 then
                      (-4422, 1046395, 336)
                    else
                      (-4422, 1392809, 336)
              else
                if i < 310 then
                  if i < 309 then
                    (-4422, 1739223, 336)
                  else
                    (-4422, 2085637, 336)
                else
                  if i < 311 then
                    (-4099, 699794, 340)
                  else
                    if i < 312 then
                      (-3611, -1032557, 341)
                    else
                      (-3611, -686143, 341)
  else
    if i < 470 then
      if i < 391 then
        if i < 352 then
          if i < 332 then
            if i < 322 then
              if i < 317 then
                if i < 315 then
                  if i < 314 then
                    (-3611, -339729, 341)
                  else
                    (-3611, 6685, 341)
                else
                  if i < 316 then
                    (-3611, 353100, 341)
                  else
                    (-3374, -1379107, 346)
              else
                if i < 319 then
                  if i < 318 then
                    (-1262, -2073138, 347)
                  else
                    (-1262, -1726724, 347)
                else
                  if i < 320 then
                    (-1027, -2429514, 350)
                  else
                    if i < 321 then
                      (95579, 1219602, 351)
                    else
                      (95579, 1566016, 351)
            else
              if i < 327 then
                if i < 324 then
                  if i < 323 then
                    (95579, 1912430, 351)
                  else
                    (95586, 2260567, 355)
                else
                  if i < 325 then
                    (95902, 873001, 355)
                  else
                    if i < 326 then
                      (96390, -859350, 356)
                    else
                      (96390, -512936, 356)
              else
                if i < 329 then
                  if i < 328 then
                    (96390, -166522, 356)
                  else
                    (96390, 179892, 356)
                else
                  if i < 330 then
                    (96390, 526307, 356)
                  else
                    if i < 331 then
                      (96627, -1205900, 361)
                    else
                      (98739, -2246610, 362)
          else
            if i < 342 then
              if i < 337 then
                if i < 334 then
                  if i < 333 then
                    (98739, -1899931, 362)
                  else
                    (98739, -1553517, 362)
                else
                  if i < 335 then
                    (104653, 2597864, 365)
                  else
                    if i < 336 then
                      (107108, -2597763, 365)
                    else
                      (195580, 1046395, 366)
              else
                if i < 339 then
                  if i < 338 then
                    (195580, 1392809, 366)
                  else
                    (195580, 1739223, 366)
                else
                  if i < 340 then
                    (195580, 2085637, 366)
                  else
                    if i < 341 then
                      (195903, 699794, 370)
                    else
                      (196391, -1032557, 371)
            else
              if i < 347 then
                if i < 344 then
                  if i < 343 then
                    (196391, -686143, 371)
                  else
                    (196391, -339729, 371)
                else
                  if i < 345 then
                    (196391, 6685, 371)
                  else
                    if i < 346 then
                      (196391, 353100, 371)
                    else
                      (196628, -1379107, 376)
              else
                if i < 349 then
                  if i < 348 then
                    (198740, -2419817, 377)
                  else
                    (198740, -2073403, 377)
                else
                  if i < 350 then
                    (198740, -1726724, 377)
                  else
                    if i < 351 then
                      (240555, 2451127, 380)
                    else
                      (295581, 1219602, 382)
        else
          if i < 371 then
            if i < 361 then
              if i < 356 then
                if i < 354 then
                  if i < 353 then
                    (295581, 1566016, 382)
                  else
                    (295581, 1912430, 382)
                else
                  if i < 355 then
                    (295582, 2258844, 382)
                  else
                    (295904, 873001, 385)
              else
                if i < 358 then
                  if i < 357 then
                    (296392, -859350, 386)
                  else
                    (296392, -512936, 386)
                else
                  if i < 359 then
                    (296392, -166522, 386)
                  else
                    if i < 360 then
                      (296392, 179892, 386)
                    else
                      (296392, 526307, 386)
            else
              if i < 366 then
                if i < 363 then
                  if i < 362 then
                    (296629, -1205900, 391)
                  else
                    (298741, -2246610, 393)
                else
                  if i < 364 then
                    (298741, -1900196, 393)
                  else
                    if i < 365 then
                      (298741, -1553517, 393)
                    else
                      (317875, -2580466, 395)
              else
                if i < 368 then
                  if i < 367 then
                    (395582, 1046395, 395)
                  else
                    (395582, 1392809, 395)
                else
                  if i < 369 then
                    (395582, 1739223, 395)
                  else
                    if i < 370 then
                      (395899, 2085820, 398)
                    else
                      (395906, 699794, 399)
          else
            if i < 381 then
              if i < 376 then
                if i < 373 then
                  if i < 372 then
                    (396394, -1032557, 400)
                  else
                    (396394, -686143, 400)
                else
                  if i < 374 then
                    (396394, -339729, 400)
                  else
                    if i < 375 then
                      (396394, 6685, 400)
                    else
                      (396394, 353100, 400)
              else
                if i < 378 then
                  if i < 377 then
                    (396631, -1379107, 405)
                  else
                    (398742, -2073403, 408)
                else
                  if i < 379 then
                    (398742, -1726989, 408)
                  else
                    if i < 380 then
                      (402391, 2568643, 409)
                    else
                      (457632, 2376399, 411)
            else
              if i < 386 then
                if i < 383 then
                  if i < 382 then
                    (465391, -2445410, 411)
                  else
                    (495583, 1219602, 412)
                else
                  if i < 384 then
                    (495583, 1566016, 412)
                  else
                    if i < 385 then
                      (495583, 1912430, 412)
                    else
                      (495907, 873001, 415)
              else
                if i < 388 then
                  if i < 387 then
                    (496395, -859350, 416)
                  else
                    (496395, -512936, 416)
                else
                  if i < 389 then
                    (496395, -166522, 416)
                  else
                    if i < 390 then
                      (496395, 179892, 416)
                    else
                      (496395, 526307, 416)
      else
        if i < 430 then
          if i < 410 then
            if i < 400 then
              if i < 395 then
                if i < 393 then
                  if i < 392 then
                    (496632, -1205900, 421)
                  else
                    (498737, -2248208, 422)
                else
                  if i < 394 then
                    (498743, -1900196, 423)
                  else
                    (498743, -1553782, 423)
              else
                if i < 397 then
                  if i < 396 then
                    (595584, 1046395, 425)
                  else
                    (595584, 1392809, 425)
                else
                  if i < 398 then
                    (595584, 1739223, 425)
                  else
                    if i < 399 then
                      (595901, 2086001, 428)
                    else
                      (595908, 699794, 429)
            else
              if i < 405 then
                if i < 402 then
                  if i < 401 then
                    (596396, -1032557, 430)
                  else
                    (596396, -686143, 430)
                else
                  if i < 403 then
                    (596396, -339729, 430)
                  else
                    if i < 404 then
                      (596396, 6685, 430)
                    else
                      (596396, 353100, 430)
              else
                if i < 407 then
                  if i < 406 then
                    (596633, -1379373, 435)
                  else
                    (598647, 2530113, 436)
                else
                  if i < 408 then
                    (598738, -2075001, 436)
                  else
                    if i < 409 then
                      (598745, -1726989, 438)
                    else
                      (634135, 2282324, 438)
          else
            if i < 420 then
              if i < 415 then
                if i < 412 then
                  if i < 411 then
                    (652203, -2516839, 440)
                  else
                    (685549, -2319636, 441)
                else
                  if i < 413 then
                    (695586, 1219602, 441)
                  else
                    if i < 414 then
                      (695586, 1566016, 441)
                    else
                      (695586, 1912430, 441)
              else
                if i < 417 then
                  if i < 416 then
                    (695909, 873001, 443)
                  else
                    (696397, -859350, 444)
                else
                  if i < 418 then
                    (696397, -512936, 444)
                  else
                    if i < 419 then
                      (696397, -166522, 444)
                    else
                      (696397, 179892, 444)
            else
              if i < 425 then
                if i < 422 then
                  if i < 421 then
                    (696397, 526307, 444)
                  else
                    (696634, -1206166, 449)
                else
                  if i < 423 then
                    (698739, -1901794, 450)
                  else
                    if i < 424 then
                      (698746, -1553782, 452)
                    else
                      (791360, 2476610, 454)
              else
                if i < 427 then
                  if i < 426 then
                    (795587, 1046395, 455)
                  else
                    (795587, 1392809, 455)
                else
                  if i < 428 then
                    (795587, 1739223, 455)
                  else
                    if i < 429 then
                      (795903, 2085454, 458)
                    else
                      (795910, 699794, 458)
        else
          if i < 450 then
            if i < 440 then
              if i < 435 then
                if i < 432 then
                  if i < 431 then
                    (796398, -1032822, 459)
                  else
                    (796398, -686143, 459)
                else
                  if i < 433 then
                    (796398, -339729, 459)
                  else
                    if i < 434 then
                      (796398, 6685, 459)
                    else
                      (796398, 353100, 459)
              else
                if i < 437 then
                  if i < 436 then
                    (796635, -1379373, 465)
                  else
                    (798740, -2075135, 465)
                else
                  if i < 438 then
                    (798740, -1728587, 465)
                  else
                    if i < 439 then
                      (835402, 2281517, 468)
                    else
                      (843737, -2459259, 468)
            else
              if i < 445 then
                if i < 442 then
                  if i < 441 then
                    (876295, -2259495, 468)
                  else
                    (895588, 1219602, 468)
                else
                  if i < 443 then
                    (895588, 1566016, 468)
                  else
                    if i < 444 then
                      (895911, 873001, 470)
                    else
                      (896399, -859615, 472)
              else
                if i < 447 then
                  if i < 446 then
                    (896399, -512936, 472)
                  else
                    (896399, -166522, 472)
                else
                  if i < 448 then
                    (896399, 179892, 472)
                  else
                    if i < 449 then
                      (896399, 526307, 472)
                    else
                      (896636, -1206166, 478)
          else
            if i < 460 then
              if i < 455 then
                if i < 452 then
                  if i < 451 then
                    (898742, -1901794, 478)
                  else
                    (898742, -1555380, 478)
                else
                  if i < 453 then
                    (902636, 1916313, 480)
                  else
                    if i < 454 then
                      (985448, 2149278, 482)
                    else
                      (995011, 2402041, 482)
              else
                if i < 457 then
                  if i < 456 then
                    (995589, 1046395, 483)
                  else
                    (995589, 1392809, 483)
                else
                  if i < 458 then
                    (995589, 1739223, 483)
                  else
                    if i < 459 then
                      (995912, 699794, 485)
                    else
                      (996400, -1032822, 488)
            else
              if i < 465 then
                if i < 462 then
                  if i < 461 then
                    (996400, -686408, 488)
                  else
                    (996400, -339729, 488)
                else
                  if i < 463 then
                    (996400, 6685, 488)
                  else
                    if i < 464 then
                      (996400, 353100, 488)
                    else
                      (996631, -1380970, 492)
              else
                if i < 467 then
                  if i < 466 then
                    (998743, -1728587, 493)
                  else
                    (1016087, -2116459, 495)
                else
                  if i < 468 then
                    (1030279, -2387126, 495)
                  else
                    if i < 469 then
                      (1095590, 1219602, 495)
                    else
                      (1095590, 1566016, 495)
    else
      if i < 548 then
        if i < 509 then
          if i < 489 then
            if i < 479 then
              if i < 474 then
                if i < 472 then
                  if i < 471 then
                    (1095914, 873001, 497)
                  else
                    (1096258, -1933229, 498)
                else
                  if i < 473 then
                    (1096401, -859615, 499)
                  else
                    (1096401, -513201, 499)
              else
                if i < 476 then
                  if i < 475 then
                    (1096402, -166522, 499)
                  else
                    (1096402, 179892, 499)
                else
                  if i < 477 then
                    (1096402, 526307, 499)
                  else
                    if i < 478 then
                      (1096632, -1207763, 503)
                    else
                      (1098744, -1555380, 504)
            else
              if i < 484 then
                if i < 481 then
                  if i < 480 then
                    (1102090, 1931112, 506)
                  else
                    (1176707, 2318450, 508)
                else
                  if i < 482 then
                    (1182367, 2114296, 508)
                  else
                    if i < 483 then
                      (1195043, 1754022, 511)
                    else
                      (1195591, 1046395, 511)
              else
                if i < 486 then
                  if i < 485 then
                    (1195591, 1392809, 511)
                  else
                    (1195915, 699794, 513)
                else
                  if i < 487 then
                    (1196259, -1760022, 514)
                  else
                    if i < 488 then
                      (1196396, -1034420, 514)
                    else
                      (1196402, -686408, 516)
          else
            if i < 499 then
              if i < 494 then
                if i < 491 then
                  if i < 490 then
                    (1196402, -339994, 516)
                  else
                    (1196403, 6685, 516)
                else
                  if i < 492 then
                    (1196403, 353100, 516)
                  else
                    if i < 493 then
                      (1196633, -1380970, 519)
                    else
                      (1210724, -2300868, 520)
              else
                if i < 496 then
                  if i < 495 then
                    (1214855, -2094274, 520)
                  else
                    (1295592, 1219602, 521)
                else
                  if i < 497 then
                    (1295592, 1566016, 521)
                  else
                    if i < 498 then
                      (1295916, 873001, 522)
                    else
                      (1296397, -861212, 523)
            else
              if i < 504 then
                if i < 501 then
                  if i < 500 then
                    (1296404, -513201, 525)
                  else
                    (1296404, -166787, 525)
                else
                  if i < 502 then
                    (1296404, 179892, 525)
                  else
                    if i < 503 then
                      (1296404, 526307, 525)
                    else
                      (1296634, -1207763, 529)
              else
                if i < 506 then
                  if i < 505 then
                    (1298746, -1555380, 531)
                  else
                    (1300871, 1953182, 531)
                else
                  if i < 507 then
                    (1317121, -1920018, 531)
                  else
                    if i < 508 then
                      (1351440, 2221139, 534)
                    else
                      (1384005, -2200995, 534)
        else
          if i < 528 then
            if i < 518 then
              if i < 513 then
                if i < 511 then
                  if i < 510 then
                    (1394505, -1733576, 534)
                  else
                    (1394541, 1739827, 534)
                else
                  if i < 512 then
                    (1395593, 1046395, 534)
                  else
                    (1395593, 1392809, 534)
              else
                if i < 515 then
                  if i < 514 then
                    (1395917, 699794, 536)
                  else
                    (1396398, -1034420, 537)
                else
                  if i < 516 then
                    (1396398, -688005, 537)
                  else
                    if i < 517 then
                      (1396405, -339994, 540)
                    else
                      (1396405, 6420, 540)
            else
              if i < 523 then
                if i < 520 then
                  if i < 519 then
                    (1396405, 353100, 540)
                  else
                    (1396635, -1380970, 543)
                else
                  if i < 521 then
                    (1495591, 1567229, 547)
                  else
                    if i < 522 then
                      (1495595, 1219602, 547)
                    else
                      (1495918, 873001, 548)
              else
                if i < 525 then
                  if i < 524 then
                    (1496399, -861212, 549)
                  else
                    (1496399, -514798, 549)
                else
                  if i < 526 then
                    (1496406, -166787, 552)
                  else
                    if i < 527 then
                      (1496406, 179627, 552)
                    else
                      (1496406, 526307, 552)
          else
            if i < 538 then
              if i < 533 then
                if i < 530 then
                  if i < 529 then
                    (1496557, 1911854, 554)
                  else
                    (1496636, -1207763, 554)
                else
                  if i < 531 then
                    (1498611, -1562804, 556)
                  else
                    if i < 532 then
                      (1518175, 2110685, 557)
                    else
                      (1518585, -1890436, 557)
              else
                if i < 535 then
                  if i < 534 then
                    (1549096, -2088097, 557)
                  else
                    (1595596, 1046395, 557)
                else
                  if i < 536 then
                    (1595596, 1392809, 557)
                  else
                    if i < 537 then
                      (1595919, 699794, 559)
                    else
                      (1596401, -1034420, 560)
            else
              if i < 543 then
                if i < 540 then
                  if i < 539 then
                    (1596401, -688005, 560)
                  else
                    (1596401, -341591, 560)
                else
                  if i < 541 then
                    (1596407, 6420, 564)
                  else
                    if i < 542 then
                      (1596407, 352834, 564)
                    else
                      (1596626, -1383118, 566)
              else
                if i < 545 then
                  if i < 544 then
                    (1645889, 1765539, 567)
                  else
                    (1664241, -1753032, 568)
                else
                  if i < 546 then
                    (1684379, 1980585, 569)
                  else
                    if i < 547 then
                      (1695589, 1566020, 570)
                    else
                      (1695597, 1219602, 570)
      else
        if i < 587 then
          if i < 567 then
            if i < 557 then
              if i < 552 then
                if i < 550 then
                  if i < 549 then
                    (1695920, 873001, 571)
                  else
                    (1696402, -861212, 572)
                else
                  if i < 551 then
                    (1696402, -514798, 572)
                  else
                    (1696402, -168384, 572)
              else
                if i < 554 then
                  if i < 553 then
                    (1696408, 179627, 576)
                  else
                    (1696408, 526041, 576)
                else
                  if i < 555 then
                    (1696639, -1207763, 577)
                  else
                    if i < 556 then
                      (1698470, -1555248, 578)
                    else
                      (1705020, -1962843, 578)
            else
              if i < 562 then
                if i < 559 then
                  if i < 558 then
                    (1795598, 1046395, 578)
                  else
                    (1795598, 1392817, 578)
                else
                  if i < 560 then
                    (1795921, 699529, 580)
                  else
                    if i < 561 then
                      (1796403, -1034420, 581)
                    else
                      (1796403, -688005, 581)
              else
                if i < 564 then
                  if i < 563 then
                    (1796403, -341591, 581)
                  else
                    (1796403, 4823, 581)
                else
                  if i < 565 then
                    (1796409, 352834, 586)
                  else
                    if i < 566 then
                      (1796617, -1380983, 587)
                    else
                      (1831639, 1845250, 587)
          else
            if i < 577 then
              if i < 572 then
                if i < 569 then
                  if i < 568 then
                    (1850855, -1825974, 587)
                  else
                    (1876903, 1650437, 589)
                else
                  if i < 570 then
                    (1884451, -1628814, 589)
                  else
                    if i < 571 then
                      (1895599, 1219602, 589)
                    else
                      (1895922, 872736, 590)
              else
                if i < 574 then
                  if i < 573 then
                    (1896404, -861212, 590)
                  else
                    (1896404, -514798, 590)
                else
                  if i < 575 then
                    (1896404, -168384, 590)
                  else
                    if i < 576 then
                      (1896404, 178030, 590)
                    else
                      (1896410, 526041, 592)
            else
              if i < 582 then
                if i < 579 then
                  if i < 578 then
                    (1897274, -1208157, 593)
                  else
                    (1995600, 1046130, 597)
                else
                  if i < 580 then
                    (1995600, 1392809, 597)
                  else
                    if i < 581 then
                      (1995924, 699529, 600)
                    else
                      (1996405, -1034420, 602)
              else
                if i < 584 then
                  if i < 583 then
                    (1996405, -688005, 602)
                  else
                    (1996405, -341591, 602)
                else
                  if i < 585 then
                    (1996405, 4823, 602)
                  else
                    if i < 586 then
                      (1996405, 351237, 602)
                    else
                      (1996610, -1382892, 605)
        else
          if i < 607 then
            if i < 597 then
              if i < 592 then
                if i < 589 then
                  if i < 588 then
                    (2064328, 1580632, 606)
                  else
                    (2074671, -1567031, 606)
                else
                  if i < 590 then
                    (2095601, 1219337, 606)
                  else
                    if i < 591 then
                      (2096406, 178030, 606)
                    else
                      (2096406, 524444, 606)
              else
                if i < 594 then
                  if i < 593 then
                    (2096952, -861529, 607)
                  else
                    (2097310, 871935, 607)
                else
                  if i < 595 then
                    (2100383, -512440, 607)
                  else
                    if i < 596 then
                      (2103713, -1213984, 608)
                    else
                      (2120805, -151784, 608)
            else
              if i < 602 then
                if i < 599 then
                  if i < 598 then
                    (2195602, 1046130, 618)
                  else
                    (2195602, 1392544, 618)
                else
                  if i < 600 then
                    (2195919, 697932, 618)
                  else
                    if i < 601 then
                      (2196354, -336968, 618)
                    else
                      (2196394, -1036752, 618)
              else
                if i < 604 then
                  if i < 603 then
                    (2196407, -687884, 618)
                  else
                    (2196407, 351237, 618)
                else
                  if i < 605 then
                    (2196449, -1391207, 618)
                  else
                    if i < 606 then
                      (2220806, 21423, 618)
                    else
                      (2296550, 1218890, 619)
          else
            if i < 617 then
              if i < 612 then
                if i < 609 then
                  if i < 608 then
                    (2303541, -1205632, 619)
                  else
                    (2322143, -181475, 621)
                else
                  if i < 610 then
                    (2346067, 177342, 621)
                  else
                    if i < 611 then
                      (2348427, 567227, 621)
                    else
                      (2348691, -817539, 621)
              else
                if i < 614 then
                  if i < 613 then
                    (2353441, -564023, 623)
                  else
                    (2354638, 819626, 623)
                else
                  if i < 615 then
                    (2393300, 1015855, 625)
                  else
                    if i < 616 then
                      (2393909, -368158, 625)
                    else
                      (2394875, -1012136, 625)
            else
              if i < 622 then
                if i < 619 then
                  if i < 618 then
                    (2395415, 371161, 625)
                  else
                    (2421492, -7893, 627)
                else
                  if i < 620 then
                    (2505725, -693679, 627)
                  else
                    if i < 621 then
                      (2506791, 689817, 627)
                    else
                      (2551633, -499016, 627)
              else
                if i < 624 then
                  if i < 623 then
                    (2552399, 495084, 627)
                  else
                    (2582442, -301401, 627)
                else
                  if i < 625 then
                    (2582903, 297422, 627)
                  else
                    if i < 626 then
                      (2597969, -102003, 627)
                    else
                      (2598123, 98000, 627)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem pack27 : ∃ c : Fin 627 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ ≤ (27 : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let x (i : ℕ) : ℤ := (grid27 i).1
  let y (i : ℕ) : ℤ := (grid27 i).2.1
  let cut (i : ℕ) : ℕ := (grid27 i).2.2
  have sorted : Monotone (fun i : Fin 627 => x i.val) :=
    Fin.monotone_iff_le_succ.mpr (by decide +kernel)
  have cutoff : ∀ i : Fin 627, i.val < cut i.val ∧ cut i.val ≤ 627 := by decide +kernel
  have farCheck : ∀ i : Fin 627,
      (decide (627 ≤ cut i.val) || decide (2 * 100000 ≤ x (cut i.val) - x i.val)) = true := by
    decide +kernel
  have far : ∀ i : Fin 627, cut i.val < 627 → 2 * 100000 ≤ x (cut i.val) - x i.val := by
    intro i hi
    rcases Bool.or_eq_true_iff.mp (farCheck i) with beyond | clear
    · exact (not_le_of_gt hi (of_decide_eq_true beyond)).elim
    · exact of_decide_eq_true clear
  have nearCheck : ∀ i : Fin 627, ((List.range' (i.val + 1) (cut i.val - (i.val+1))).all fun j =>
      decide (4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2)) = true := by
    decide +kernel
  have near : ∀ i : Fin 627, ∀ j ∈ List.range' (i.val + 1) (cut i.val - (i.val + 1)),
      4 * 100000 ^ 2 ≤ (x i.val - x j) ^ 2 + (y i.val - y j) ^ 2 := by
    intro i j hj
    exact of_decide_eq_true (List.all_eq_true.mp (nearCheck i) j hj)
  exact packingOfFineGrid 27 627 (fun i => x i.val) (fun i => y i.val) (by decide)
    (by decide +kernel) (sepGrid 627 x y cut sorted cutoff far near)


theorem OMA.solution : OMA.R_oeis_a201993_R1_H1_R1.H2 := by
  intro n k h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h16
    exact pack16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h17
    exact pack17
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h18
    exact pack18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h19
    exact pack19
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h20
    exact pack20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h21
    exact pack21
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h22
    exact pack22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
    exact pack23
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h24
    exact pack24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h25
    exact pack25
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h26
    exact pack26
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h27
    exact pack27

