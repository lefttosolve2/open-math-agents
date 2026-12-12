import CascadeSound

set_option maxRecDepth 100000
set_option maxHeartbeats 0


def witL1087 : List ℕ := [149, 61, 31, 13, 7, 5, 3]
def witF1087 : List (ℕ × List (ℕ × ℕ)) := [(149, [(2, 1), (3, 1), (5, 2)]), (61, [(2, 1), (31, 1)]), (31, [(2, 5)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1087 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (61, 1), (149, 1)]
theorem cascade_excludes_1087 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1087)
    (hfact : n.factorization 1087 = 2) : False :=
  Cascade.cascade_sound (z := 1087) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1087 (by decide) (fun r => (witF1087.lookup r).getD []) witFz1087
    (by intro r hr; simp only [witL1087] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1087] at hr; fin_cases hr <;> simp only [witF1087] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1087] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1091 : List ℕ := [595141, 883, 337, 17, 13, 7, 3]
def witF1091 : List (ℕ × List (ℕ × ℕ)) := [(595141, [(2, 1), (337, 1), (883, 1)]), (883, [(2, 2), (13, 1), (17, 1)]), (337, [(2, 1), (13, 2)]), (17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz1091 : List (ℕ × ℕ) := [(2, 1), (595141, 1)]
theorem cascade_excludes_1091 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1091)
    (hfact : n.factorization 1091 = 2) : False :=
  Cascade.cascade_sound (z := 1091) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1091 (by decide) (fun r => (witF1091.lookup r).getD []) witFz1091
    (by intro r hr; simp only [witL1091] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1091] at hr; fin_cases hr <;> simp only [witF1091] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1091] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1093 : List ℕ := [23893, 919, 23, 13, 7, 5, 3]
def witF1093 : List (ℕ × List (ℕ × ℕ)) := [(23893, [(2, 1), (13, 1), (919, 1)]), (919, [(2, 3), (5, 1), (23, 1)]), (23, [(2, 3), (3, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1093 : List (ℕ × ℕ) := [(2, 1), (5, 2), (23893, 1)]
theorem cascade_excludes_1093 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1093)
    (hfact : n.factorization 1093 = 2) : False :=
  Cascade.cascade_sound (z := 1093) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1093 (by decide) (fun r => (witF1093.lookup r).getD []) witFz1093
    (by intro r hr; simp only [witL1093] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1093] at hr; fin_cases hr <;> simp only [witF1093] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1093] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1097 : List ℕ := [9257, 1543, 193, 97, 13, 7, 5, 3]
def witF1097 : List (ℕ × List (ℕ × ℕ)) := [(9257, [(2, 1), (3, 1), (1543, 1)]), (1543, [(2, 3), (193, 1)]), (193, [(2, 1), (97, 1)]), (97, [(2, 1), (7, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1097 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (9257, 1)]
theorem cascade_excludes_1097 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1097)
    (hfact : n.factorization 1097 = 2) : False :=
  Cascade.cascade_sound (z := 1097) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1097 (by decide) (fun r => (witF1097.lookup r).getD []) witFz1097
    (by intro r hr; simp only [witL1097] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1097] at hr; fin_cases hr <;> simp only [witF1097] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1097] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1103 : List ℕ := [121661, 751, 47, 5, 3]
def witF1103 : List (ℕ × List (ℕ × ℕ)) := [(121661, [(2, 1), (3, 4), (751, 1)]), (751, [(2, 4), (47, 1)]), (47, [(2, 4), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1103 : List (ℕ × ℕ) := [(2, 1), (5, 1), (121661, 1)]
theorem cascade_excludes_1103 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1103)
    (hfact : n.factorization 1103 = 2) : False :=
  Cascade.cascade_sound (z := 1103) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1103 (by decide) (fun r => (witF1103.lookup r).getD []) witFz1103
    (by intro r hr; simp only [witL1103] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1103] at hr; fin_cases hr <;> simp only [witF1103] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1103] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1109 : List ℕ := [593, 61, 31, 17, 11, 3]
def witF1109 : List (ℕ × List (ℕ × ℕ)) := [(593, [(2, 1), (3, 3), (11, 1)]), (61, [(2, 1), (31, 1)]), (31, [(2, 5)]), (17, [(2, 1), (3, 2)]), (11, [(2, 2), (3, 1)]), (3, [(2, 2)])]
def witFz1109 : List (ℕ × ℕ) := [(2, 1), (17, 1), (61, 1), (593, 1)]
theorem cascade_excludes_1109 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1109)
    (hfact : n.factorization 1109 = 2) : False :=
  Cascade.cascade_sound (z := 1109) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1109 (by decide) (fun r => (witF1109.lookup r).getD []) witFz1109
    (by intro r hr; simp only [witL1109] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1109] at hr; fin_cases hr <;> simp only [witF1109] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1109] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1117 : List ℕ := [124769, 4159, 13, 7, 5, 3]
def witF1117 : List (ℕ × List (ℕ × ℕ)) := [(124769, [(2, 1), (3, 1), (5, 1), (4159, 1)]), (4159, [(2, 6), (5, 1), (13, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1117 : List (ℕ × ℕ) := [(2, 1), (5, 1), (124769, 1)]
theorem cascade_excludes_1117 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1117)
    (hfact : n.factorization 1117 = 2) : False :=
  Cascade.cascade_sound (z := 1117) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1117 (by decide) (fun r => (witF1117.lookup r).getD []) witFz1117
    (by intro r hr; simp only [witL1117] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1117] at hr; fin_cases hr <;> simp only [witF1117] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1117] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1123 : List ℕ := [109, 89, 13, 11, 7, 5, 3]
def witF1123 : List (ℕ × List (ℕ × ℕ)) := [(109, [(2, 1), (5, 1), (11, 1)]), (89, [(2, 1), (3, 2), (5, 1)]), (13, [(2, 1), (7, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1123 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (89, 1), (109, 1)]
theorem cascade_excludes_1123 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1123)
    (hfact : n.factorization 1123 = 2) : False :=
  Cascade.cascade_sound (z := 1123) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1123 (by decide) (fun r => (witF1123.lookup r).getD []) witFz1123
    (by intro r hr; simp only [witL1123] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1123] at hr; fin_cases hr <;> simp only [witF1123] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1123] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1129 : List ℕ := [637321, 45523, 599, 19, 7, 5, 3]
def witF1129 : List (ℕ × List (ℕ × ℕ)) := [(637321, [(2, 1), (7, 1), (45523, 1)]), (45523, [(2, 2), (19, 1), (599, 1)]), (599, [(2, 3), (3, 1), (5, 2)]), (19, [(2, 2), (5, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1129 : List (ℕ × ℕ) := [(2, 1), (637321, 1)]
theorem cascade_excludes_1129 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1129)
    (hfact : n.factorization 1129 = 2) : False :=
  Cascade.cascade_sound (z := 1129) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1129 (by decide) (fun r => (witF1129.lookup r).getD []) witFz1129
    (by intro r hr; simp only [witL1129] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1129] at hr; fin_cases hr <;> simp only [witF1129] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1129] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1151 : List ℕ := [662401, 349, 73, 37, 19, 13, 7, 5, 3]
def witF1151 : List (ℕ × List (ℕ × ℕ)) := [(662401, [(2, 1), (13, 1), (73, 1), (349, 1)]), (349, [(2, 1), (5, 2), (7, 1)]), (73, [(2, 1), (37, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1151 : List (ℕ × ℕ) := [(2, 1), (662401, 1)]
theorem cascade_excludes_1151 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1151)
    (hfact : n.factorization 1151 = 2) : False :=
  Cascade.cascade_sound (z := 1151) (s := 5) (by norm_num) (by norm_num) hn honly hfact
    witL1151 (by decide) (fun r => (witF1151.lookup r).getD []) witFz1151
    (by intro r hr; simp only [witL1151] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1151] at hr; fin_cases hr <;> simp only [witF1151] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1151] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1153 : List ℕ := [3593, 599, 37, 19, 5, 3]
def witF1153 : List (ℕ × List (ℕ × ℕ)) := [(3593, [(2, 1), (3, 1), (599, 1)]), (599, [(2, 3), (3, 1), (5, 2)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1153 : List (ℕ × ℕ) := [(2, 1), (5, 1), (37, 1), (3593, 1)]
theorem cascade_excludes_1153 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1153)
    (hfact : n.factorization 1153 = 2) : False :=
  Cascade.cascade_sound (z := 1153) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1153 (by decide) (fun r => (witF1153.lookup r).getD []) witFz1153
    (by intro r hr; simp only [witL1153] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1153] at hr; fin_cases hr <;> simp only [witF1153] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1153] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1163 : List ℕ := [135257, 22543, 1409, 47, 5, 3]
def witF1163 : List (ℕ × List (ℕ × ℕ)) := [(135257, [(2, 1), (3, 1), (22543, 1)]), (22543, [(2, 4), (1409, 1)]), (1409, [(2, 1), (3, 1), (5, 1), (47, 1)]), (47, [(2, 4), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1163 : List (ℕ × ℕ) := [(2, 1), (5, 1), (135257, 1)]
theorem cascade_excludes_1163 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1163)
    (hfact : n.factorization 1163 = 2) : False :=
  Cascade.cascade_sound (z := 1163) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1163 (by decide) (fun r => (witF1163.lookup r).getD []) witFz1163
    (by intro r hr; simp only [witL1163] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1163] at hr; fin_cases hr <;> simp only [witF1163] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1163] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1171 : List ℕ := [685621, 48973, 521, 47, 29, 7, 5, 3]
def witF1171 : List (ℕ × List (ℕ × ℕ)) := [(685621, [(2, 1), (7, 1), (48973, 1)]), (48973, [(2, 1), (47, 1), (521, 1)]), (521, [(2, 1), (3, 2), (29, 1)]), (47, [(2, 4), (3, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1171 : List (ℕ × ℕ) := [(2, 1), (685621, 1)]
theorem cascade_excludes_1171 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1171)
    (hfact : n.factorization 1171 = 2) : False :=
  Cascade.cascade_sound (z := 1171) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1171 (by decide) (fun r => (witF1171.lookup r).getD []) witFz1171
    (by intro r hr; simp only [witL1171] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1171] at hr; fin_cases hr <;> simp only [witF1171] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1171] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1181 : List ℕ := [697381, 457, 229, 109, 23, 11, 7, 5, 3]
def witF1181 : List (ℕ × List (ℕ × ℕ)) := [(697381, [(2, 1), (7, 1), (109, 1), (457, 1)]), (457, [(2, 1), (229, 1)]), (229, [(2, 1), (5, 1), (23, 1)]), (109, [(2, 1), (5, 1), (11, 1)]), (23, [(2, 3), (3, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1181 : List (ℕ × ℕ) := [(2, 1), (697381, 1)]
theorem cascade_excludes_1181 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1181)
    (hfact : n.factorization 1181 = 2) : False :=
  Cascade.cascade_sound (z := 1181) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1181 (by decide) (fun r => (witF1181.lookup r).getD []) witFz1181
    (by intro r hr; simp only [witL1181] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1181] at hr; fin_cases hr <;> simp only [witF1181] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1181] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1187 : List ℕ := [140897, 1021, 73, 37, 23, 19, 7, 5, 3]
def witF1187 : List (ℕ × List (ℕ × ℕ)) := [(140897, [(2, 1), (3, 1), (23, 1), (1021, 1)]), (1021, [(2, 1), (7, 1), (73, 1)]), (73, [(2, 1), (37, 1)]), (37, [(2, 1), (19, 1)]), (23, [(2, 3), (3, 1)]), (19, [(2, 2), (5, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1187 : List (ℕ × ℕ) := [(2, 1), (5, 1), (140897, 1)]
theorem cascade_excludes_1187 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1187)
    (hfact : n.factorization 1187 = 2) : False :=
  Cascade.cascade_sound (z := 1187) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1187 (by decide) (fun r => (witF1187.lookup r).getD []) witFz1187
    (by intro r hr; simp only [witL1187] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1187] at hr; fin_cases hr <;> simp only [witF1187] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1187] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1193 : List ℕ := [5693, 73, 37, 19, 13, 7, 5, 3]
def witF1193 : List (ℕ × List (ℕ × ℕ)) := [(5693, [(2, 1), (3, 1), (13, 1), (73, 1)]), (73, [(2, 1), (37, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1193 : List (ℕ × ℕ) := [(2, 1), (5, 3), (5693, 1)]
theorem cascade_excludes_1193 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1193)
    (hfact : n.factorization 1193 = 2) : False :=
  Cascade.cascade_sound (z := 1193) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1193 (by decide) (fun r => (witF1193.lookup r).getD []) witFz1193
    (by intro r hr; simp only [witL1193] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1193] at hr; fin_cases hr <;> simp only [witF1193] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1193] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1201 : List ℕ := [1913, 29, 13, 11, 7, 5, 3]
def witF1201 : List (ℕ × List (ℕ × ℕ)) := [(1913, [(2, 1), (3, 1), (11, 1), (29, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (13, [(2, 1), (7, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1201 : List (ℕ × ℕ) := [(2, 1), (13, 1), (29, 1), (1913, 1)]
theorem cascade_excludes_1201 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1201)
    (hfact : n.factorization 1201 = 2) : False :=
  Cascade.cascade_sound (z := 1201) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1201 (by decide) (fun r => (witF1201.lookup r).getD []) witFz1201
    (by intro r hr; simp only [witL1201] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1201] at hr; fin_cases hr <;> simp only [witF1201] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1201] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1213 : List ℕ := [147137, 179, 137, 23, 5, 3]
def witF1213 : List (ℕ × List (ℕ × ℕ)) := [(147137, [(2, 1), (3, 1), (137, 1), (179, 1)]), (179, [(2, 2), (3, 2), (5, 1)]), (137, [(2, 1), (3, 1), (23, 1)]), (23, [(2, 3), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1213 : List (ℕ × ℕ) := [(2, 1), (5, 1), (147137, 1)]
theorem cascade_excludes_1213 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1213)
    (hfact : n.factorization 1213 = 2) : False :=
  Cascade.cascade_sound (z := 1213) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1213 (by decide) (fun r => (witF1213.lookup r).getD []) witFz1213
    (by intro r hr; simp only [witL1213] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1213] at hr; fin_cases hr <;> simp only [witF1213] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1213] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1217 : List ℕ := [11393, 211, 53, 13, 7, 5, 3]
def witF1217 : List (ℕ × List (ℕ × ℕ)) := [(11393, [(2, 1), (3, 3), (211, 1)]), (211, [(2, 2), (53, 1)]), (53, [(2, 1), (3, 3)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1217 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (11393, 1)]
theorem cascade_excludes_1217 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1217)
    (hfact : n.factorization 1217 = 2) : False :=
  Cascade.cascade_sound (z := 1217) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1217 (by decide) (fun r => (witF1217.lookup r).getD []) witFz1217
    (by intro r hr; simp only [witL1217] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1217] at hr; fin_cases hr <;> simp only [witF1217] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1217] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1223 : List ℕ := [401, 373, 67, 17, 11, 5, 3]
def witF1223 : List (ℕ × List (ℕ × ℕ)) := [(401, [(2, 1), (3, 1), (67, 1)]), (373, [(2, 1), (11, 1), (17, 1)]), (67, [(2, 2), (17, 1)]), (17, [(2, 1), (3, 2)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1223 : List (ℕ × ℕ) := [(2, 1), (5, 1), (373, 1), (401, 1)]
theorem cascade_excludes_1223 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1223)
    (hfact : n.factorization 1223 = 2) : False :=
  Cascade.cascade_sound (z := 1223) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1223 (by decide) (fun r => (witF1223.lookup r).getD []) witFz1223
    (by intro r hr; simp only [witL1223] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1223] at hr; fin_cases hr <;> simp only [witF1223] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1223] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1229 : List ℕ := [977, 773, 163, 43, 41, 11, 7, 3]
def witF1229 : List (ℕ × List (ℕ × ℕ)) := [(977, [(2, 1), (3, 1), (163, 1)]), (773, [(2, 1), (3, 2), (43, 1)]), (163, [(2, 2), (41, 1)]), (43, [(2, 2), (11, 1)]), (41, [(2, 1), (3, 1), (7, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz1229 : List (ℕ × ℕ) := [(2, 1), (773, 1), (977, 1)]
theorem cascade_excludes_1229 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1229)
    (hfact : n.factorization 1229 = 2) : False :=
  Cascade.cascade_sound (z := 1229) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1229 (by decide) (fun r => (witF1229.lookup r).getD []) witFz1229
    (by intro r hr; simp only [witL1229] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1229] at hr; fin_cases hr <;> simp only [witF1229] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1229] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1231 : List ℕ := [12421, 6211, 1553, 61, 37, 31, 19, 7, 5, 3]
def witF1231 : List (ℕ × List (ℕ × ℕ)) := [(12421, [(2, 1), (6211, 1)]), (6211, [(2, 2), (1553, 1)]), (1553, [(2, 1), (3, 1), (7, 1), (37, 1)]), (61, [(2, 1), (31, 1)]), (37, [(2, 1), (19, 1)]), (31, [(2, 5)]), (19, [(2, 2), (5, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1231 : List (ℕ × ℕ) := [(2, 1), (61, 1), (12421, 1)]
theorem cascade_excludes_1231 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1231)
    (hfact : n.factorization 1231 = 2) : False :=
  Cascade.cascade_sound (z := 1231) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1231 (by decide) (fun r => (witF1231.lookup r).getD []) witFz1231
    (by intro r hr; simp only [witL1231] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1231] at hr; fin_cases hr <;> simp only [witF1231] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1231] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1237 : List ℕ := [9001, 643, 23, 17, 7, 5, 3]
def witF1237 : List (ℕ × List (ℕ × ℕ)) := [(9001, [(2, 1), (7, 1), (643, 1)]), (643, [(2, 2), (7, 1), (23, 1)]), (23, [(2, 3), (3, 1)]), (17, [(2, 1), (3, 2)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1237 : List (ℕ × ℕ) := [(2, 1), (5, 1), (17, 1), (9001, 1)]
theorem cascade_excludes_1237 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1237)
    (hfact : n.factorization 1237 = 2) : False :=
  Cascade.cascade_sound (z := 1237) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1237 (by decide) (fun r => (witF1237.lookup r).getD []) witFz1237
    (by intro r hr; simp only [witL1237] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1237] at hr; fin_cases hr <;> simp only [witF1237] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1237] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1249 : List ℕ := [14717, 223, 53, 11, 7, 3]
def witF1249 : List (ℕ × List (ℕ × ℕ)) := [(14717, [(2, 1), (3, 1), (11, 1), (223, 1)]), (223, [(2, 5), (7, 1)]), (53, [(2, 1), (3, 3)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz1249 : List (ℕ × ℕ) := [(2, 1), (53, 1), (14717, 1)]
theorem cascade_excludes_1249 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1249)
    (hfact : n.factorization 1249 = 2) : False :=
  Cascade.cascade_sound (z := 1249) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1249 (by decide) (fun r => (witF1249.lookup r).getD []) witFz1249
    (by intro r hr; simp only [witL1249] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1249] at hr; fin_cases hr <;> simp only [witF1249] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1249] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
