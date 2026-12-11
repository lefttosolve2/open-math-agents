import CascadeSound

set_option maxRecDepth 100000
set_option maxHeartbeats 0


def witL113 : List ℕ := [1277, 71, 5, 3]
def witF113 : List (ℕ × List (ℕ × ℕ)) := [(1277, [(2, 1), (3, 2), (71, 1)]), (71, [(2, 3), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz113 : List (ℕ × ℕ) := [(2, 1), (5, 1), (1277, 1)]
theorem cascade_excludes_113 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 113)
    (hfact : n.factorization 113 = 2) : False :=
  Cascade.cascade_sound (z := 113) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL113 (by decide) (fun r => (witF113.lookup r).getD []) witFz113
    (by intro r hr; simp only [witL113] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL113] at hr; fin_cases hr <;> simp only [witF113] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz113] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL127 : List ℕ := [1613, 269, 5, 3]
def witF127 : List (ℕ × List (ℕ × ℕ)) := [(1613, [(2, 1), (3, 1), (269, 1)]), (269, [(2, 1), (3, 3), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz127 : List (ℕ × ℕ) := [(2, 1), (5, 1), (1613, 1)]
theorem cascade_excludes_127 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 127)
    (hfact : n.factorization 127 = 2) : False :=
  Cascade.cascade_sound (z := 127) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL127 (by decide) (fun r => (witF127.lookup r).getD []) witFz127
    (by intro r hr; simp only [witL127] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL127] at hr; fin_cases hr <;> simp only [witF127] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz127] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL131 : List ℕ := [8581, 613, 307, 11, 7, 3]
def witF131 : List (ℕ × List (ℕ × ℕ)) := [(8581, [(2, 1), (7, 1), (613, 1)]), (613, [(2, 1), (307, 1)]), (307, [(2, 2), (7, 1), (11, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz131 : List (ℕ × ℕ) := [(2, 1), (8581, 1)]
theorem cascade_excludes_131 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 131)
    (hfact : n.factorization 131 = 2) : False :=
  Cascade.cascade_sound (z := 131) (s := 7) (by norm_num) (by norm_num) hn honly hfact
    witL131 (by decide) (fun r => (witF131.lookup r).getD []) witFz131
    (by intro r hr; simp only [witL131] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL131] at hr; fin_cases hr <;> simp only [witF131] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz131] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL137 : List ℕ := [1877, 313, 157, 79, 5, 3]
def witF137 : List (ℕ × List (ℕ × ℕ)) := [(1877, [(2, 1), (3, 1), (313, 1)]), (313, [(2, 1), (157, 1)]), (157, [(2, 1), (79, 1)]), (79, [(2, 4), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz137 : List (ℕ × ℕ) := [(2, 1), (5, 1), (1877, 1)]
theorem cascade_excludes_137 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 137)
    (hfact : n.factorization 137 = 2) : False :=
  Cascade.cascade_sound (z := 137) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL137 (by decide) (fun r => (witF137.lookup r).getD []) witFz137
    (by intro r hr; simp only [witL137] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL137] at hr; fin_cases hr <;> simp only [witF137] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz137] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL149 : List ℕ := [653, 109, 17, 11, 5, 3]
def witF149 : List (ℕ × List (ℕ × ℕ)) := [(653, [(2, 1), (3, 1), (109, 1)]), (109, [(2, 1), (5, 1), (11, 1)]), (17, [(2, 1), (3, 2)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz149 : List (ℕ × ℕ) := [(2, 1), (17, 1), (653, 1)]
theorem cascade_excludes_149 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 149)
    (hfact : n.factorization 149 = 2) : False :=
  Cascade.cascade_sound (z := 149) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL149 (by decide) (fun r => (witF149.lookup r).getD []) witFz149
    (by intro r hr; simp only [witL149] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL149] at hr; fin_cases hr <;> simp only [witF149] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz149] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL151 : List ℕ := [877, 439, 13, 11, 7, 5, 3]
def witF151 : List (ℕ × List (ℕ × ℕ)) := [(877, [(2, 1), (439, 1)]), (439, [(2, 3), (5, 1), (11, 1)]), (13, [(2, 1), (7, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz151 : List (ℕ × ℕ) := [(2, 1), (13, 1), (877, 1)]
theorem cascade_excludes_151 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 151)
    (hfact : n.factorization 151 = 2) : False :=
  Cascade.cascade_sound (z := 151) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL151 (by decide) (fun r => (witF151.lookup r).getD []) witFz151
    (by intro r hr; simp only [witL151] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL151] at hr; fin_cases hr <;> simp only [witF151] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz151] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL157 : List ℕ := [29, 17, 5, 3]
def witF157 : List (ℕ × List (ℕ × ℕ)) := [(29, [(2, 1), (3, 1), (5, 1)]), (17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz157 : List (ℕ × ℕ) := [(2, 1), (5, 2), (17, 1), (29, 1)]
theorem cascade_excludes_157 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 157)
    (hfact : n.factorization 157 = 2) : False :=
  Cascade.cascade_sound (z := 157) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL157 (by decide) (fun r => (witF157.lookup r).getD []) witFz157
    (by intro r hr; simp only [witL157] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL157] at hr; fin_cases hr <;> simp only [witF157] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz157] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL163 : List ℕ := [2657, 443, 37, 19, 5, 3]
def witF163 : List (ℕ × List (ℕ × ℕ)) := [(2657, [(2, 1), (3, 1), (443, 1)]), (443, [(2, 2), (3, 1), (37, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz163 : List (ℕ × ℕ) := [(2, 1), (5, 1), (2657, 1)]
theorem cascade_excludes_163 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 163)
    (hfact : n.factorization 163 = 2) : False :=
  Cascade.cascade_sound (z := 163) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL163 (by decide) (fun r => (witF163.lookup r).getD []) witFz163
    (by intro r hr; simp only [witL163] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL163] at hr; fin_cases hr <;> simp only [witF163] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz163] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL167 : List ℕ := [2789, 31, 5, 3]
def witF167 : List (ℕ × List (ℕ × ℕ)) := [(2789, [(2, 1), (3, 2), (5, 1), (31, 1)]), (31, [(2, 5)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz167 : List (ℕ × ℕ) := [(2, 1), (5, 1), (2789, 1)]
theorem cascade_excludes_167 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 167)
    (hfact : n.factorization 167 = 2) : False :=
  Cascade.cascade_sound (z := 167) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL167 (by decide) (fun r => (witF167.lookup r).getD []) witFz167
    (by intro r hr; simp only [witL167] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL167] at hr; fin_cases hr <;> simp only [witF167] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz167] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL173 : List ℕ := [73, 41, 37, 19, 7, 5, 3]
def witF173 : List (ℕ × List (ℕ × ℕ)) := [(73, [(2, 1), (37, 1)]), (41, [(2, 1), (3, 1), (7, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz173 : List (ℕ × ℕ) := [(2, 1), (5, 1), (41, 1), (73, 1)]
theorem cascade_excludes_173 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 173)
    (hfact : n.factorization 173 = 2) : False :=
  Cascade.cascade_sound (z := 173) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL173 (by decide) (fun r => (witF173.lookup r).getD []) witFz173
    (by intro r hr; simp only [witL173] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL173] at hr; fin_cases hr <;> simp only [witF173] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz173] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL191 : List ℕ := [37, 29, 19, 17, 5, 3]
def witF191 : List (ℕ × List (ℕ × ℕ)) := [(37, [(2, 1), (19, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (19, [(2, 2), (5, 1)]), (17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz191 : List (ℕ × ℕ) := [(2, 1), (17, 1), (29, 1), (37, 1)]
theorem cascade_excludes_191 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 191)
    (hfact : n.factorization 191 = 2) : False :=
  Cascade.cascade_sound (z := 191) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL191 (by decide) (fun r => (witF191.lookup r).getD []) witFz191
    (by intro r hr; simp only [witL191] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL191] at hr; fin_cases hr <;> simp only [witF191] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz191] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL193 : List ℕ := [149, 5, 3]
def witF193 : List (ℕ × List (ℕ × ℕ)) := [(149, [(2, 1), (3, 1), (5, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz193 : List (ℕ × ℕ) := [(2, 1), (5, 3), (149, 1)]
theorem cascade_excludes_193 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 193)
    (hfact : n.factorization 193 = 2) : False :=
  Cascade.cascade_sound (z := 193) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL193 (by decide) (fun r => (witF193.lookup r).getD []) witFz193
    (by intro r hr; simp only [witL193] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL193] at hr; fin_cases hr <;> simp only [witF193] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz193] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL197 : List ℕ := [3881, 647, 5, 3]
def witF197 : List (ℕ × List (ℕ × ℕ)) := [(3881, [(2, 1), (3, 1), (647, 1)]), (647, [(2, 3), (3, 4)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz197 : List (ℕ × ℕ) := [(2, 1), (5, 1), (3881, 1)]
theorem cascade_excludes_197 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 197)
    (hfact : n.factorization 197 = 2) : False :=
  Cascade.cascade_sound (z := 197) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL197 (by decide) (fun r => (witF197.lookup r).getD []) witFz197
    (by intro r hr; simp only [witL197] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL197] at hr; fin_cases hr <;> simp only [witF197] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz197] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL211 : List ℕ := [197, 113, 19, 11, 5, 3]
def witF211 : List (ℕ × List (ℕ × ℕ)) := [(197, [(2, 1), (3, 2), (11, 1)]), (113, [(2, 1), (3, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz211 : List (ℕ × ℕ) := [(2, 1), (113, 1), (197, 1)]
theorem cascade_excludes_211 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 211)
    (hfact : n.factorization 211 = 2) : False :=
  Cascade.cascade_sound (z := 211) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL211 (by decide) (fun r => (witF211.lookup r).getD []) witFz211
    (by intro r hr; simp only [witL211] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL211] at hr; fin_cases hr <;> simp only [witF211] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz211] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL223 : List ℕ := [4973, 829, 83, 7, 5, 3]
def witF223 : List (ℕ × List (ℕ × ℕ)) := [(4973, [(2, 1), (3, 1), (829, 1)]), (829, [(2, 1), (5, 1), (83, 1)]), (83, [(2, 2), (3, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz223 : List (ℕ × ℕ) := [(2, 1), (5, 1), (4973, 1)]
theorem cascade_excludes_223 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 223)
    (hfact : n.factorization 223 = 2) : False :=
  Cascade.cascade_sound (z := 223) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL223 (by decide) (fun r => (witF223.lookup r).getD []) witFz223
    (by intro r hr; simp only [witL223] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL223] at hr; fin_cases hr <;> simp only [witF223] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz223] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL227 : List ℕ := [5153, 859, 43, 11, 5, 3]
def witF227 : List (ℕ × List (ℕ × ℕ)) := [(5153, [(2, 1), (3, 1), (859, 1)]), (859, [(2, 2), (5, 1), (43, 1)]), (43, [(2, 2), (11, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz227 : List (ℕ × ℕ) := [(2, 1), (5, 1), (5153, 1)]
theorem cascade_excludes_227 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 227)
    (hfact : n.factorization 227 = 2) : False :=
  Cascade.cascade_sound (z := 227) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL227 (by decide) (fun r => (witF227.lookup r).getD []) witFz227
    (by intro r hr; simp only [witL227] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL227] at hr; fin_cases hr <;> simp only [witF227] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz227] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL229 : List ℕ := [2017, 1009, 101, 17, 13, 7, 5, 3]
def witF229 : List (ℕ × List (ℕ × ℕ)) := [(2017, [(2, 1), (1009, 1)]), (1009, [(2, 1), (5, 1), (101, 1)]), (101, [(2, 1), (3, 1), (17, 1)]), (17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz229 : List (ℕ × ℕ) := [(2, 1), (13, 1), (2017, 1)]
theorem cascade_excludes_229 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 229)
    (hfact : n.factorization 229 = 2) : False :=
  Cascade.cascade_sound (z := 229) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL229 (by decide) (fun r => (witF229.lookup r).getD []) witFz229
    (by intro r hr; simp only [witL229] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL229] at hr; fin_cases hr <;> simp only [witF229] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz229] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL233 : List ℕ := [89, 61, 31, 5, 3]
def witF233 : List (ℕ × List (ℕ × ℕ)) := [(89, [(2, 1), (3, 2), (5, 1)]), (61, [(2, 1), (31, 1)]), (31, [(2, 5)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz233 : List (ℕ × ℕ) := [(2, 1), (5, 1), (61, 1), (89, 1)]
theorem cascade_excludes_233 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 233)
    (hfact : n.factorization 233 = 2) : False :=
  Cascade.cascade_sound (z := 233) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL233 (by decide) (fun r => (witF233.lookup r).getD []) witFz233
    (by intro r hr; simp only [witL233] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL233] at hr; fin_cases hr <;> simp only [witF233] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz233] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL239 : List ℕ := [13, 7]
def witF239 : List (ℕ × List (ℕ × ℕ)) := [(13, [(2, 1), (7, 1)]), (7, [(2, 3)])]
def witFz239 : List (ℕ × ℕ) := [(2, 1), (13, 4)]
theorem cascade_excludes_239 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 239)
    (hfact : n.factorization 239 = 2) : False :=
  Cascade.cascade_sound (z := 239) (s := 13) (by norm_num) (by norm_num) hn honly hfact
    witL239 (by decide) (fun r => (witF239.lookup r).getD []) witFz239
    (by intro r hr; simp only [witL239] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL239] at hr; fin_cases hr <;> simp only [witF239] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz239] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL241 : List ℕ := [257, 113, 43, 19, 11, 5, 3]
def witF241 : List (ℕ × List (ℕ × ℕ)) := [(257, [(2, 1), (3, 1), (43, 1)]), (113, [(2, 1), (3, 1), (19, 1)]), (43, [(2, 2), (11, 1)]), (19, [(2, 2), (5, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz241 : List (ℕ × ℕ) := [(2, 1), (113, 1), (257, 1)]
theorem cascade_excludes_241 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 241)
    (hfact : n.factorization 241 = 2) : False :=
  Cascade.cascade_sound (z := 241) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL241 (by decide) (fun r => (witF241.lookup r).getD []) witFz241
    (by intro r hr; simp only [witL241] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL241] at hr; fin_cases hr <;> simp only [witF241] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz241] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL251 : List ℕ := [109, 17, 11, 5, 3]
def witF251 : List (ℕ × List (ℕ × ℕ)) := [(109, [(2, 1), (5, 1), (11, 1)]), (17, [(2, 1), (3, 2)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz251 : List (ℕ × ℕ) := [(2, 1), (17, 2), (109, 1)]
theorem cascade_excludes_251 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 251)
    (hfact : n.factorization 251 = 2) : False :=
  Cascade.cascade_sound (z := 251) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL251 (by decide) (fun r => (witF251.lookup r).getD []) witFz251
    (by intro r hr; simp only [witL251] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL251] at hr; fin_cases hr <;> simp only [witF251] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz251] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL257 : List ℕ := [1321, 661, 331, 83, 7, 5, 3]
def witF257 : List (ℕ × List (ℕ × ℕ)) := [(1321, [(2, 1), (661, 1)]), (661, [(2, 1), (331, 1)]), (331, [(2, 2), (83, 1)]), (83, [(2, 2), (3, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz257 : List (ℕ × ℕ) := [(2, 1), (5, 2), (1321, 1)]
theorem cascade_excludes_257 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (hfact : n.factorization 257 = 2) : False :=
  Cascade.cascade_sound (z := 257) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL257 (by decide) (fun r => (witF257.lookup r).getD []) witFz257
    (by intro r hr; simp only [witL257] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL257] at hr; fin_cases hr <;> simp only [witF257] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz257] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL263 : List ℕ := [6917, 1153, 577, 17, 5, 3]
def witF263 : List (ℕ × List (ℕ × ℕ)) := [(6917, [(2, 1), (3, 1), (1153, 1)]), (1153, [(2, 1), (577, 1)]), (577, [(2, 1), (17, 2)]), (17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz263 : List (ℕ × ℕ) := [(2, 1), (5, 1), (6917, 1)]
theorem cascade_excludes_263 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 263)
    (hfact : n.factorization 263 = 2) : False :=
  Cascade.cascade_sound (z := 263) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL263 (by decide) (fun r => (witF263.lookup r).getD []) witFz263
    (by intro r hr; simp only [witL263] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL263] at hr; fin_cases hr <;> simp only [witF263] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz263] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL269 : List ℕ := [373, 97, 17, 11, 7, 3]
def witF269 : List (ℕ × List (ℕ × ℕ)) := [(373, [(2, 1), (11, 1), (17, 1)]), (97, [(2, 1), (7, 2)]), (17, [(2, 1), (3, 2)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz269 : List (ℕ × ℕ) := [(2, 1), (97, 1), (373, 1)]
theorem cascade_excludes_269 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 269)
    (hfact : n.factorization 269 = 2) : False :=
  Cascade.cascade_sound (z := 269) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL269 (by decide) (fun r => (witF269.lookup r).getD []) witFz269
    (by intro r hr; simp only [witL269] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL269] at hr; fin_cases hr <;> simp only [witF269] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz269] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
