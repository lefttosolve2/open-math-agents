import CascadeSound

set_option maxRecDepth 100000
set_option maxHeartbeats 0


def witL7 : List ℕ := [5, 3]
def witF7 : List (ℕ × List (ℕ × ℕ)) := [(5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz7 : List (ℕ × ℕ) := [(2, 1), (5, 2)]
theorem cascade_excludes_7 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 7)
    (hfact : n.factorization 7 = 2) : False :=
  Cascade.cascade_sound (z := 7) (s := 5) (by norm_num) (by norm_num) hn honly hfact
    witL7 (by decide) (fun r => (witF7.lookup r).getD []) witFz7
    (by intro r hr; simp only [witL7] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL7] at hr; fin_cases hr <;> simp only [witF7] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz7] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL13 : List ℕ := [17, 5, 3]
def witF13 : List (ℕ × List (ℕ × ℕ)) := [(17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz13 : List (ℕ × ℕ) := [(2, 1), (5, 1), (17, 1)]
theorem cascade_excludes_13 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 13)
    (hfact : n.factorization 13 = 2) : False :=
  Cascade.cascade_sound (z := 13) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL13 (by decide) (fun r => (witF13.lookup r).getD []) witFz13
    (by intro r hr; simp only [witL13] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL13] at hr; fin_cases hr <;> simp only [witF13] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz13] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL17 : List ℕ := [29, 5, 3]
def witF17 : List (ℕ × List (ℕ × ℕ)) := [(29, [(2, 1), (3, 1), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz17 : List (ℕ × ℕ) := [(2, 1), (5, 1), (29, 1)]
theorem cascade_excludes_17 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hfact : n.factorization 17 = 2) : False :=
  Cascade.cascade_sound (z := 17) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL17 (by decide) (fun r => (witF17.lookup r).getD []) witFz17
    (by intro r hr; simp only [witL17] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL17] at hr; fin_cases hr <;> simp only [witF17] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz17] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL19 : List ℕ := [181, 13, 7]
def witF19 : List (ℕ × List (ℕ × ℕ)) := [(181, [(2, 1), (7, 1), (13, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)])]
def witFz19 : List (ℕ × ℕ) := [(2, 1), (181, 1)]
theorem cascade_excludes_19 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (hfact : n.factorization 19 = 2) : False :=
  Cascade.cascade_sound (z := 19) (s := 7) (by norm_num) (by norm_num) hn honly hfact
    witL19 (by decide) (fun r => (witF19.lookup r).getD []) witFz19
    (by intro r hr; simp only [witL19] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL19] at hr; fin_cases hr <;> simp only [witF19] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz19] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL23 : List ℕ := [53, 5, 3]
def witF23 : List (ℕ × List (ℕ × ℕ)) := [(53, [(2, 1), (3, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz23 : List (ℕ × ℕ) := [(2, 1), (5, 1), (53, 1)]
theorem cascade_excludes_23 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (hfact : n.factorization 23 = 2) : False :=
  Cascade.cascade_sound (z := 23) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL23 (by decide) (fun r => (witF23.lookup r).getD []) witFz23
    (by intro r hr; simp only [witL23] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL23] at hr; fin_cases hr <;> simp only [witF23] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz23] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL29 : List ℕ := [421, 211, 53, 3]
def witF29 : List (ℕ × List (ℕ × ℕ)) := [(421, [(2, 1), (211, 1)]), (211, [(2, 2), (53, 1)]), (53, [(2, 1), (3, 3)]), (3, [(2, 2)])]
def witFz29 : List (ℕ × ℕ) := [(2, 1), (421, 1)]
theorem cascade_excludes_29 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 29)
    (hfact : n.factorization 29 = 2) : False :=
  Cascade.cascade_sound (z := 29) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL29 (by decide) (fun r => (witF29.lookup r).getD []) witFz29
    (by intro r hr; simp only [witL29] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL29] at hr; fin_cases hr <;> simp only [witF29] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz29] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL37 : List ℕ := [137, 23, 5, 3]
def witF37 : List (ℕ × List (ℕ × ℕ)) := [(137, [(2, 1), (3, 1), (23, 1)]), (23, [(2, 3), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz37 : List (ℕ × ℕ) := [(2, 1), (5, 1), (137, 1)]
theorem cascade_excludes_37 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 37)
    (hfact : n.factorization 37 = 2) : False :=
  Cascade.cascade_sound (z := 37) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL37 (by decide) (fun r => (witF37.lookup r).getD []) witFz37
    (by intro r hr; simp only [witL37] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL37] at hr; fin_cases hr <;> simp only [witF37] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz37] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL41 : List ℕ := [29, 5, 3]
def witF41 : List (ℕ × List (ℕ × ℕ)) := [(29, [(2, 1), (3, 1), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz41 : List (ℕ × ℕ) := [(2, 1), (29, 2)]
theorem cascade_excludes_41 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (hfact : n.factorization 41 = 2) : False :=
  Cascade.cascade_sound (z := 41) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL41 (by decide) (fun r => (witF41.lookup r).getD []) witFz41
    (by intro r hr; simp only [witL41] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL41] at hr; fin_cases hr <;> simp only [witF41] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz41] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL43 : List ℕ := [37, 19, 5, 3]
def witF43 : List (ℕ × List (ℕ × ℕ)) := [(37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz43 : List (ℕ × ℕ) := [(2, 1), (5, 2), (37, 1)]
theorem cascade_excludes_43 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 43)
    (hfact : n.factorization 43 = 2) : False :=
  Cascade.cascade_sound (z := 43) (s := 5) (by norm_num) (by norm_num) hn honly hfact
    witL43 (by decide) (fun r => (witF43.lookup r).getD []) witFz43
    (by intro r hr; simp only [witL43] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL43] at hr; fin_cases hr <;> simp only [witF43] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz43] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL47 : List ℕ := [17, 13, 7, 5, 3]
def witF47 : List (ℕ × List (ℕ × ℕ)) := [(17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz47 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (17, 1)]
theorem cascade_excludes_47 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 47)
    (hfact : n.factorization 47 = 2) : False :=
  Cascade.cascade_sound (z := 47) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL47 (by decide) (fun r => (witF47.lookup r).getD []) witFz47
    (by intro r hr; simp only [witL47] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL47] at hr; fin_cases hr <;> simp only [witF47] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz47] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL53 : List ℕ := [281, 47, 5, 3]
def witF53 : List (ℕ × List (ℕ × ℕ)) := [(281, [(2, 1), (3, 1), (47, 1)]), (47, [(2, 4), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz53 : List (ℕ × ℕ) := [(2, 1), (5, 1), (281, 1)]
theorem cascade_excludes_53 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (hfact : n.factorization 53 = 2) : False :=
  Cascade.cascade_sound (z := 53) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL53 (by decide) (fun r => (witF53.lookup r).getD []) witFz53
    (by intro r hr; simp only [witL53] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL53] at hr; fin_cases hr <;> simp only [witF53] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz53] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL59 : List ℕ := [1741, 67, 17, 13, 7, 3]
def witF59 : List (ℕ × List (ℕ × ℕ)) := [(1741, [(2, 1), (13, 1), (67, 1)]), (67, [(2, 2), (17, 1)]), (17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz59 : List (ℕ × ℕ) := [(2, 1), (1741, 1)]
theorem cascade_excludes_59 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 59)
    (hfact : n.factorization 59 = 2) : False :=
  Cascade.cascade_sound (z := 59) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL59 (by decide) (fun r => (witF59.lookup r).getD []) witFz59
    (by intro r hr; simp only [witL59] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL59] at hr; fin_cases hr <;> simp only [witF59] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz59] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL61 : List ℕ := [1861, 19, 7, 5, 3]
def witF61 : List (ℕ × List (ℕ × ℕ)) := [(1861, [(2, 1), (7, 2), (19, 1)]), (19, [(2, 2), (5, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz61 : List (ℕ × ℕ) := [(2, 1), (1861, 1)]
theorem cascade_excludes_61 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 61)
    (hfact : n.factorization 61 = 2) : False :=
  Cascade.cascade_sound (z := 61) (s := 7) (by norm_num) (by norm_num) hn honly hfact
    witL61 (by decide) (fun r => (witF61.lookup r).getD []) witFz61
    (by intro r hr; simp only [witL61] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL61] at hr; fin_cases hr <;> simp only [witF61] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz61] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL67 : List ℕ := [449, 5, 3]
def witF67 : List (ℕ × List (ℕ × ℕ)) := [(449, [(2, 1), (3, 2), (5, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz67 : List (ℕ × ℕ) := [(2, 1), (5, 1), (449, 1)]
theorem cascade_excludes_67 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 67)
    (hfact : n.factorization 67 = 2) : False :=
  Cascade.cascade_sound (z := 67) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL67 (by decide) (fun r => (witF67.lookup r).getD []) witFz67
    (by intro r hr; simp only [witL67] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL67] at hr; fin_cases hr <;> simp only [witF67] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz67] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL71 : List ℕ := [2521, 97, 13, 7]
def witF71 : List (ℕ × List (ℕ × ℕ)) := [(2521, [(2, 1), (13, 1), (97, 1)]), (97, [(2, 1), (7, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)])]
def witFz71 : List (ℕ × ℕ) := [(2, 1), (2521, 1)]
theorem cascade_excludes_71 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 71)
    (hfact : n.factorization 71 = 2) : False :=
  Cascade.cascade_sound (z := 71) (s := 7) (by norm_num) (by norm_num) hn honly hfact
    witL71 (by decide) (fun r => (witF71.lookup r).getD []) witFz71
    (by intro r hr; simp only [witL71] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL71] at hr; fin_cases hr <;> simp only [witF71] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz71] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL73 : List ℕ := [41, 13, 7, 5, 3]
def witF73 : List (ℕ × List (ℕ × ℕ)) := [(41, [(2, 1), (3, 1), (7, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz73 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (41, 1)]
theorem cascade_excludes_73 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 73)
    (hfact : n.factorization 73 = 2) : False :=
  Cascade.cascade_sound (z := 73) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL73 (by decide) (fun r => (witF73.lookup r).getD []) witFz73
    (by intro r hr; simp only [witL73] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL73] at hr; fin_cases hr <;> simp only [witF73] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz73] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL79 : List ℕ := [3121, 223, 7]
def witF79 : List (ℕ × List (ℕ × ℕ)) := [(3121, [(2, 1), (7, 1), (223, 1)]), (223, [(2, 5), (7, 1)]), (7, [(2, 3)])]
def witFz79 : List (ℕ × ℕ) := [(2, 1), (3121, 1)]
theorem cascade_excludes_79 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 79)
    (hfact : n.factorization 79 = 2) : False :=
  Cascade.cascade_sound (z := 79) (s := 7) (by norm_num) (by norm_num) hn honly hfact
    witL79 (by decide) (fun r => (witF79.lookup r).getD []) witFz79
    (by intro r hr; simp only [witL79] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL79] at hr; fin_cases hr <;> simp only [witF79] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz79] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL83 : List ℕ := [53, 13, 7, 5, 3]
def witF83 : List (ℕ × List (ℕ × ℕ)) := [(53, [(2, 1), (3, 3)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz83 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (53, 1)]
theorem cascade_excludes_83 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 83)
    (hfact : n.factorization 83 = 2) : False :=
  Cascade.cascade_sound (z := 83) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL83 (by decide) (fun r => (witF83.lookup r).getD []) witFz83
    (by intro r hr; simp only [witL83] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL83] at hr; fin_cases hr <;> simp only [witF83] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz83] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL89 : List ℕ := [233, 17, 13, 7, 3]
def witF89 : List (ℕ × List (ℕ × ℕ)) := [(233, [(2, 1), (3, 2), (13, 1)]), (17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz89 : List (ℕ × ℕ) := [(2, 1), (17, 1), (233, 1)]
theorem cascade_excludes_89 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 89)
    (hfact : n.factorization 89 = 2) : False :=
  Cascade.cascade_sound (z := 89) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL89 (by decide) (fun r => (witF89.lookup r).getD []) witFz89
    (by intro r hr; simp only [witL89] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL89] at hr; fin_cases hr <;> simp only [witF89] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz89] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL97 : List ℕ := [941, 157, 79, 5, 3]
def witF97 : List (ℕ × List (ℕ × ℕ)) := [(941, [(2, 1), (3, 1), (157, 1)]), (157, [(2, 1), (79, 1)]), (79, [(2, 4), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz97 : List (ℕ × ℕ) := [(2, 1), (5, 1), (941, 1)]
theorem cascade_excludes_97 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 97)
    (hfact : n.factorization 97 = 2) : False :=
  Cascade.cascade_sound (z := 97) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL97 (by decide) (fun r => (witF97.lookup r).getD []) witFz97
    (by intro r hr; simp only [witL97] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL97] at hr; fin_cases hr <;> simp only [witF97] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz97] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL101 : List ℕ := [5101, 2551, 29, 11, 5, 3]
def witF101 : List (ℕ × List (ℕ × ℕ)) := [(5101, [(2, 1), (2551, 1)]), (2551, [(2, 3), (11, 1), (29, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz101 : List (ℕ × ℕ) := [(2, 1), (5101, 1)]
theorem cascade_excludes_101 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 101)
    (hfact : n.factorization 101 = 2) : False :=
  Cascade.cascade_sound (z := 101) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL101 (by decide) (fun r => (witF101.lookup r).getD []) witFz101
    (by intro r hr; simp only [witL101] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL101] at hr; fin_cases hr <;> simp only [witF101] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz101] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL103 : List ℕ := [1061, 59, 5, 3]
def witF103 : List (ℕ × List (ℕ × ℕ)) := [(1061, [(2, 1), (3, 2), (59, 1)]), (59, [(2, 2), (3, 1), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz103 : List (ℕ × ℕ) := [(2, 1), (5, 1), (1061, 1)]
theorem cascade_excludes_103 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 103)
    (hfact : n.factorization 103 = 2) : False :=
  Cascade.cascade_sound (z := 103) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL103 (by decide) (fun r => (witF103.lookup r).getD []) witFz103
    (by intro r hr; simp only [witL103] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL103] at hr; fin_cases hr <;> simp only [witF103] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz103] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL107 : List ℕ := [229, 23, 5, 3]
def witF107 : List (ℕ × List (ℕ × ℕ)) := [(229, [(2, 1), (5, 1), (23, 1)]), (23, [(2, 3), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz107 : List (ℕ × ℕ) := [(2, 1), (5, 2), (229, 1)]
theorem cascade_excludes_107 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 107)
    (hfact : n.factorization 107 = 2) : False :=
  Cascade.cascade_sound (z := 107) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL107 (by decide) (fun r => (witF107.lookup r).getD []) witFz107
    (by intro r hr; simp only [witL107] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL107] at hr; fin_cases hr <;> simp only [witF107] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz107] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL109 : List ℕ := [457, 229, 23, 13, 7, 5, 3]
def witF109 : List (ℕ × List (ℕ × ℕ)) := [(457, [(2, 1), (229, 1)]), (229, [(2, 1), (5, 1), (23, 1)]), (23, [(2, 3), (3, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz109 : List (ℕ × ℕ) := [(2, 1), (13, 1), (457, 1)]
theorem cascade_excludes_109 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 109)
    (hfact : n.factorization 109 = 2) : False :=
  Cascade.cascade_sound (z := 109) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL109 (by decide) (fun r => (witF109.lookup r).getD []) witFz109
    (by intro r hr; simp only [witL109] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL109] at hr; fin_cases hr <;> simp only [witF109] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz109] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
