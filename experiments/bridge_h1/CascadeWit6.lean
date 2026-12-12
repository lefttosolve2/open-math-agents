import CascadeSound

set_option maxRecDepth 100000
set_option maxHeartbeats 0


def witL919 : List ℕ := [113, 101, 37, 19, 17, 5, 3]
def witF919 : List (ℕ × List (ℕ × ℕ)) := [(113, [(2, 1), (3, 1), (19, 1)]), (101, [(2, 1), (3, 1), (17, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz919 : List (ℕ × ℕ) := [(2, 1), (37, 1), (101, 1), (113, 1)]
theorem cascade_excludes_919 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 919)
    (hfact : n.factorization 919 = 2) : False :=
  Cascade.cascade_sound (z := 919) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL919 (by decide) (fun r => (witF919.lookup r).getD []) witFz919
    (by intro r hr; simp only [witL919] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL919] at hr; fin_cases hr <;> simp only [witF919] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz919] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL929 : List ℕ := [431521, 2371, 593, 13, 11, 7, 3]
def witF929 : List (ℕ × List (ℕ × ℕ)) := [(431521, [(2, 1), (7, 1), (13, 1), (2371, 1)]), (2371, [(2, 2), (593, 1)]), (593, [(2, 1), (3, 3), (11, 1)]), (13, [(2, 1), (7, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz929 : List (ℕ × ℕ) := [(2, 1), (431521, 1)]
theorem cascade_excludes_929 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 929)
    (hfact : n.factorization 929 = 2) : False :=
  Cascade.cascade_sound (z := 929) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL929 (by decide) (fun r => (witF929.lookup r).getD []) witFz929
    (by intro r hr; simp only [witL929] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL929] at hr; fin_cases hr <;> simp only [witF929] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz929] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL937 : List ℕ := [87797, 14633, 271, 17, 5, 3]
def witF937 : List (ℕ × List (ℕ × ℕ)) := [(87797, [(2, 1), (3, 1), (14633, 1)]), (14633, [(2, 1), (3, 3), (271, 1)]), (271, [(2, 4), (17, 1)]), (17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz937 : List (ℕ × ℕ) := [(2, 1), (5, 1), (87797, 1)]
theorem cascade_excludes_937 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 937)
    (hfact : n.factorization 937 = 2) : False :=
  Cascade.cascade_sound (z := 937) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL937 (by decide) (fun r => (witF937.lookup r).getD []) witFz937
    (by intro r hr; simp only [witL937] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL937] at hr; fin_cases hr <;> simp only [witF937] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz937] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL941 : List ℕ := [34057, 17029, 131, 13, 11, 7, 5, 3]
def witF941 : List (ℕ × List (ℕ × ℕ)) := [(34057, [(2, 1), (17029, 1)]), (17029, [(2, 1), (5, 1), (13, 1), (131, 1)]), (131, [(2, 2), (3, 1), (11, 1)]), (13, [(2, 1), (7, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz941 : List (ℕ × ℕ) := [(2, 1), (13, 1), (34057, 1)]
theorem cascade_excludes_941 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 941)
    (hfact : n.factorization 941 = 2) : False :=
  Cascade.cascade_sound (z := 941) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL941 (by decide) (fun r => (witF941.lookup r).getD []) witFz941
    (by intro r hr; simp only [witL941] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL941] at hr; fin_cases hr <;> simp only [witF941] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz941] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL947 : List ℕ := [89681, 14947, 101, 37, 19, 17, 5, 3]
def witF947 : List (ℕ × List (ℕ × ℕ)) := [(89681, [(2, 1), (3, 1), (14947, 1)]), (14947, [(2, 2), (37, 1), (101, 1)]), (101, [(2, 1), (3, 1), (17, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz947 : List (ℕ × ℕ) := [(2, 1), (5, 1), (89681, 1)]
theorem cascade_excludes_947 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 947)
    (hfact : n.factorization 947 = 2) : False :=
  Cascade.cascade_sound (z := 947) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL947 (by decide) (fun r => (witF947.lookup r).getD []) witFz947
    (by intro r hr; simp only [witL947] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL947] at hr; fin_cases hr <;> simp only [witF947] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz947] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL953 : List ℕ := [90821, 15137, 29, 5, 3]
def witF953 : List (ℕ × List (ℕ × ℕ)) := [(90821, [(2, 1), (3, 1), (15137, 1)]), (15137, [(2, 1), (3, 2), (29, 2)]), (29, [(2, 1), (3, 1), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz953 : List (ℕ × ℕ) := [(2, 1), (5, 1), (90821, 1)]
theorem cascade_excludes_953 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 953)
    (hfact : n.factorization 953 = 2) : False :=
  Cascade.cascade_sound (z := 953) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL953 (by decide) (fun r => (witF953.lookup r).getD []) witFz953
    (by intro r hr; simp only [witL953] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL953] at hr; fin_cases hr <;> simp only [witF953] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz953] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL967 : List ℕ := [7193, 109, 13, 11, 7, 5, 3]
def witF967 : List (ℕ × List (ℕ × ℕ)) := [(7193, [(2, 1), (3, 1), (11, 1), (109, 1)]), (109, [(2, 1), (5, 1), (11, 1)]), (13, [(2, 1), (7, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz967 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (7193, 1)]
theorem cascade_excludes_967 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 967)
    (hfact : n.factorization 967 = 2) : False :=
  Cascade.cascade_sound (z := 967) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL967 (by decide) (fun r => (witF967.lookup r).getD []) witFz967
    (by intro r hr; simp only [witL967] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL967] at hr; fin_cases hr <;> simp only [witF967] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz967] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL971 : List ℕ := [2393, 197, 19, 11, 7, 5, 3]
def witF971 : List (ℕ × List (ℕ × ℕ)) := [(2393, [(2, 1), (3, 2), (7, 1), (19, 1)]), (197, [(2, 1), (3, 2), (11, 1)]), (19, [(2, 2), (5, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz971 : List (ℕ × ℕ) := [(2, 1), (197, 1), (2393, 1)]
theorem cascade_excludes_971 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 971)
    (hfact : n.factorization 971 = 2) : False :=
  Cascade.cascade_sound (z := 971) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL971 (by decide) (fun r => (witF971.lookup r).getD []) witFz971
    (by intro r hr; simp only [witL971] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL971] at hr; fin_cases hr <;> simp only [witF971] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz971] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL977 : List ℕ := [1801, 53, 17, 5, 3]
def witF977 : List (ℕ × List (ℕ × ℕ)) := [(1801, [(2, 1), (17, 1), (53, 1)]), (53, [(2, 1), (3, 3)]), (17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz977 : List (ℕ × ℕ) := [(2, 1), (5, 1), (53, 1), (1801, 1)]
theorem cascade_excludes_977 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 977)
    (hfact : n.factorization 977 = 2) : False :=
  Cascade.cascade_sound (z := 977) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL977 (by decide) (fun r => (witF977.lookup r).getD []) witFz977
    (by intro r hr; simp only [witL977] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL977] at hr; fin_cases hr <;> simp only [witF977] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz977] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL983 : List ℕ := [7433, 59, 13, 7, 5, 3]
def witF983 : List (ℕ × List (ℕ × ℕ)) := [(7433, [(2, 1), (3, 2), (7, 1), (59, 1)]), (59, [(2, 2), (3, 1), (5, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz983 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (7433, 1)]
theorem cascade_excludes_983 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 983)
    (hfact : n.factorization 983 = 2) : False :=
  Cascade.cascade_sound (z := 983) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL983 (by decide) (fun r => (witF983.lookup r).getD []) witFz983
    (by intro r hr; simp only [witL983] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL983] at hr; fin_cases hr <;> simp only [witF983] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz983] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL991 : List ℕ := [491041, 245521, 122761, 61381, 653, 109, 47, 11, 5, 3]
def witF991 : List (ℕ × List (ℕ × ℕ)) := [(491041, [(2, 1), (245521, 1)]), (245521, [(2, 1), (122761, 1)]), (122761, [(2, 1), (61381, 1)]), (61381, [(2, 1), (47, 1), (653, 1)]), (653, [(2, 1), (3, 1), (109, 1)]), (109, [(2, 1), (5, 1), (11, 1)]), (47, [(2, 4), (3, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz991 : List (ℕ × ℕ) := [(2, 1), (491041, 1)]
theorem cascade_excludes_991 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 991)
    (hfact : n.factorization 991 = 2) : False :=
  Cascade.cascade_sound (z := 991) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL991 (by decide) (fun r => (witF991.lookup r).getD []) witFz991
    (by intro r hr; simp only [witL991] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL991] at hr; fin_cases hr <;> simp only [witF991] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz991] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL997 : List ℕ := [99401, 16567, 109, 19, 11, 5, 3]
def witF997 : List (ℕ × List (ℕ × ℕ)) := [(99401, [(2, 1), (3, 1), (16567, 1)]), (16567, [(2, 3), (19, 1), (109, 1)]), (109, [(2, 1), (5, 1), (11, 1)]), (19, [(2, 2), (5, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz997 : List (ℕ × ℕ) := [(2, 1), (5, 1), (99401, 1)]
theorem cascade_excludes_997 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 997)
    (hfact : n.factorization 997 = 2) : False :=
  Cascade.cascade_sound (z := 997) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL997 (by decide) (fun r => (witF997.lookup r).getD []) witFz997
    (by intro r hr; simp only [witL997] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL997] at hr; fin_cases hr <;> simp only [witF997] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz997] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1009 : List ℕ := [39157, 2797, 1399, 13, 7, 5, 3]
def witF1009 : List (ℕ × List (ℕ × ℕ)) := [(39157, [(2, 1), (7, 1), (2797, 1)]), (2797, [(2, 1), (1399, 1)]), (1399, [(2, 3), (5, 2), (7, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1009 : List (ℕ × ℕ) := [(2, 1), (13, 1), (39157, 1)]
theorem cascade_excludes_1009 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1009)
    (hfact : n.factorization 1009 = 2) : False :=
  Cascade.cascade_sound (z := 1009) (s := 5) (by norm_num) (by norm_num) hn honly hfact
    witL1009 (by decide) (fun r => (witF1009.lookup r).getD []) witFz1009
    (by intro r hr; simp only [witL1009] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1009] at hr; fin_cases hr <;> simp only [witF1009] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1009] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1013 : List ℕ := [1153, 577, 89, 17, 5, 3]
def witF1013 : List (ℕ × List (ℕ × ℕ)) := [(1153, [(2, 1), (577, 1)]), (577, [(2, 1), (17, 2)]), (89, [(2, 1), (3, 2), (5, 1)]), (17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1013 : List (ℕ × ℕ) := [(2, 1), (5, 1), (89, 1), (1153, 1)]
theorem cascade_excludes_1013 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1013)
    (hfact : n.factorization 1013 = 2) : False :=
  Cascade.cascade_sound (z := 1013) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1013 (by decide) (fun r => (witF1013.lookup r).getD []) witFz1013
    (by intro r hr; simp only [witL1013] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1013] at hr; fin_cases hr <;> simp only [witF1013] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1013] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1019 : List ℕ := [39937, 1051, 263, 19, 13, 11, 7, 5, 3]
def witF1019 : List (ℕ × List (ℕ × ℕ)) := [(39937, [(2, 1), (19, 1), (1051, 1)]), (1051, [(2, 2), (263, 1)]), (263, [(2, 3), (3, 1), (11, 1)]), (19, [(2, 2), (5, 1)]), (13, [(2, 1), (7, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1019 : List (ℕ × ℕ) := [(2, 1), (13, 1), (39937, 1)]
theorem cascade_excludes_1019 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1019)
    (hfact : n.factorization 1019 = 2) : False :=
  Cascade.cascade_sound (z := 1019) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1019 (by decide) (fun r => (witF1019.lookup r).getD []) witFz1019
    (by intro r hr; simp only [witL1019] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1019] at hr; fin_cases hr <;> simp only [witF1019] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1019] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1021 : List ℕ := [2237, 373, 233, 17, 13, 11, 7, 3]
def witF1021 : List (ℕ × List (ℕ × ℕ)) := [(2237, [(2, 1), (3, 1), (373, 1)]), (373, [(2, 1), (11, 1), (17, 1)]), (233, [(2, 1), (3, 2), (13, 1)]), (17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz1021 : List (ℕ × ℕ) := [(2, 1), (233, 1), (2237, 1)]
theorem cascade_excludes_1021 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1021)
    (hfact : n.factorization 1021 = 2) : False :=
  Cascade.cascade_sound (z := 1021) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1021 (by decide) (fun r => (witF1021.lookup r).getD []) witFz1021
    (by intro r hr; simp only [witL1021] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1021] at hr; fin_cases hr <;> simp only [witF1021] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1021] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1031 : List ℕ := [531481, 37963, 9491, 113, 19, 7, 5, 3]
def witF1031 : List (ℕ × List (ℕ × ℕ)) := [(531481, [(2, 1), (7, 1), (37963, 1)]), (37963, [(2, 2), (9491, 1)]), (9491, [(2, 2), (3, 1), (7, 1), (113, 1)]), (113, [(2, 1), (3, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1031 : List (ℕ × ℕ) := [(2, 1), (531481, 1)]
theorem cascade_excludes_1031 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1031)
    (hfact : n.factorization 1031 = 2) : False :=
  Cascade.cascade_sound (z := 1031) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1031 (by decide) (fun r => (witF1031.lookup r).getD []) witFz1031
    (by intro r hr; simp only [witL1031] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1031] at hr; fin_cases hr <;> simp only [witF1031] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1031] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1033 : List ℕ := [6277, 73, 43, 37, 19, 17, 11, 5, 3]
def witF1033 : List (ℕ × List (ℕ × ℕ)) := [(6277, [(2, 1), (43, 1), (73, 1)]), (73, [(2, 1), (37, 1)]), (43, [(2, 2), (11, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (17, [(2, 1), (3, 2)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1033 : List (ℕ × ℕ) := [(2, 1), (5, 1), (17, 1), (6277, 1)]
theorem cascade_excludes_1033 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1033)
    (hfact : n.factorization 1033 = 2) : False :=
  Cascade.cascade_sound (z := 1033) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1033 (by decide) (fun r => (witF1033.lookup r).getD []) witFz1033
    (by intro r hr; simp only [witL1033] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1033] at hr; fin_cases hr <;> simp only [witF1033] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1033] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1039 : List ℕ := [539761, 3697, 73, 43, 37, 19, 11, 5, 3]
def witF1039 : List (ℕ × List (ℕ × ℕ)) := [(539761, [(2, 1), (73, 1), (3697, 1)]), (3697, [(2, 1), (43, 2)]), (73, [(2, 1), (37, 1)]), (43, [(2, 2), (11, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1039 : List (ℕ × ℕ) := [(2, 1), (539761, 1)]
theorem cascade_excludes_1039 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1039)
    (hfact : n.factorization 1039 = 2) : False :=
  Cascade.cascade_sound (z := 1039) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1039 (by decide) (fun r => (witF1039.lookup r).getD []) witFz1039
    (by intro r hr; simp only [witL1039] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1039] at hr; fin_cases hr <;> simp only [witF1039] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1039] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1049 : List ℕ := [7537, 3769, 73, 37, 29, 19, 13, 7, 5, 3]
def witF1049 : List (ℕ × List (ℕ × ℕ)) := [(7537, [(2, 1), (3769, 1)]), (3769, [(2, 1), (5, 1), (13, 1), (29, 1)]), (73, [(2, 1), (37, 1)]), (37, [(2, 1), (19, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (19, [(2, 2), (5, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1049 : List (ℕ × ℕ) := [(2, 1), (73, 1), (7537, 1)]
theorem cascade_excludes_1049 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1049)
    (hfact : n.factorization 1049 = 2) : False :=
  Cascade.cascade_sound (z := 1049) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1049 (by decide) (fun r => (witF1049.lookup r).getD []) witFz1049
    (by intro r hr; simp only [witL1049] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1049] at hr; fin_cases hr <;> simp only [witF1049] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1049] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1051 : List ℕ := [552301, 276151, 34519, 863, 5, 3]
def witF1051 : List (ℕ × List (ℕ × ℕ)) := [(552301, [(2, 1), (276151, 1)]), (276151, [(2, 3), (34519, 1)]), (34519, [(2, 3), (5, 1), (863, 1)]), (863, [(2, 5), (3, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1051 : List (ℕ × ℕ) := [(2, 1), (552301, 1)]
theorem cascade_excludes_1051 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1051)
    (hfact : n.factorization 1051 = 2) : False :=
  Cascade.cascade_sound (z := 1051) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1051 (by decide) (fun r => (witF1051.lookup r).getD []) witFz1051
    (by intro r hr; simp only [witL1051] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1051] at hr; fin_cases hr <;> simp only [witF1051] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1051] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1061 : List ℕ := [1493, 83, 29, 13, 7, 5, 3]
def witF1061 : List (ℕ × List (ℕ × ℕ)) := [(1493, [(2, 1), (3, 2), (83, 1)]), (83, [(2, 2), (3, 1), (7, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1061 : List (ℕ × ℕ) := [(2, 1), (13, 1), (29, 1), (1493, 1)]
theorem cascade_excludes_1061 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1061)
    (hfact : n.factorization 1061 = 2) : False :=
  Cascade.cascade_sound (z := 1061) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1061 (by decide) (fun r => (witF1061.lookup r).getD []) witFz1061
    (by intro r hr; simp only [witL1061] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1061] at hr; fin_cases hr <;> simp only [witF1061] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1061] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1063 : List ℕ := [112997, 509, 37, 19, 17, 5, 3]
def witF1063 : List (ℕ × List (ℕ × ℕ)) := [(112997, [(2, 1), (3, 1), (37, 1), (509, 1)]), (509, [(2, 1), (3, 1), (5, 1), (17, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1063 : List (ℕ × ℕ) := [(2, 1), (5, 1), (112997, 1)]
theorem cascade_excludes_1063 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1063)
    (hfact : n.factorization 1063 = 2) : False :=
  Cascade.cascade_sound (z := 1063) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1063 (by decide) (fun r => (witF1063.lookup r).getD []) witFz1063
    (by intro r hr; simp only [witL1063] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1063] at hr; fin_cases hr <;> simp only [witF1063] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1063] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL1069 : List ℕ := [571381, 40813, 20407, 2551, 29, 11, 7, 5, 3]
def witF1069 : List (ℕ × List (ℕ × ℕ)) := [(571381, [(2, 1), (7, 1), (40813, 1)]), (40813, [(2, 1), (20407, 1)]), (20407, [(2, 3), (2551, 1)]), (2551, [(2, 3), (11, 1), (29, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1069 : List (ℕ × ℕ) := [(2, 1), (571381, 1)]
theorem cascade_excludes_1069 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1069)
    (hfact : n.factorization 1069 = 2) : False :=
  Cascade.cascade_sound (z := 1069) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1069 (by decide) (fun r => (witF1069.lookup r).getD []) witFz1069
    (by intro r hr; simp only [witL1069] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1069] at hr; fin_cases hr <;> simp only [witF1069] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1069] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
