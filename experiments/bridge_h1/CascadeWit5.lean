import CascadeSound

set_option maxRecDepth 100000
set_option maxHeartbeats 0


def witL751 : List ℕ := [282001, 20143, 1259, 7, 5, 3]
def witF751 : List (ℕ × List (ℕ × ℕ)) := [(282001, [(2, 1), (7, 1), (20143, 1)]), (20143, [(2, 4), (1259, 1)]), (1259, [(2, 2), (3, 2), (5, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz751 : List (ℕ × ℕ) := [(2, 1), (282001, 1)]
theorem cascade_excludes_751 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 751)
    (hfact : n.factorization 751 = 2) : False :=
  Cascade.cascade_sound (z := 751) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL751 (by decide) (fun r => (witF751.lookup r).getD []) witFz751
    (by intro r hr; simp only [witL751] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL751] at hr; fin_cases hr <;> simp only [witF751] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz751] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL757 : List ℕ := [157, 79, 73, 37, 19, 5, 3]
def witF757 : List (ℕ × List (ℕ × ℕ)) := [(157, [(2, 1), (79, 1)]), (79, [(2, 4), (5, 1)]), (73, [(2, 1), (37, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz757 : List (ℕ × ℕ) := [(2, 1), (5, 2), (73, 1), (157, 1)]
theorem cascade_excludes_757 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 757)
    (hfact : n.factorization 757 = 2) : False :=
  Cascade.cascade_sound (z := 757) (s := 5) (by norm_num) (by norm_num) hn honly hfact
    witL757 (by decide) (fun r => (witF757.lookup r).getD []) witFz757
    (by intro r hr; simp only [witL757] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL757] at hr; fin_cases hr <;> simp only [witF757] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz757] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL761 : List ℕ := [17033, 167, 17, 7, 3]
def witF761 : List (ℕ × List (ℕ × ℕ)) := [(17033, [(2, 1), (3, 1), (17, 1), (167, 1)]), (167, [(2, 3), (3, 1), (7, 1)]), (17, [(2, 1), (3, 2)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz761 : List (ℕ × ℕ) := [(2, 1), (17, 1), (17033, 1)]
theorem cascade_excludes_761 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 761)
    (hfact : n.factorization 761 = 2) : False :=
  Cascade.cascade_sound (z := 761) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL761 (by decide) (fun r => (witF761.lookup r).getD []) witFz761
    (by intro r hr; simp only [witL761] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL761] at hr; fin_cases hr <;> simp only [witF761] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz761] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL769 : List ℕ := [17393, 223, 17, 13, 7, 3]
def witF769 : List (ℕ × List (ℕ × ℕ)) := [(17393, [(2, 1), (3, 1), (13, 1), (223, 1)]), (223, [(2, 5), (7, 1)]), (17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz769 : List (ℕ × ℕ) := [(2, 1), (17, 1), (17393, 1)]
theorem cascade_excludes_769 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 769)
    (hfact : n.factorization 769 = 2) : False :=
  Cascade.cascade_sound (z := 769) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL769 (by decide) (fun r => (witF769.lookup r).getD []) witFz769
    (by intro r hr; simp only [witL769] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL769] at hr; fin_cases hr <;> simp only [witF769] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz769] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL773 : List ℕ := [59753, 433, 31, 23, 7, 5, 3]
def witF773 : List (ℕ × List (ℕ × ℕ)) := [(59753, [(2, 1), (3, 1), (23, 1), (433, 1)]), (433, [(2, 1), (7, 1), (31, 1)]), (31, [(2, 5)]), (23, [(2, 3), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz773 : List (ℕ × ℕ) := [(2, 1), (5, 1), (59753, 1)]
theorem cascade_excludes_773 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 773)
    (hfact : n.factorization 773 = 2) : False :=
  Cascade.cascade_sound (z := 773) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL773 (by decide) (fun r => (witF773.lookup r).getD []) witFz773
    (by intro r hr; simp only [witL773] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL773] at hr; fin_cases hr <;> simp only [witF773] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz773] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL787 : List ℕ := [257, 241, 43, 11, 5, 3]
def witF787 : List (ℕ × List (ℕ × ℕ)) := [(257, [(2, 1), (3, 1), (43, 1)]), (241, [(2, 1), (11, 2)]), (43, [(2, 2), (11, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz787 : List (ℕ × ℕ) := [(2, 1), (5, 1), (241, 1), (257, 1)]
theorem cascade_excludes_787 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 787)
    (hfact : n.factorization 787 = 2) : False :=
  Cascade.cascade_sound (z := 787) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL787 (by decide) (fun r => (witF787.lookup r).getD []) witFz787
    (by intro r hr; simp only [witL787] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL787] at hr; fin_cases hr <;> simp only [witF787] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz787] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL797 : List ℕ := [63521, 3529, 353, 59, 5, 3]
def witF797 : List (ℕ × List (ℕ × ℕ)) := [(63521, [(2, 1), (3, 2), (3529, 1)]), (3529, [(2, 1), (5, 1), (353, 1)]), (353, [(2, 1), (3, 1), (59, 1)]), (59, [(2, 2), (3, 1), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz797 : List (ℕ × ℕ) := [(2, 1), (5, 1), (63521, 1)]
theorem cascade_excludes_797 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 797)
    (hfact : n.factorization 797 = 2) : False :=
  Cascade.cascade_sound (z := 797) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL797 (by decide) (fun r => (witF797.lookup r).getD []) witFz797
    (by intro r hr; simp only [witL797] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL797] at hr; fin_cases hr <;> simp only [witF797] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz797] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL809 : List ℕ := [1429, 229, 23, 13, 11, 7, 5, 3]
def witF809 : List (ℕ × List (ℕ × ℕ)) := [(1429, [(2, 1), (5, 1), (11, 1), (13, 1)]), (229, [(2, 1), (5, 1), (23, 1)]), (23, [(2, 3), (3, 1)]), (13, [(2, 1), (7, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz809 : List (ℕ × ℕ) := [(2, 1), (229, 1), (1429, 1)]
theorem cascade_excludes_809 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 809)
    (hfact : n.factorization 809 = 2) : False :=
  Cascade.cascade_sound (z := 809) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL809 (by decide) (fun r => (witF809.lookup r).getD []) witFz809
    (by intro r hr; simp only [witL809] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL809] at hr; fin_cases hr <;> simp only [witF809] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz809] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL811 : List ℕ := [617, 103, 41, 13, 7, 3]
def witF811 : List (ℕ × List (ℕ × ℕ)) := [(617, [(2, 1), (3, 1), (103, 1)]), (103, [(2, 3), (13, 1)]), (41, [(2, 1), (3, 1), (7, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz811 : List (ℕ × ℕ) := [(2, 1), (13, 1), (41, 1), (617, 1)]
theorem cascade_excludes_811 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 811)
    (hfact : n.factorization 811 = 2) : False :=
  Cascade.cascade_sound (z := 811) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL811 (by decide) (fun r => (witF811.lookup r).getD []) witFz811
    (by intro r hr; simp only [witL811] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL811] at hr; fin_cases hr <;> simp only [witF811] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz811] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL821 : List ℕ := [337021, 181, 19, 13, 7, 5, 3]
def witF821 : List (ℕ × List (ℕ × ℕ)) := [(337021, [(2, 1), (7, 2), (19, 1), (181, 1)]), (181, [(2, 1), (7, 1), (13, 1)]), (19, [(2, 2), (5, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz821 : List (ℕ × ℕ) := [(2, 1), (337021, 1)]
theorem cascade_excludes_821 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 821)
    (hfact : n.factorization 821 = 2) : False :=
  Cascade.cascade_sound (z := 821) (s := 7) (by norm_num) (by norm_num) hn honly hfact
    witL821 (by decide) (fun r => (witF821.lookup r).getD []) witFz821
    (by intro r hr; simp only [witL821] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL821] at hr; fin_cases hr <;> simp only [witF821] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz821] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL823 : List ℕ := [67733, 71, 53, 5, 3]
def witF823 : List (ℕ × List (ℕ × ℕ)) := [(67733, [(2, 1), (3, 2), (53, 1), (71, 1)]), (71, [(2, 3), (3, 2)]), (53, [(2, 1), (3, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz823 : List (ℕ × ℕ) := [(2, 1), (5, 1), (67733, 1)]
theorem cascade_excludes_823 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 823)
    (hfact : n.factorization 823 = 2) : False :=
  Cascade.cascade_sound (z := 823) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL823 (by decide) (fun r => (witF823.lookup r).getD []) witFz823
    (by intro r hr; simp only [witL823] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL823] at hr; fin_cases hr <;> simp only [witF823] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz823] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL827 : List ℕ := [5261, 877, 439, 13, 11, 7, 5, 3]
def witF827 : List (ℕ × List (ℕ × ℕ)) := [(5261, [(2, 1), (3, 1), (877, 1)]), (877, [(2, 1), (439, 1)]), (439, [(2, 3), (5, 1), (11, 1)]), (13, [(2, 1), (7, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz827 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (5261, 1)]
theorem cascade_excludes_827 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 827)
    (hfact : n.factorization 827 = 2) : False :=
  Cascade.cascade_sound (z := 827) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL827 (by decide) (fun r => (witF827.lookup r).getD []) witFz827
    (by intro r hr; simp only [witL827] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL827] at hr; fin_cases hr <;> simp only [witF827] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz827] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL829 : List ℕ := [41, 29, 17, 7, 5, 3]
def witF829 : List (ℕ × List (ℕ × ℕ)) := [(41, [(2, 1), (3, 1), (7, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (17, [(2, 1), (3, 2)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz829 : List (ℕ × ℕ) := [(2, 1), (17, 2), (29, 1), (41, 1)]
theorem cascade_excludes_829 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 829)
    (hfact : n.factorization 829 = 2) : False :=
  Cascade.cascade_sound (z := 829) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL829 (by decide) (fun r => (witF829.lookup r).getD []) witFz829
    (by intro r hr; simp only [witL829] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL829] at hr; fin_cases hr <;> simp only [witF829] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz829] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL839 : List ℕ := [3229, 109, 19, 17, 11, 5, 3]
def witF839 : List (ℕ × List (ℕ × ℕ)) := [(3229, [(2, 1), (5, 1), (17, 1), (19, 1)]), (109, [(2, 1), (5, 1), (11, 1)]), (19, [(2, 2), (5, 1)]), (17, [(2, 1), (3, 2)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz839 : List (ℕ × ℕ) := [(2, 1), (109, 1), (3229, 1)]
theorem cascade_excludes_839 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 839)
    (hfact : n.factorization 839 = 2) : False :=
  Cascade.cascade_sound (z := 839) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL839 (by decide) (fun r => (witF839.lookup r).getD []) witFz839
    (by intro r hr; simp only [witL839] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL839] at hr; fin_cases hr <;> simp only [witF839] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz839] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL853 : List ℕ := [193, 97, 29, 13, 7, 5, 3]
def witF853 : List (ℕ × List (ℕ × ℕ)) := [(193, [(2, 1), (97, 1)]), (97, [(2, 1), (7, 2)]), (29, [(2, 1), (3, 1), (5, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz853 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (29, 1), (193, 1)]
theorem cascade_excludes_853 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 853)
    (hfact : n.factorization 853 = 2) : False :=
  Cascade.cascade_sound (z := 853) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL853 (by decide) (fun r => (witF853.lookup r).getD []) witFz853
    (by intro r hr; simp only [witL853] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL853] at hr; fin_cases hr <;> simp only [witF853] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz853] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL857 : List ℕ := [397, 199, 37, 19, 5, 3]
def witF857 : List (ℕ × List (ℕ × ℕ)) := [(397, [(2, 1), (199, 1)]), (199, [(2, 3), (5, 2)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz857 : List (ℕ × ℕ) := [(2, 1), (5, 2), (37, 1), (397, 1)]
theorem cascade_excludes_857 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 857)
    (hfact : n.factorization 857 = 2) : False :=
  Cascade.cascade_sound (z := 857) (s := 5) (by norm_num) (by norm_num) hn honly hfact
    witL857 (by decide) (fun r => (witF857.lookup r).getD []) witFz857
    (by intro r hr; simp only [witL857] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL857] at hr; fin_cases hr <;> simp only [witF857] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz857] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL859 : List ℕ := [2693, 449, 137, 23, 5, 3]
def witF859 : List (ℕ × List (ℕ × ℕ)) := [(2693, [(2, 1), (3, 1), (449, 1)]), (449, [(2, 1), (3, 2), (5, 2)]), (137, [(2, 1), (3, 1), (23, 1)]), (23, [(2, 3), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz859 : List (ℕ × ℕ) := [(2, 1), (137, 1), (2693, 1)]
theorem cascade_excludes_859 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 859)
    (hfact : n.factorization 859 = 2) : False :=
  Cascade.cascade_sound (z := 859) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL859 (by decide) (fun r => (witF859.lookup r).getD []) witFz859
    (by intro r hr; simp only [witL859] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL859] at hr; fin_cases hr <;> simp only [witF859] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz859] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL863 : List ℕ := [337, 17, 13, 7, 5, 3]
def witF863 : List (ℕ × List (ℕ × ℕ)) := [(337, [(2, 1), (13, 2)]), (17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz863 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (17, 1), (337, 1)]
theorem cascade_excludes_863 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 863)
    (hfact : n.factorization 863 = 2) : False :=
  Cascade.cascade_sound (z := 863) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL863 (by decide) (fun r => (witF863.lookup r).getD []) witFz863
    (by intro r hr; simp only [witL863] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL863] at hr; fin_cases hr <;> simp only [witF863] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz863] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL877 : List ℕ := [76913, 4273, 2137, 1069, 107, 5, 3]
def witF877 : List (ℕ × List (ℕ × ℕ)) := [(76913, [(2, 1), (3, 2), (4273, 1)]), (4273, [(2, 1), (2137, 1)]), (2137, [(2, 1), (1069, 1)]), (1069, [(2, 1), (5, 1), (107, 1)]), (107, [(2, 2), (3, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz877 : List (ℕ × ℕ) := [(2, 1), (5, 1), (76913, 1)]
theorem cascade_excludes_877 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 877)
    (hfact : n.factorization 877 = 2) : False :=
  Cascade.cascade_sound (z := 877) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL877 (by decide) (fun r => (witF877.lookup r).getD []) witFz877
    (by intro r hr; simp only [witL877] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL877] at hr; fin_cases hr <;> simp only [witF877] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz877] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL881 : List ℕ := [388081, 3181, 61, 43, 37, 31, 19, 11, 5, 3]
def witF881 : List (ℕ × List (ℕ × ℕ)) := [(388081, [(2, 1), (61, 1), (3181, 1)]), (3181, [(2, 1), (37, 1), (43, 1)]), (61, [(2, 1), (31, 1)]), (43, [(2, 2), (11, 1)]), (37, [(2, 1), (19, 1)]), (31, [(2, 5)]), (19, [(2, 2), (5, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz881 : List (ℕ × ℕ) := [(2, 1), (388081, 1)]
theorem cascade_excludes_881 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 881)
    (hfact : n.factorization 881 = 2) : False :=
  Cascade.cascade_sound (z := 881) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL881 (by decide) (fun r => (witF881.lookup r).getD []) witFz881
    (by intro r hr; simp only [witL881] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL881] at hr; fin_cases hr <;> simp only [witF881] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz881] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL883 : List ℕ := [77969, 113, 23, 19, 5, 3]
def witF883 : List (ℕ × List (ℕ × ℕ)) := [(77969, [(2, 1), (3, 1), (5, 1), (23, 1), (113, 1)]), (113, [(2, 1), (3, 1), (19, 1)]), (23, [(2, 3), (3, 1)]), (19, [(2, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz883 : List (ℕ × ℕ) := [(2, 1), (5, 1), (77969, 1)]
theorem cascade_excludes_883 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 883)
    (hfact : n.factorization 883 = 2) : False :=
  Cascade.cascade_sound (z := 883) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL883 (by decide) (fun r => (witF883.lookup r).getD []) witFz883
    (by intro r hr; simp only [witL883] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL883] at hr; fin_cases hr <;> simp only [witF883] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz883] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL887 : List ℕ := [2713, 59, 29, 23, 5, 3]
def witF887 : List (ℕ × List (ℕ × ℕ)) := [(2713, [(2, 1), (23, 1), (59, 1)]), (59, [(2, 2), (3, 1), (5, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (23, [(2, 3), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz887 : List (ℕ × ℕ) := [(2, 1), (5, 1), (29, 1), (2713, 1)]
theorem cascade_excludes_887 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 887)
    (hfact : n.factorization 887 = 2) : False :=
  Cascade.cascade_sound (z := 887) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL887 (by decide) (fun r => (witF887.lookup r).getD []) witFz887
    (by intro r hr; simp only [witL887] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL887] at hr; fin_cases hr <;> simp only [witF887] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz887] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL907 : List ℕ := [16453, 433, 31, 19, 7, 5, 3]
def witF907 : List (ℕ × List (ℕ × ℕ)) := [(16453, [(2, 1), (19, 1), (433, 1)]), (433, [(2, 1), (7, 1), (31, 1)]), (31, [(2, 5)]), (19, [(2, 2), (5, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz907 : List (ℕ × ℕ) := [(2, 1), (5, 2), (16453, 1)]
theorem cascade_excludes_907 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 907)
    (hfact : n.factorization 907 = 2) : False :=
  Cascade.cascade_sound (z := 907) (s := 5) (by norm_num) (by norm_num) hn honly hfact
    witL907 (by decide) (fun r => (witF907.lookup r).getD []) witFz907
    (by intro r hr; simp only [witL907] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL907] at hr; fin_cases hr <;> simp only [witF907] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz907] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL911 : List ℕ := [349, 41, 29, 7, 5, 3]
def witF911 : List (ℕ × List (ℕ × ℕ)) := [(349, [(2, 1), (5, 2), (7, 1)]), (41, [(2, 1), (3, 1), (7, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz911 : List (ℕ × ℕ) := [(2, 1), (29, 1), (41, 1), (349, 1)]
theorem cascade_excludes_911 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 911)
    (hfact : n.factorization 911 = 2) : False :=
  Cascade.cascade_sound (z := 911) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL911 (by decide) (fun r => (witF911.lookup r).getD []) witFz911
    (by intro r hr; simp only [witL911] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL911] at hr; fin_cases hr <;> simp only [witF911] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz911] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
