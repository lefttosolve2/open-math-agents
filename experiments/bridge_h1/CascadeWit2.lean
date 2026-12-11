import CascadeSound

set_option maxRecDepth 100000
set_option maxHeartbeats 0


def witL277 : List ℕ := [7673, 1279, 5, 3]
def witF277 : List (ℕ × List (ℕ × ℕ)) := [(7673, [(2, 1), (3, 1), (1279, 1)]), (1279, [(2, 8), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz277 : List (ℕ × ℕ) := [(2, 1), (5, 1), (7673, 1)]
theorem cascade_excludes_277 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 277)
    (hfact : n.factorization 277 = 2) : False :=
  Cascade.cascade_sound (z := 277) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL277 (by decide) (fun r => (witF277.lookup r).getD []) witFz277
    (by intro r hr; simp only [witL277] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL277] at hr; fin_cases hr <;> simp only [witF277] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz277] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL281 : List ℕ := [3037, 31, 13, 7]
def witF281 : List (ℕ × List (ℕ × ℕ)) := [(3037, [(2, 1), (7, 2), (31, 1)]), (31, [(2, 5)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)])]
def witFz281 : List (ℕ × ℕ) := [(2, 1), (13, 1), (3037, 1)]
theorem cascade_excludes_281 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 281)
    (hfact : n.factorization 281 = 2) : False :=
  Cascade.cascade_sound (z := 281) (s := 7) (by norm_num) (by norm_num) hn honly hfact
    witL281 (by decide) (fun r => (witF281.lookup r).getD []) witFz281
    (by intro r hr; simp only [witL281] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL281] at hr; fin_cases hr <;> simp only [witF281] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz281] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL283 : List ℕ := [8009, 89, 5, 3]
def witF283 : List (ℕ × List (ℕ × ℕ)) := [(8009, [(2, 1), (3, 2), (5, 1), (89, 1)]), (89, [(2, 1), (3, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz283 : List (ℕ × ℕ) := [(2, 1), (5, 1), (8009, 1)]
theorem cascade_excludes_283 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 283)
    (hfact : n.factorization 283 = 2) : False :=
  Cascade.cascade_sound (z := 283) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL283 (by decide) (fun r => (witF283.lookup r).getD []) witFz283
    (by intro r hr; simp only [witL283] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL283] at hr; fin_cases hr <;> simp only [witF283] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz283] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL293 : List ℕ := [101, 17, 5, 3]
def witF293 : List (ℕ × List (ℕ × ℕ)) := [(101, [(2, 1), (3, 1), (17, 1)]), (17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz293 : List (ℕ × ℕ) := [(2, 1), (5, 2), (17, 1), (101, 1)]
theorem cascade_excludes_293 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 293)
    (hfact : n.factorization 293 = 2) : False :=
  Cascade.cascade_sound (z := 293) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL293 (by decide) (fun r => (witF293.lookup r).getD []) witFz293
    (by intro r hr; simp only [witL293] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL293] at hr; fin_cases hr <;> simp only [witF293] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz293] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL307 : List ℕ := [29, 13, 7, 5, 3]
def witF307 : List (ℕ × List (ℕ × ℕ)) := [(29, [(2, 1), (3, 1), (5, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz307 : List (ℕ × ℕ) := [(2, 1), (5, 3), (13, 1), (29, 1)]
theorem cascade_excludes_307 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 307)
    (hfact : n.factorization 307 = 2) : False :=
  Cascade.cascade_sound (z := 307) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL307 (by decide) (fun r => (witF307.lookup r).getD []) witFz307
    (by intro r hr; simp only [witL307] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL307] at hr; fin_cases hr <;> simp only [witF307] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz307] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL311 : List ℕ := [353, 137, 59, 23, 5, 3]
def witF311 : List (ℕ × List (ℕ × ℕ)) := [(353, [(2, 1), (3, 1), (59, 1)]), (137, [(2, 1), (3, 1), (23, 1)]), (59, [(2, 2), (3, 1), (5, 1)]), (23, [(2, 3), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz311 : List (ℕ × ℕ) := [(2, 1), (137, 1), (353, 1)]
theorem cascade_excludes_311 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 311)
    (hfact : n.factorization 311 = 2) : False :=
  Cascade.cascade_sound (z := 311) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL311 (by decide) (fun r => (witF311.lookup r).getD []) witFz311
    (by intro r hr; simp only [witL311] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL311] at hr; fin_cases hr <;> simp only [witF311] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz311] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL313 : List ℕ := [101, 97, 17, 7, 5, 3]
def witF313 : List (ℕ × List (ℕ × ℕ)) := [(101, [(2, 1), (3, 1), (17, 1)]), (97, [(2, 1), (7, 2)]), (17, [(2, 1), (3, 2)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz313 : List (ℕ × ℕ) := [(2, 1), (5, 1), (97, 1), (101, 1)]
theorem cascade_excludes_313 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 313)
    (hfact : n.factorization 313 = 2) : False :=
  Cascade.cascade_sound (z := 313) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL313 (by decide) (fun r => (witF313.lookup r).getD []) witFz313
    (by intro r hr; simp only [witL313] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL313] at hr; fin_cases hr <;> simp only [witF313] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz313] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL317 : List ℕ := [773, 43, 13, 11, 7, 5, 3]
def witF317 : List (ℕ × List (ℕ × ℕ)) := [(773, [(2, 1), (3, 2), (43, 1)]), (43, [(2, 2), (11, 1)]), (13, [(2, 1), (7, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz317 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (773, 1)]
theorem cascade_excludes_317 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 317)
    (hfact : n.factorization 317 = 2) : False :=
  Cascade.cascade_sound (z := 317) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL317 (by decide) (fun r => (witF317.lookup r).getD []) witFz317
    (by intro r hr; simp only [witL317] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL317] at hr; fin_cases hr <;> simp only [witF317] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz317] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL331 : List ℕ := [1889, 29, 7, 5, 3]
def witF331 : List (ℕ × List (ℕ × ℕ)) := [(1889, [(2, 1), (3, 3), (5, 1), (7, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz331 : List (ℕ × ℕ) := [(2, 1), (29, 1), (1889, 1)]
theorem cascade_excludes_331 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 331)
    (hfact : n.factorization 331 = 2) : False :=
  Cascade.cascade_sound (z := 331) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL331 (by decide) (fun r => (witF331.lookup r).getD []) witFz331
    (by intro r hr; simp only [witL331] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL331] at hr; fin_cases hr <;> simp only [witF331] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz331] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL337 : List ℕ := [277, 139, 41, 7, 5, 3]
def witF337 : List (ℕ × List (ℕ × ℕ)) := [(277, [(2, 1), (139, 1)]), (139, [(2, 2), (5, 1), (7, 1)]), (41, [(2, 1), (3, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz337 : List (ℕ × ℕ) := [(2, 1), (5, 1), (41, 1), (277, 1)]
theorem cascade_excludes_337 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 337)
    (hfact : n.factorization 337 = 2) : False :=
  Cascade.cascade_sound (z := 337) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL337 (by decide) (fun r => (witF337.lookup r).getD []) witFz337
    (by intro r hr; simp only [witL337] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL337] at hr; fin_cases hr <;> simp only [witF337] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz337] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL347 : List ℕ := [12041, 223, 7, 5, 3]
def witF347 : List (ℕ × List (ℕ × ℕ)) := [(12041, [(2, 1), (3, 3), (223, 1)]), (223, [(2, 5), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz347 : List (ℕ × ℕ) := [(2, 1), (5, 1), (12041, 1)]
theorem cascade_excludes_347 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 347)
    (hfact : n.factorization 347 = 2) : False :=
  Cascade.cascade_sound (z := 347) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL347 (by decide) (fun r => (witF347.lookup r).getD []) witFz347
    (by intro r hr; simp only [witL347] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL347] at hr; fin_cases hr <;> simp only [witF347] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz347] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL353 : List ℕ := [733, 367, 23, 17, 5, 3]
def witF353 : List (ℕ × List (ℕ × ℕ)) := [(733, [(2, 1), (367, 1)]), (367, [(2, 4), (23, 1)]), (23, [(2, 3), (3, 1)]), (17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz353 : List (ℕ × ℕ) := [(2, 1), (5, 1), (17, 1), (733, 1)]
theorem cascade_excludes_353 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 353)
    (hfact : n.factorization 353 = 2) : False :=
  Cascade.cascade_sound (z := 353) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL353 (by decide) (fun r => (witF353.lookup r).getD []) witFz353
    (by intro r hr; simp only [witL353] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL353] at hr; fin_cases hr <;> simp only [witF353] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz353] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL359 : List ℕ := [4957, 67, 37, 19, 17, 13, 7, 5, 3]
def witF359 : List (ℕ × List (ℕ × ℕ)) := [(4957, [(2, 1), (37, 1), (67, 1)]), (67, [(2, 2), (17, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz359 : List (ℕ × ℕ) := [(2, 1), (13, 1), (4957, 1)]
theorem cascade_excludes_359 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 359)
    (hfact : n.factorization 359 = 2) : False :=
  Cascade.cascade_sound (z := 359) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL359 (by decide) (fun r => (witF359.lookup r).getD []) witFz359
    (by intro r hr; simp only [witL359] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL359] at hr; fin_cases hr <;> simp only [witF359] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz359] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL367 : List ℕ := [13469, 449, 5, 3]
def witF367 : List (ℕ × List (ℕ × ℕ)) := [(13469, [(2, 1), (3, 1), (5, 1), (449, 1)]), (449, [(2, 1), (3, 2), (5, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz367 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13469, 1)]
theorem cascade_excludes_367 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 367)
    (hfact : n.factorization 367 = 2) : False :=
  Cascade.cascade_sound (z := 367) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL367 (by decide) (fun r => (witF367.lookup r).getD []) witFz367
    (by intro r hr; simp only [witL367] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL367] at hr; fin_cases hr <;> simp only [witF367] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz367] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL373 : List ℕ := [13913, 773, 43, 11, 5, 3]
def witF373 : List (ℕ × List (ℕ × ℕ)) := [(13913, [(2, 1), (3, 2), (773, 1)]), (773, [(2, 1), (3, 2), (43, 1)]), (43, [(2, 2), (11, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz373 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13913, 1)]
theorem cascade_excludes_373 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 373)
    (hfact : n.factorization 373 = 2) : False :=
  Cascade.cascade_sound (z := 373) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL373 (by decide) (fun r => (witF373.lookup r).getD []) witFz373
    (by intro r hr; simp only [witL373] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL373] at hr; fin_cases hr <;> simp only [witF373] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz373] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL379 : List ℕ := [71821, 35911, 67, 17, 3]
def witF379 : List (ℕ × List (ℕ × ℕ)) := [(71821, [(2, 1), (35911, 1)]), (35911, [(2, 3), (67, 2)]), (67, [(2, 2), (17, 1)]), (17, [(2, 1), (3, 2)]), (3, [(2, 2)])]
def witFz379 : List (ℕ × ℕ) := [(2, 1), (71821, 1)]
theorem cascade_excludes_379 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 379)
    (hfact : n.factorization 379 = 2) : False :=
  Cascade.cascade_sound (z := 379) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL379 (by decide) (fun r => (witF379.lookup r).getD []) witFz379
    (by intro r hr; simp only [witL379] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL379] at hr; fin_cases hr <;> simp only [witF379] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz379] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL383 : List ℕ := [14669, 163, 41, 7, 5, 3]
def witF383 : List (ℕ × List (ℕ × ℕ)) := [(14669, [(2, 1), (3, 2), (5, 1), (163, 1)]), (163, [(2, 2), (41, 1)]), (41, [(2, 1), (3, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz383 : List (ℕ × ℕ) := [(2, 1), (5, 1), (14669, 1)]
theorem cascade_excludes_383 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 383)
    (hfact : n.factorization 383 = 2) : False :=
  Cascade.cascade_sound (z := 383) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL383 (by decide) (fun r => (witF383.lookup r).getD []) witFz383
    (by intro r hr; simp only [witL383] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL383] at hr; fin_cases hr <;> simp only [witF383] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz383] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL389 : List ℕ := [2609, 29, 5, 3]
def witF389 : List (ℕ × List (ℕ × ℕ)) := [(2609, [(2, 1), (3, 2), (5, 1), (29, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz389 : List (ℕ × ℕ) := [(2, 1), (29, 1), (2609, 1)]
theorem cascade_excludes_389 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 389)
    (hfact : n.factorization 389 = 2) : False :=
  Cascade.cascade_sound (z := 389) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL389 (by decide) (fun r => (witF389.lookup r).getD []) witFz389
    (by intro r hr; simp only [witL389] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL389] at hr; fin_cases hr <;> simp only [witF389] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz389] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL397 : List ℕ := [15761, 71, 37, 19, 5, 3]
def witF397 : List (ℕ × List (ℕ × ℕ)) := [(15761, [(2, 1), (3, 1), (37, 1), (71, 1)]), (71, [(2, 3), (3, 2)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz397 : List (ℕ × ℕ) := [(2, 1), (5, 1), (15761, 1)]
theorem cascade_excludes_397 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 397)
    (hfact : n.factorization 397 = 2) : False :=
  Cascade.cascade_sound (z := 397) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL397 (by decide) (fun r => (witF397.lookup r).getD []) witFz397
    (by intro r hr; simp only [witL397] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL397] at hr; fin_cases hr <;> simp only [witF397] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz397] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL401 : List ℕ := [53, 41, 37, 19, 7, 5, 3]
def witF401 : List (ℕ × List (ℕ × ℕ)) := [(53, [(2, 1), (3, 3)]), (41, [(2, 1), (3, 1), (7, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz401 : List (ℕ × ℕ) := [(2, 1), (37, 1), (41, 1), (53, 1)]
theorem cascade_excludes_401 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 401)
    (hfact : n.factorization 401 = 2) : False :=
  Cascade.cascade_sound (z := 401) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL401 (by decide) (fun r => (witF401.lookup r).getD []) witFz401
    (by intro r hr; simp only [witL401] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL401] at hr; fin_cases hr <;> simp only [witF401] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz401] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL409 : List ℕ := [83641, 3217, 1609, 23, 13, 7, 5, 3]
def witF409 : List (ℕ × List (ℕ × ℕ)) := [(83641, [(2, 1), (13, 1), (3217, 1)]), (3217, [(2, 1), (1609, 1)]), (1609, [(2, 1), (5, 1), (7, 1), (23, 1)]), (23, [(2, 3), (3, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz409 : List (ℕ × ℕ) := [(2, 1), (83641, 1)]
theorem cascade_excludes_409 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 409)
    (hfact : n.factorization 409 = 2) : False :=
  Cascade.cascade_sound (z := 409) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL409 (by decide) (fun r => (witF409.lookup r).getD []) witFz409
    (by intro r hr; simp only [witL409] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL409] at hr; fin_cases hr <;> simp only [witF409] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz409] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL419 : List ℕ := [2141, 41, 17, 7, 3]
def witF419 : List (ℕ × List (ℕ × ℕ)) := [(2141, [(2, 1), (3, 2), (7, 1), (17, 1)]), (41, [(2, 1), (3, 1), (7, 1)]), (17, [(2, 1), (3, 2)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz419 : List (ℕ × ℕ) := [(2, 1), (41, 1), (2141, 1)]
theorem cascade_excludes_419 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 419)
    (hfact : n.factorization 419 = 2) : False :=
  Cascade.cascade_sound (z := 419) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL419 (by decide) (fun r => (witF419.lookup r).getD []) witFz419
    (by intro r hr; simp only [witL419] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL419] at hr; fin_cases hr <;> simp only [witF419] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz419] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL421 : List ℕ := [401, 67, 17, 13, 7, 3]
def witF421 : List (ℕ × List (ℕ × ℕ)) := [(401, [(2, 1), (3, 1), (67, 1)]), (67, [(2, 2), (17, 1)]), (17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz421 : List (ℕ × ℕ) := [(2, 1), (13, 1), (17, 1), (401, 1)]
theorem cascade_excludes_421 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 421)
    (hfact : n.factorization 421 = 2) : False :=
  Cascade.cascade_sound (z := 421) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL421 (by decide) (fun r => (witF421.lookup r).getD []) witFz421
    (by intro r hr; simp only [witL421] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL421] at hr; fin_cases hr <;> simp only [witF421] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz421] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL431 : List ℕ := [317, 293, 53, 7, 3]
def witF431 : List (ℕ × List (ℕ × ℕ)) := [(317, [(2, 1), (3, 1), (53, 1)]), (293, [(2, 1), (3, 1), (7, 2)]), (53, [(2, 1), (3, 3)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz431 : List (ℕ × ℕ) := [(2, 1), (293, 1), (317, 1)]
theorem cascade_excludes_431 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 431)
    (hfact : n.factorization 431 = 2) : False :=
  Cascade.cascade_sound (z := 431) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL431 (by decide) (fun r => (witF431.lookup r).getD []) witFz431
    (by intro r hr; simp only [witL431] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL431] at hr; fin_cases hr <;> simp only [witF431] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz431] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
