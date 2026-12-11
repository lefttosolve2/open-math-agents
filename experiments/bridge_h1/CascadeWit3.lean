import CascadeSound

set_option maxRecDepth 100000
set_option maxHeartbeats 0


def witL433 : List ℕ := [18749, 5, 3]
def witF433 : List (ℕ × List (ℕ × ℕ)) := [(18749, [(2, 1), (3, 1), (5, 5)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz433 : List (ℕ × ℕ) := [(2, 1), (5, 1), (18749, 1)]
theorem cascade_excludes_433 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 433)
    (hfact : n.factorization 433 = 2) : False :=
  Cascade.cascade_sound (z := 433) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL433 (by decide) (fun r => (witF433.lookup r).getD []) witFz433
    (by intro r hr; simp only [witL433] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL433] at hr; fin_cases hr <;> simp only [witF433] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz433] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL439 : List ℕ := [557, 173, 31, 29, 5, 3]
def witF439 : List (ℕ × List (ℕ × ℕ)) := [(557, [(2, 1), (3, 2), (31, 1)]), (173, [(2, 1), (3, 1), (29, 1)]), (31, [(2, 5)]), (29, [(2, 1), (3, 1), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz439 : List (ℕ × ℕ) := [(2, 1), (173, 1), (557, 1)]
theorem cascade_excludes_439 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 439)
    (hfact : n.factorization 439 = 2) : False :=
  Cascade.cascade_sound (z := 439) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL439 (by decide) (fun r => (witF439.lookup r).getD []) witFz439
    (by intro r hr; simp only [witL439] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL439] at hr; fin_cases hr <;> simp only [witF439] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz439] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL443 : List ℕ := [157, 79, 5, 3]
def witF443 : List (ℕ × List (ℕ × ℕ)) := [(157, [(2, 1), (79, 1)]), (79, [(2, 4), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz443 : List (ℕ × ℕ) := [(2, 1), (5, 4), (157, 1)]
theorem cascade_excludes_443 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 443)
    (hfact : n.factorization 443 = 2) : False :=
  Cascade.cascade_sound (z := 443) (s := 5) (by norm_num) (by norm_num) hn honly hfact
    witL443 (by decide) (fun r => (witF443.lookup r).getD []) witFz443
    (by intro r hr; simp only [witL443] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL443] at hr; fin_cases hr <;> simp only [witF443] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz443] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL449 : List ℕ := [100801, 3877, 277, 139, 13, 7, 5, 3]
def witF449 : List (ℕ × List (ℕ × ℕ)) := [(100801, [(2, 1), (13, 1), (3877, 1)]), (3877, [(2, 1), (7, 1), (277, 1)]), (277, [(2, 1), (139, 1)]), (139, [(2, 2), (5, 1), (7, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz449 : List (ℕ × ℕ) := [(2, 1), (100801, 1)]
theorem cascade_excludes_449 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 449)
    (hfact : n.factorization 449 = 2) : False :=
  Cascade.cascade_sound (z := 449) (s := 7) (by norm_num) (by norm_num) hn honly hfact
    witL449 (by decide) (fun r => (witF449.lookup r).getD []) witFz449
    (by intro r hr; simp only [witL449] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL449] at hr; fin_cases hr <;> simp only [witF449] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz449] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL457 : List ℕ := [4177, 2089, 19, 11, 5, 3]
def witF457 : List (ℕ × List (ℕ × ℕ)) := [(4177, [(2, 1), (2089, 1)]), (2089, [(2, 1), (5, 1), (11, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz457 : List (ℕ × ℕ) := [(2, 1), (5, 2), (4177, 1)]
theorem cascade_excludes_457 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 457)
    (hfact : n.factorization 457 = 2) : False :=
  Cascade.cascade_sound (z := 457) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL457 (by decide) (fun r => (witF457.lookup r).getD []) witFz457
    (by intro r hr; simp only [witL457] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL457] at hr; fin_cases hr <;> simp only [witF457] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz457] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL461 : List ℕ := [106261, 67, 61, 31, 17, 13, 7, 3]
def witF461 : List (ℕ × List (ℕ × ℕ)) := [(106261, [(2, 1), (13, 1), (61, 1), (67, 1)]), (67, [(2, 2), (17, 1)]), (61, [(2, 1), (31, 1)]), (31, [(2, 5)]), (17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz461 : List (ℕ × ℕ) := [(2, 1), (106261, 1)]
theorem cascade_excludes_461 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 461)
    (hfact : n.factorization 461 = 2) : False :=
  Cascade.cascade_sound (z := 461) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL461 (by decide) (fun r => (witF461.lookup r).getD []) witFz461
    (by intro r hr; simp only [witL461] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL461] at hr; fin_cases hr <;> simp only [witF461] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz461] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL463 : List ℕ := [97, 17, 13, 7, 5, 3]
def witF463 : List (ℕ × List (ℕ × ℕ)) := [(97, [(2, 1), (7, 2)]), (17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz463 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (17, 1), (97, 1)]
theorem cascade_excludes_463 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 463)
    (hfact : n.factorization 463 = 2) : False :=
  Cascade.cascade_sound (z := 463) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL463 (by decide) (fun r => (witF463.lookup r).getD []) witFz463
    (by intro r hr; simp only [witL463] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL463] at hr; fin_cases hr <;> simp only [witF463] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz463] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL467 : List ℕ := [193, 113, 97, 19, 7, 5, 3]
def witF467 : List (ℕ × List (ℕ × ℕ)) := [(193, [(2, 1), (97, 1)]), (113, [(2, 1), (3, 1), (19, 1)]), (97, [(2, 1), (7, 2)]), (19, [(2, 2), (5, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz467 : List (ℕ × ℕ) := [(2, 1), (5, 1), (113, 1), (193, 1)]
theorem cascade_excludes_467 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 467)
    (hfact : n.factorization 467 = 2) : False :=
  Cascade.cascade_sound (z := 467) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL467 (by decide) (fun r => (witF467.lookup r).getD []) witFz467
    (by intro r hr; simp only [witL467] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL467] at hr; fin_cases hr <;> simp only [witF467] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz467] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL479 : List ℕ := [1289, 89, 43, 11, 5, 3]
def witF479 : List (ℕ × List (ℕ × ℕ)) := [(1289, [(2, 1), (3, 1), (5, 1), (43, 1)]), (89, [(2, 1), (3, 2), (5, 1)]), (43, [(2, 2), (11, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz479 : List (ℕ × ℕ) := [(2, 1), (89, 1), (1289, 1)]
theorem cascade_excludes_479 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 479)
    (hfact : n.factorization 479 = 2) : False :=
  Cascade.cascade_sound (z := 479) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL479 (by decide) (fun r => (witF479.lookup r).getD []) witFz479
    (by intro r hr; simp only [witL479] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL479] at hr; fin_cases hr <;> simp only [witF479] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz479] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL487 : List ℕ := [641, 107, 37, 19, 5, 3]
def witF487 : List (ℕ × List (ℕ × ℕ)) := [(641, [(2, 1), (3, 1), (107, 1)]), (107, [(2, 2), (3, 3)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz487 : List (ℕ × ℕ) := [(2, 1), (5, 1), (37, 1), (641, 1)]
theorem cascade_excludes_487 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 487)
    (hfact : n.factorization 487 = 2) : False :=
  Cascade.cascade_sound (z := 487) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL487 (by decide) (fun r => (witF487.lookup r).getD []) witFz487
    (by intro r hr; simp only [witL487] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL487] at hr; fin_cases hr <;> simp only [witF487] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz487] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL491 : List ℕ := [809, 149, 5, 3]
def witF491 : List (ℕ × List (ℕ × ℕ)) := [(809, [(2, 1), (3, 4), (5, 1)]), (149, [(2, 1), (3, 1), (5, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz491 : List (ℕ × ℕ) := [(2, 1), (149, 1), (809, 1)]
theorem cascade_excludes_491 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 491)
    (hfact : n.factorization 491 = 2) : False :=
  Cascade.cascade_sound (z := 491) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL491 (by decide) (fun r => (witF491.lookup r).getD []) witFz491
    (by intro r hr; simp only [witL491] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL491] at hr; fin_cases hr <;> simp only [witF491] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz491] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL503 : List ℕ := [25301, 4217, 37, 19, 5, 3]
def witF503 : List (ℕ × List (ℕ × ℕ)) := [(25301, [(2, 1), (3, 1), (4217, 1)]), (4217, [(2, 1), (3, 1), (19, 1), (37, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz503 : List (ℕ × ℕ) := [(2, 1), (5, 1), (25301, 1)]
theorem cascade_excludes_503 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 503)
    (hfact : n.factorization 503 = 2) : False :=
  Cascade.cascade_sound (z := 503) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL503 (by decide) (fun r => (witF503.lookup r).getD []) witFz503
    (by intro r hr; simp only [witL503] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL503] at hr; fin_cases hr <;> simp only [witF503] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz503] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL509 : List ℕ := [461, 281, 47, 11, 7, 3]
def witF509 : List (ℕ × List (ℕ × ℕ)) := [(461, [(2, 1), (3, 1), (7, 1), (11, 1)]), (281, [(2, 1), (3, 1), (47, 1)]), (47, [(2, 4), (3, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz509 : List (ℕ × ℕ) := [(2, 1), (281, 1), (461, 1)]
theorem cascade_excludes_509 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 509)
    (hfact : n.factorization 509 = 2) : False :=
  Cascade.cascade_sound (z := 509) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL509 (by decide) (fun r => (witF509.lookup r).getD []) witFz509
    (by intro r hr; simp only [witL509] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL509] at hr; fin_cases hr <;> simp only [witF509] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz509] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL521 : List ℕ := [135721, 859, 79, 43, 11, 5, 3]
def witF521 : List (ℕ × List (ℕ × ℕ)) := [(135721, [(2, 1), (79, 1), (859, 1)]), (859, [(2, 2), (5, 1), (43, 1)]), (79, [(2, 4), (5, 1)]), (43, [(2, 2), (11, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz521 : List (ℕ × ℕ) := [(2, 1), (135721, 1)]
theorem cascade_excludes_521 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 521)
    (hfact : n.factorization 521 = 2) : False :=
  Cascade.cascade_sound (z := 521) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL521 (by decide) (fun r => (witF521.lookup r).getD []) witFz521
    (by intro r hr; simp only [witL521] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL521] at hr; fin_cases hr <;> simp only [witF521] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz521] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL523 : List ℕ := [1609, 23, 17, 7, 5, 3]
def witF523 : List (ℕ × List (ℕ × ℕ)) := [(1609, [(2, 1), (5, 1), (7, 1), (23, 1)]), (23, [(2, 3), (3, 1)]), (17, [(2, 1), (3, 2)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz523 : List (ℕ × ℕ) := [(2, 1), (5, 1), (17, 1), (1609, 1)]
theorem cascade_excludes_523 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 523)
    (hfact : n.factorization 523 = 2) : False :=
  Cascade.cascade_sound (z := 523) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL523 (by decide) (fun r => (witF523.lookup r).getD []) witFz523
    (by intro r hr; simp only [witL523] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL523] at hr; fin_cases hr <;> simp only [witF523] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz523] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL541 : List ℕ := [11257, 433, 31, 13, 7]
def witF541 : List (ℕ × List (ℕ × ℕ)) := [(11257, [(2, 1), (13, 1), (433, 1)]), (433, [(2, 1), (7, 1), (31, 1)]), (31, [(2, 5)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)])]
def witFz541 : List (ℕ × ℕ) := [(2, 1), (13, 1), (11257, 1)]
theorem cascade_excludes_541 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 541)
    (hfact : n.factorization 541 = 2) : False :=
  Cascade.cascade_sound (z := 541) (s := 7) (by norm_num) (by norm_num) hn honly hfact
    witL541 (by decide) (fun r => (witF541.lookup r).getD []) witFz541
    (by intro r hr; simp only [witL541] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL541] at hr; fin_cases hr <;> simp only [witF541] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz541] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL547 : List ℕ := [29921, 4987, 43, 29, 11, 5, 3]
def witF547 : List (ℕ × List (ℕ × ℕ)) := [(29921, [(2, 1), (3, 1), (4987, 1)]), (4987, [(2, 2), (29, 1), (43, 1)]), (43, [(2, 2), (11, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz547 : List (ℕ × ℕ) := [(2, 1), (5, 1), (29921, 1)]
theorem cascade_excludes_547 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 547)
    (hfact : n.factorization 547 = 2) : False :=
  Cascade.cascade_sound (z := 547) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL547 (by decide) (fun r => (witF547.lookup r).getD []) witFz547
    (by intro r hr; simp only [witL547] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL547] at hr; fin_cases hr <;> simp only [witF547] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz547] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL557 : List ℕ := [73, 37, 19, 17, 5, 3]
def witF557 : List (ℕ × List (ℕ × ℕ)) := [(73, [(2, 1), (37, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz557 : List (ℕ × ℕ) := [(2, 1), (5, 3), (17, 1), (73, 1)]
theorem cascade_excludes_557 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 557)
    (hfact : n.factorization 557 = 2) : False :=
  Cascade.cascade_sound (z := 557) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL557 (by decide) (fun r => (witF557.lookup r).getD []) witFz557
    (by intro r hr; simp only [witL557] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL557] at hr; fin_cases hr <;> simp only [witF557] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz557] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL563 : List ℕ := [1093, 547, 137, 29, 23, 5, 3]
def witF563 : List (ℕ × List (ℕ × ℕ)) := [(1093, [(2, 1), (547, 1)]), (547, [(2, 2), (137, 1)]), (137, [(2, 1), (3, 1), (23, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (23, [(2, 3), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz563 : List (ℕ × ℕ) := [(2, 1), (5, 1), (29, 1), (1093, 1)]
theorem cascade_excludes_563 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 563)
    (hfact : n.factorization 563 = 2) : False :=
  Cascade.cascade_sound (z := 563) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL563 (by decide) (fun r => (witF563.lookup r).getD []) witFz563
    (by intro r hr; simp only [witL563] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL563] at hr; fin_cases hr <;> simp only [witF563] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz563] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL569 : List ℕ := [161881, 373, 31, 17, 11, 7, 3]
def witF569 : List (ℕ × List (ℕ × ℕ)) := [(161881, [(2, 1), (7, 1), (31, 1), (373, 1)]), (373, [(2, 1), (11, 1), (17, 1)]), (31, [(2, 5)]), (17, [(2, 1), (3, 2)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (3, [(2, 2)])]
def witFz569 : List (ℕ × ℕ) := [(2, 1), (161881, 1)]
theorem cascade_excludes_569 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 569)
    (hfact : n.factorization 569 = 2) : False :=
  Cascade.cascade_sound (z := 569) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL569 (by decide) (fun r => (witF569.lookup r).getD []) witFz569
    (by intro r hr; simp only [witL569] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL569] at hr; fin_cases hr <;> simp only [witF569] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz569] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL571 : List ℕ := [163021, 2203, 37, 29, 19, 5, 3]
def witF571 : List (ℕ × List (ℕ × ℕ)) := [(163021, [(2, 1), (37, 1), (2203, 1)]), (2203, [(2, 2), (19, 1), (29, 1)]), (37, [(2, 1), (19, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (19, [(2, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz571 : List (ℕ × ℕ) := [(2, 1), (163021, 1)]
theorem cascade_excludes_571 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 571)
    (hfact : n.factorization 571 = 2) : False :=
  Cascade.cascade_sound (z := 571) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL571 (by decide) (fun r => (witF571.lookup r).getD []) witFz571
    (by intro r hr; simp only [witL571] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL571] at hr; fin_cases hr <;> simp only [witF571] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz571] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL577 : List ℕ := [197, 13, 11, 7, 5, 3]
def witF577 : List (ℕ × List (ℕ × ℕ)) := [(197, [(2, 1), (3, 2), (11, 1)]), (13, [(2, 1), (7, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz577 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 2), (197, 1)]
theorem cascade_excludes_577 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 577)
    (hfact : n.factorization 577 = 2) : False :=
  Cascade.cascade_sound (z := 577) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL577 (by decide) (fun r => (witF577.lookup r).getD []) witFz577
    (by intro r hr; simp only [witL577] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL577] at hr; fin_cases hr <;> simp only [witF577] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz577] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL587 : List ℕ := [34457, 5743, 359, 5, 3]
def witF587 : List (ℕ × List (ℕ × ℕ)) := [(34457, [(2, 1), (3, 1), (5743, 1)]), (5743, [(2, 4), (359, 1)]), (359, [(2, 3), (3, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz587 : List (ℕ × ℕ) := [(2, 1), (5, 1), (34457, 1)]
theorem cascade_excludes_587 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 587)
    (hfact : n.factorization 587 = 2) : False :=
  Cascade.cascade_sound (z := 587) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL587 (by decide) (fun r => (witF587.lookup r).getD []) witFz587
    (by intro r hr; simp only [witL587] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL587] at hr; fin_cases hr <;> simp only [witF587] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz587] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL593 : List ℕ := [541, 271, 17, 13, 7, 5, 3]
def witF593 : List (ℕ × List (ℕ × ℕ)) := [(541, [(2, 1), (271, 1)]), (271, [(2, 4), (17, 1)]), (17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz593 : List (ℕ × ℕ) := [(2, 1), (5, 2), (13, 1), (541, 1)]
theorem cascade_excludes_593 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 593)
    (hfact : n.factorization 593 = 2) : False :=
  Cascade.cascade_sound (z := 593) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL593 (by decide) (fun r => (witF593.lookup r).getD []) witFz593
    (by intro r hr; simp only [witL593] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL593] at hr; fin_cases hr <;> simp only [witF593] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz593] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
