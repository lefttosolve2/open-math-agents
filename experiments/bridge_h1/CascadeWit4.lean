import CascadeSound

set_option maxRecDepth 100000
set_option maxHeartbeats 0


def witL599 : List ℕ := [173, 61, 31, 29, 17, 5, 3]
def witF599 : List (ℕ × List (ℕ × ℕ)) := [(173, [(2, 1), (3, 1), (29, 1)]), (61, [(2, 1), (31, 1)]), (31, [(2, 5)]), (29, [(2, 1), (3, 1), (5, 1)]), (17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz599 : List (ℕ × ℕ) := [(2, 1), (17, 1), (61, 1), (173, 1)]
theorem cascade_excludes_599 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 599)
    (hfact : n.factorization 599 = 2) : False :=
  Cascade.cascade_sound (z := 599) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL599 (by decide) (fun r => (witF599.lookup r).getD []) witFz599
    (by intro r hr; simp only [witL599] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL599] at hr; fin_cases hr <;> simp only [witF599] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz599] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL601 : List ℕ := [577, 313, 157, 79, 17, 5, 3]
def witF601 : List (ℕ × List (ℕ × ℕ)) := [(577, [(2, 1), (17, 2)]), (313, [(2, 1), (157, 1)]), (157, [(2, 1), (79, 1)]), (79, [(2, 4), (5, 1)]), (17, [(2, 1), (3, 2)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz601 : List (ℕ × ℕ) := [(2, 1), (313, 1), (577, 1)]
theorem cascade_excludes_601 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 601)
    (hfact : n.factorization 601 = 2) : False :=
  Cascade.cascade_sound (z := 601) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL601 (by decide) (fun r => (witF601.lookup r).getD []) witFz601
    (by intro r hr; simp only [witL601] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL601] at hr; fin_cases hr <;> simp only [witF601] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz601] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL607 : List ℕ := [7369, 67, 17, 11, 5, 3]
def witF607 : List (ℕ × List (ℕ × ℕ)) := [(7369, [(2, 1), (5, 1), (11, 1), (67, 1)]), (67, [(2, 2), (17, 1)]), (17, [(2, 1), (3, 2)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz607 : List (ℕ × ℕ) := [(2, 1), (5, 2), (7369, 1)]
theorem cascade_excludes_607 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 607)
    (hfact : n.factorization 607 = 2) : False :=
  Cascade.cascade_sound (z := 607) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL607 (by decide) (fun r => (witF607.lookup r).getD []) witFz607
    (by intro r hr; simp only [witL607] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL607] at hr; fin_cases hr <;> simp only [witF607] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz607] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL613 : List ℕ := [709, 71, 53, 5, 3]
def witF613 : List (ℕ × List (ℕ × ℕ)) := [(709, [(2, 1), (5, 1), (71, 1)]), (71, [(2, 3), (3, 2)]), (53, [(2, 1), (3, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz613 : List (ℕ × ℕ) := [(2, 1), (5, 1), (53, 1), (709, 1)]
theorem cascade_excludes_613 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 613)
    (hfact : n.factorization 613 = 2) : False :=
  Cascade.cascade_sound (z := 613) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL613 (by decide) (fun r => (witF613.lookup r).getD []) witFz613
    (by intro r hr; simp only [witL613] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL613] at hr; fin_cases hr <;> simp only [witF613] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz613] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL617 : List ℕ := [38069, 47, 5, 3]
def witF617 : List (ℕ × List (ℕ × ℕ)) := [(38069, [(2, 1), (3, 4), (5, 1), (47, 1)]), (47, [(2, 4), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz617 : List (ℕ × ℕ) := [(2, 1), (5, 1), (38069, 1)]
theorem cascade_excludes_617 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 617)
    (hfact : n.factorization 617 = 2) : False :=
  Cascade.cascade_sound (z := 617) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL617 (by decide) (fun r => (witF617.lookup r).getD []) witFz617
    (by intro r hr; simp only [witL617] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL617] at hr; fin_cases hr <;> simp only [witF617] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz617] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL619 : List ℕ := [14737, 7369, 67, 17, 13, 11, 7, 5, 3]
def witF619 : List (ℕ × List (ℕ × ℕ)) := [(14737, [(2, 1), (7369, 1)]), (7369, [(2, 1), (5, 1), (11, 1), (67, 1)]), (67, [(2, 2), (17, 1)]), (17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (11, [(2, 2), (3, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz619 : List (ℕ × ℕ) := [(2, 1), (13, 1), (14737, 1)]
theorem cascade_excludes_619 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 619)
    (hfact : n.factorization 619 = 2) : False :=
  Cascade.cascade_sound (z := 619) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL619 (by decide) (fun r => (witF619.lookup r).getD []) witFz619
    (by intro r hr; simp only [witL619] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL619] at hr; fin_cases hr <;> simp only [witF619] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz619] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL631 : List ℕ := [199081, 31, 19, 13, 7, 5, 3]
def witF631 : List (ℕ × List (ℕ × ℕ)) := [(199081, [(2, 1), (13, 2), (19, 1), (31, 1)]), (31, [(2, 5)]), (19, [(2, 2), (5, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz631 : List (ℕ × ℕ) := [(2, 1), (199081, 1)]
theorem cascade_excludes_631 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 631)
    (hfact : n.factorization 631 = 2) : False :=
  Cascade.cascade_sound (z := 631) (s := 13) (by norm_num) (by norm_num) hn honly hfact
    witL631 (by decide) (fun r => (witF631.lookup r).getD []) witFz631
    (by intro r hr; simp only [witL631] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL631] at hr; fin_cases hr <;> simp only [witF631] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz631] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL641 : List ℕ := [205441, 739, 139, 37, 19, 7, 5, 3]
def witF641 : List (ℕ × List (ℕ × ℕ)) := [(205441, [(2, 1), (139, 1), (739, 1)]), (739, [(2, 2), (5, 1), (37, 1)]), (139, [(2, 2), (5, 1), (7, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz641 : List (ℕ × ℕ) := [(2, 1), (205441, 1)]
theorem cascade_excludes_641 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 641)
    (hfact : n.factorization 641 = 2) : False :=
  Cascade.cascade_sound (z := 641) (s := 5) (by norm_num) (by norm_num) hn honly hfact
    witL641 (by decide) (fun r => (witF641.lookup r).getD []) witFz641
    (by intro r hr; simp only [witL641] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL641] at hr; fin_cases hr <;> simp only [witF641] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz641] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL643 : List ℕ := [8269, 827, 23, 5, 3]
def witF643 : List (ℕ × List (ℕ × ℕ)) := [(8269, [(2, 1), (5, 1), (827, 1)]), (827, [(2, 2), (3, 2), (23, 1)]), (23, [(2, 3), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz643 : List (ℕ × ℕ) := [(2, 1), (5, 2), (8269, 1)]
theorem cascade_excludes_643 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 643)
    (hfact : n.factorization 643 = 2) : False :=
  Cascade.cascade_sound (z := 643) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL643 (by decide) (fun r => (witF643.lookup r).getD []) witFz643
    (by intro r hr; simp only [witL643] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL643] at hr; fin_cases hr <;> simp only [witF643] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz643] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL647 : List ℕ := [1021, 73, 41, 37, 19, 7, 5, 3]
def witF647 : List (ℕ × List (ℕ × ℕ)) := [(1021, [(2, 1), (7, 1), (73, 1)]), (73, [(2, 1), (37, 1)]), (41, [(2, 1), (3, 1), (7, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz647 : List (ℕ × ℕ) := [(2, 1), (5, 1), (41, 1), (1021, 1)]
theorem cascade_excludes_647 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 647)
    (hfact : n.factorization 647 = 2) : False :=
  Cascade.cascade_sound (z := 647) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL647 (by decide) (fun r => (witF647.lookup r).getD []) witFz647
    (by intro r hr; simp only [witL647] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL647] at hr; fin_cases hr <;> simp only [witF647] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz647] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL653 : List ℕ := [42641, 103, 23, 13, 7, 5, 3]
def witF653 : List (ℕ × List (ℕ × ℕ)) := [(42641, [(2, 1), (3, 2), (23, 1), (103, 1)]), (103, [(2, 3), (13, 1)]), (23, [(2, 3), (3, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz653 : List (ℕ × ℕ) := [(2, 1), (5, 1), (42641, 1)]
theorem cascade_excludes_653 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 653)
    (hfact : n.factorization 653 = 2) : False :=
  Cascade.cascade_sound (z := 653) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL653 (by decide) (fun r => (witF653.lookup r).getD []) witFz653
    (by intro r hr; simp only [witL653] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL653] at hr; fin_cases hr <;> simp only [witF653] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz653] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL659 : List ℕ := [241, 53, 17, 11, 3]
def witF659 : List (ℕ × List (ℕ × ℕ)) := [(241, [(2, 1), (11, 2)]), (53, [(2, 1), (3, 3)]), (17, [(2, 1), (3, 2)]), (11, [(2, 2), (3, 1)]), (3, [(2, 2)])]
def witFz659 : List (ℕ × ℕ) := [(2, 1), (17, 1), (53, 1), (241, 1)]
theorem cascade_excludes_659 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 659)
    (hfact : n.factorization 659 = 2) : False :=
  Cascade.cascade_sound (z := 659) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL659 (by decide) (fun r => (witF659.lookup r).getD []) witFz659
    (by intro r hr; simp only [witL659] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL659] at hr; fin_cases hr <;> simp only [witF659] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz659] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL661 : List ℕ := [218461, 5749, 23, 19, 5, 3]
def witF661 : List (ℕ × List (ℕ × ℕ)) := [(218461, [(2, 1), (19, 1), (5749, 1)]), (5749, [(2, 1), (5, 3), (23, 1)]), (23, [(2, 3), (3, 1)]), (19, [(2, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz661 : List (ℕ × ℕ) := [(2, 1), (218461, 1)]
theorem cascade_excludes_661 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 661)
    (hfact : n.factorization 661 = 2) : False :=
  Cascade.cascade_sound (z := 661) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL661 (by decide) (fun r => (witF661.lookup r).getD []) witFz661
    (by intro r hr; simp only [witL661] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL661] at hr; fin_cases hr <;> simp only [witF661] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz661] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL673 : List ℕ := [45293, 7549, 151, 19, 5, 3]
def witF673 : List (ℕ × List (ℕ × ℕ)) := [(45293, [(2, 1), (3, 1), (7549, 1)]), (7549, [(2, 1), (5, 2), (151, 1)]), (151, [(2, 3), (19, 1)]), (19, [(2, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz673 : List (ℕ × ℕ) := [(2, 1), (5, 1), (45293, 1)]
theorem cascade_excludes_673 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 673)
    (hfact : n.factorization 673 = 2) : False :=
  Cascade.cascade_sound (z := 673) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL673 (by decide) (fun r => (witF673.lookup r).getD []) witFz673
    (by intro r hr; simp only [witL673] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL673] at hr; fin_cases hr <;> simp only [witF673] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz673] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL677 : List ℕ := [45833, 7639, 191, 5, 3]
def witF677 : List (ℕ × List (ℕ × ℕ)) := [(45833, [(2, 1), (3, 1), (7639, 1)]), (7639, [(2, 3), (5, 1), (191, 1)]), (191, [(2, 6), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz677 : List (ℕ × ℕ) := [(2, 1), (5, 1), (45833, 1)]
theorem cascade_excludes_677 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 677)
    (hfact : n.factorization 677 = 2) : False :=
  Cascade.cascade_sound (z := 677) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL677 (by decide) (fun r => (witF677.lookup r).getD []) witFz677
    (by intro r hr; simp only [witL677] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL677] at hr; fin_cases hr <;> simp only [witF677] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz677] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL683 : List ℕ := [46649, 311, 13, 7, 5, 3]
def witF683 : List (ℕ × List (ℕ × ℕ)) := [(46649, [(2, 1), (3, 1), (5, 2), (311, 1)]), (311, [(2, 3), (3, 1), (13, 1)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz683 : List (ℕ × ℕ) := [(2, 1), (5, 1), (46649, 1)]
theorem cascade_excludes_683 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 683)
    (hfact : n.factorization 683 = 2) : False :=
  Cascade.cascade_sound (z := 683) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL683 (by decide) (fun r => (witF683.lookup r).getD []) witFz683
    (by intro r hr; simp only [witL683] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL683] at hr; fin_cases hr <;> simp only [witF683] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz683] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL691 : List ℕ := [1237, 619, 193, 97, 31, 7, 5, 3]
def witF691 : List (ℕ × List (ℕ × ℕ)) := [(1237, [(2, 1), (619, 1)]), (619, [(2, 2), (5, 1), (31, 1)]), (193, [(2, 1), (97, 1)]), (97, [(2, 1), (7, 2)]), (31, [(2, 5)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz691 : List (ℕ × ℕ) := [(2, 1), (193, 1), (1237, 1)]
theorem cascade_excludes_691 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 691)
    (hfact : n.factorization 691 = 2) : False :=
  Cascade.cascade_sound (z := 691) (s := 7) (by norm_num) (by norm_num) hn honly hfact
    witL691 (by decide) (fun r => (witF691.lookup r).getD []) witFz691
    (by intro r hr; simp only [witL691] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL691] at hr; fin_cases hr <;> simp only [witF691] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz691] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL701 : List ℕ := [149, 97, 17, 7, 5, 3]
def witF701 : List (ℕ × List (ℕ × ℕ)) := [(149, [(2, 1), (3, 1), (5, 2)]), (97, [(2, 1), (7, 2)]), (17, [(2, 1), (3, 2)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz701 : List (ℕ × ℕ) := [(2, 1), (17, 1), (97, 1), (149, 1)]
theorem cascade_excludes_701 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 701)
    (hfact : n.factorization 701 = 2) : False :=
  Cascade.cascade_sound (z := 701) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL701 (by decide) (fun r => (witF701.lookup r).getD []) witFz701
    (by intro r hr; simp only [witL701] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL701] at hr; fin_cases hr <;> simp only [witF701] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz701] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL709 : List ℕ := [6793, 79, 43, 37, 19, 11, 5, 3]
def witF709 : List (ℕ × List (ℕ × ℕ)) := [(6793, [(2, 1), (43, 1), (79, 1)]), (79, [(2, 4), (5, 1)]), (43, [(2, 2), (11, 1)]), (37, [(2, 1), (19, 1)]), (19, [(2, 2), (5, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz709 : List (ℕ × ℕ) := [(2, 1), (37, 1), (6793, 1)]
theorem cascade_excludes_709 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 709)
    (hfact : n.factorization 709 = 2) : False :=
  Cascade.cascade_sound (z := 709) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL709 (by decide) (fun r => (witF709.lookup r).getD []) witFz709
    (by intro r hr; simp only [witL709] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL709] at hr; fin_cases hr <;> simp only [witF709] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz709] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL719 : List ℕ := [4877, 271, 53, 17, 3]
def witF719 : List (ℕ × List (ℕ × ℕ)) := [(4877, [(2, 1), (3, 2), (271, 1)]), (271, [(2, 4), (17, 1)]), (53, [(2, 1), (3, 3)]), (17, [(2, 1), (3, 2)]), (3, [(2, 2)])]
def witFz719 : List (ℕ × ℕ) := [(2, 1), (53, 1), (4877, 1)]
theorem cascade_excludes_719 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 719)
    (hfact : n.factorization 719 = 2) : False :=
  Cascade.cascade_sound (z := 719) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL719 (by decide) (fun r => (witF719.lookup r).getD []) witFz719
    (by intro r hr; simp only [witL719] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL719] at hr; fin_cases hr <;> simp only [witF719] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz719] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL727 : List ℕ := [3109, 311, 17, 13, 7, 5, 3]
def witF727 : List (ℕ × List (ℕ × ℕ)) := [(3109, [(2, 1), (5, 1), (311, 1)]), (311, [(2, 3), (3, 1), (13, 1)]), (17, [(2, 1), (3, 2)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz727 : List (ℕ × ℕ) := [(2, 1), (5, 1), (17, 1), (3109, 1)]
theorem cascade_excludes_727 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 727)
    (hfact : n.factorization 727 = 2) : False :=
  Cascade.cascade_sound (z := 727) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL727 (by decide) (fun r => (witF727.lookup r).getD []) witFz727
    (by intro r hr; simp only [witL727] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL727] at hr; fin_cases hr <;> simp only [witF727] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz727] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL733 : List ℕ := [4133, 53, 13, 7, 5, 3]
def witF733 : List (ℕ × List (ℕ × ℕ)) := [(4133, [(2, 1), (3, 1), (13, 1), (53, 1)]), (53, [(2, 1), (3, 3)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz733 : List (ℕ × ℕ) := [(2, 1), (5, 1), (13, 1), (4133, 1)]
theorem cascade_excludes_733 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 733)
    (hfact : n.factorization 733 = 2) : False :=
  Cascade.cascade_sound (z := 733) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL733 (by decide) (fun r => (witF733.lookup r).getD []) witFz733
    (by intro r hr; simp only [witL733] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL733] at hr; fin_cases hr <;> simp only [witF733] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz733] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL739 : List ℕ := [273061, 136531, 107, 29, 11, 5, 3]
def witF739 : List (ℕ × List (ℕ × ℕ)) := [(273061, [(2, 1), (136531, 1)]), (136531, [(2, 2), (11, 1), (29, 1), (107, 1)]), (107, [(2, 2), (3, 3)]), (29, [(2, 1), (3, 1), (5, 1)]), (11, [(2, 2), (3, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz739 : List (ℕ × ℕ) := [(2, 1), (273061, 1)]
theorem cascade_excludes_739 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 739)
    (hfact : n.factorization 739 = 2) : False :=
  Cascade.cascade_sound (z := 739) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL739 (by decide) (fun r => (witF739.lookup r).getD []) witFz739
    (by intro r hr; simp only [witL739] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL739] at hr; fin_cases hr <;> simp only [witF739] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz739] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

def witL743 : List ℕ := [181, 61, 31, 13, 7, 5, 3]
def witF743 : List (ℕ × List (ℕ × ℕ)) := [(181, [(2, 1), (7, 1), (13, 1)]), (61, [(2, 1), (31, 1)]), (31, [(2, 5)]), (13, [(2, 1), (7, 1)]), (7, [(2, 3)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz743 : List (ℕ × ℕ) := [(2, 1), (5, 2), (61, 1), (181, 1)]
theorem cascade_excludes_743 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 743)
    (hfact : n.factorization 743 = 2) : False :=
  Cascade.cascade_sound (z := 743) (s := 5) (by norm_num) (by norm_num) hn honly hfact
    witL743 (by decide) (fun r => (witF743.lookup r).getD []) witFz743
    (by intro r hr; simp only [witL743] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL743] at hr; fin_cases hr <;> simp only [witF743] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz743] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
