import CascadeSound

set_option maxRecDepth 100000
set_option maxHeartbeats 0


def witL1259 : List ℕ := [27329, 911, 29, 19, 5, 3]
def witF1259 : List (ℕ × List (ℕ × ℕ)) := [(27329, [(2, 1), (3, 1), (5, 1), (911, 1)]), (911, [(2, 4), (3, 1), (19, 1)]), (29, [(2, 1), (3, 1), (5, 1)]), (19, [(2, 2), (5, 1)]), (5, [(2, 1), (3, 1)]), (3, [(2, 2)])]
def witFz1259 : List (ℕ × ℕ) := [(2, 1), (29, 1), (27329, 1)]
theorem cascade_excludes_1259 {n : ℕ} (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 1259)
    (hfact : n.factorization 1259 = 2) : False :=
  Cascade.cascade_sound (z := 1259) (s := 3) (by norm_num) (by norm_num) hn honly hfact
    witL1259 (by decide) (fun r => (witF1259.lookup r).getD []) witFz1259
    (by intro r hr; simp only [witL1259] at hr; fin_cases hr <;> exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by intro r hr; simp only [witL1259] at hr; fin_cases hr <;> simp only [witF1259] <;> refine ⟨by decide, ?_⟩ <;> intro pe hpe <;> fin_cases hpe <;> norm_num)
    (by refine ⟨by decide, ?_⟩; intro pe hpe; simp only [witFz1259] at hpe; fin_cases hpe <;> norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
