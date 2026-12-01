import OMAStatements.S_mo_366114

open OMA.S_mo_366114
open Polynomial

private theorem coord {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n+1)) (ZMod 2) K) (x : ℕ) (i : Fin (n+1)) :
    b.repr (encode b x) i = (if x.testBit i.val then 1 else 0) := by
  classical
  simp only [encode, map_sum, map_smul, b.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem evenStep {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n+1)) (ZMod 2) K) (t : ℕ) :
    encode b (2*t+1) = encode b (2*t) + b 0 := by
  classical
  apply b.repr.injective
  ext i
  rw [map_add, Finsupp.add_apply, coord, coord, b.repr_self, Finsupp.single_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Nat.testBit_zero]
  · simp [Nat.testBit_succ, Nat.mul_add_div, (Fin.succ_ne_zero j).symm]

theorem OMA.solution : type_of% @OMA.S_mo_366114.main := by
  classical
  intro n K _ _ b P hP
  cases n with
  | zero => simp
  | succ m =>
    let q := P.map (evalRingHom (encode b 1)) - X - C (b 0)
    have ht : 1 < 2^(m+1+1) := by simp
    have hn : q ≠ 0 := by
      intro hz
      have hh := congrArg (fun p : Polynomial K => p.eval (encode b 1)) hz
      change q.eval (encode b 1) = (0 : Polynomial K).eval (encode b 1) at hh
      simp only [q, eval_sub, eval_X, eval_C, eval_zero, hP 1 1 ht ht] at hh
      have he : encode b (1+1) = encode b 1 + b 0 := by linear_combination hh
      let j : Fin (m+1+1) := ⟨1, by omega⟩
      have hc := congrArg (fun a => b.repr a j) he
      have hj : (0 : Fin (m+1+1)) ≠ j := by intro h; have := congrArg Fin.val h; simp [j] at this
      norm_num [coord, j, b.repr_self, Finsupp.single_apply, hj, Finsupp.add_apply, show Nat.testBit 2 1 = true by decide, show Nat.testBit 1 1 = false by decide] at hc
    have hc : (Finset.range (2^(m+1))).card ≤ q.roots.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun t => encode b (2*t))
      · intro t ht'
        have hlt := Finset.mem_range.mp ht'
        have hx : 2*t < 2^(m+1+1) := by rw [pow_succ]; omega
        apply Multiset.mem_toFinset.mpr
        apply (mem_roots hn).mpr
        change q.eval _ = 0
        simp [q, hP (2*t) 1 hx ht, evenStep]
      · intro t ht' u hu' he
        have hlt := Finset.mem_range.mp ht'
        have hul := Finset.mem_range.mp hu'
        have hbit := Nat.eq_of_testBit_eq (x := 2*t) (y := 2*u) (by
          intro i
          by_cases hi : i < m+1+1
          · have hc := congrArg (fun a => b.repr a ⟨i,hi⟩) he
            change b.repr (encode b (2*t)) ⟨i,hi⟩ = b.repr (encode b (2*u)) ⟨i,hi⟩ at hc
            simp only [coord] at hc
            cases h1 : (2*t).testBit i <;> cases h2 : (2*u).testBit i <;> simp_all
          · have hp : 2^(m+1+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
            rw [pow_succ] at hp
            rw [Nat.testBit_eq_false_of_lt (by omega : 2*t < 2^i), Nat.testBit_eq_false_of_lt (by omega : 2*u < 2^i)])
        omega
    rw [Finset.card_range] at hc
    have hd := hc.trans ((Multiset.toFinset_card_le _).trans (card_roots' q))
    have hdeg : q.natDegree ≤ max P.natDegree 1 := by
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · apply (natDegree_sub_le _ _).trans
        exact max_le_max natDegree_map_le (by simp)
      · simp
    have hpow : 1 < 2^(m+1) := by simp
    have := hd.trans hdeg
    omega
