import OMAStatements.S_arxiv_2507_15096

open Polynomial

namespace Proof_arxiv_2507_15096

lemma eval_poly_at_nat {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] (a : ℕ) :
    let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
    (∑ i ∈ Finset.range p, ∏ j ∈ Finset.range (p - 1),
      ((a : K) + (i : K) + (j : K))) = -1 := by
  classical
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hZMod : (∑ i ∈ Finset.range p, ∏ j ∈ Finset.range (p - 1),
      ((a : ZMod p) + (i : ZMod p) + (j : ZMod p))) = -1 := by
    have hbij : Finset.sum (Finset.range p) (fun i => ∏ j ∈ Finset.range (p - 1),
        ((a : ZMod p) + (i : ZMod p) + (j : ZMod p))) =
        Finset.sum Finset.univ (fun i : ZMod p => ∏ j ∈ Finset.range (p - 1),
          ((a : ZMod p) + i + (j : ZMod p))) := by
      refine Finset.sum_nbij' (fun i => (i : ZMod p)) (fun z => z.val) ?_ ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro z _; exact Finset.mem_range.mpr (ZMod.val_lt z)
      · intro i hi; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
      · intro z _; simp
      · intro i _; rfl
    rw [hbij]
    have hshift : Finset.sum Finset.univ (fun i : ZMod p => ∏ j ∈ Finset.range (p - 1),
        ((a : ZMod p) + i + (j : ZMod p))) =
        Finset.sum Finset.univ (fun c : ZMod p => ∏ j ∈ Finset.range (p - 1),
          (c + (j : ZMod p))) := by
      exact Fintype.sum_equiv (Equiv.addLeft (a : ZMod p)) _ _ (fun _ => rfl)
    rw [hshift, Finset.sum_eq_single (1 : ZMod p)]
    · have hprod_fac : ∏ j ∈ Finset.range (p - 1), (j + 1) = Nat.factorial (p - 1) := by
        clear hbij hshift
        induction (p - 1) with
        | zero => simp
        | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; ring
      have heq : (∏ j ∈ Finset.range (p - 1), ((1 : ZMod p) + (j : ZMod p))) =
          ((Nat.factorial (p - 1) : ℕ) : ZMod p) := by
        rw [← hprod_fac, Nat.cast_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        push_cast; ring
      rw [heq, ZMod.wilsons_lemma]
    · intro c _ hc1
      have hneg_lt : (-c).val < p - 1 := by
        have hlt := ZMod.val_lt (-c)
        have hne : (-c).val ≠ p - 1 := by
          intro heq
          apply hc1
          have h1 : (-c : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
            rw [← heq, ZMod.natCast_zmod_val]
          have h2 : ((p - 1 : ℕ) : ZMod p) = -1 := by
            have hp : 1 ≤ p := Nat.Prime.one_le Fact.out
            rw [Nat.cast_sub hp, Nat.cast_one, ZMod.natCast_self, zero_sub]
          rw [h2] at h1
          exact neg_inj.mp h1
        omega
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hneg_lt) ?_
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have := congrArg φ hZMod
  simpa only [map_sum, map_prod, map_add, map_natCast, map_neg, map_one] using this

end Proof_arxiv_2507_15096

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15096.main := by
  classical
  intro p _ K _ _ x y
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero, add_zero, Finset.prod_const, Finset.card_range,
      Finset.sum_const, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, zero_pow (by omega : p - 1 ≠ 0),
      neg_zero]
  · let u := x / y
    have hx : x = y * u := (mul_div_cancel₀ x hy).symm
    have hfactor : (∑ i ∈ Finset.range p, ∏ j ∈ Finset.range (p - 1),
        (x + (i : K) * y + (j : K) * y)) =
        y ^ (p - 1) * ∑ i ∈ Finset.range p, ∏ j ∈ Finset.range (p - 1),
          (u + (i : K) + (j : K)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hy_prod : y ^ (p - 1) = ∏ _j ∈ Finset.range (p - 1), y := by simp
      rw [hy_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hx]; ring
    rw [hfactor]
    suffices hsum : (∑ i ∈ Finset.range p, ∏ j ∈ Finset.range (p - 1),
        (u + (i : K) + (j : K))) = -1 by
      rw [hsum]; ring
    let Q : K[X] := ∑ i ∈ Finset.range p, ∏ j ∈ Finset.range (p - 1),
      (X + C ((i : K) + (j : K)))
    have hdegQ : Q.natDegree ≤ p - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have h1 : ∀ j ∈ Finset.range (p - 1),
          (X + C ((i : K) + (j : K)) : K[X]).natDegree ≤ 1 :=
        fun j _ => (Polynomial.natDegree_X_add_C ((i : K) + (j : K))).le
      calc (∑ j ∈ Finset.range (p - 1), (X + C ((i : K) + (j : K)) : K[X]).natDegree)
          ≤ ∑ _j ∈ Finset.range (p - 1), 1 := Finset.sum_le_sum h1
        _ = p - 1 := by simp
    have hdeg : (Q + 1).natDegree < p := by
      have h1 : ((1 : K[X])).natDegree ≤ p - 1 := by simp
      have hle : (Q + 1).natDegree ≤ p - 1 := (Polynomial.natDegree_add_le Q 1).trans (max_le hdegQ h1)
      omega
    let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
    have hzero : Q + 1 = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (Q + 1)
        (f := φ) (RingHom.injective φ) (fun z => ?_) ?_
      · obtain ⟨a, _, rfl⟩ : ∃ a ∈ Finset.range p, (a : ZMod p) = z :=
          ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
        have hφa : φ (a : ZMod p) = (a : K) := by simp [φ]
        rw [hφa]
        simp only [Q, eval_add, eval_one, eval_finsetSum, eval_prod, eval_X, eval_C]
        have hev := Proof_arxiv_2507_15096.eval_poly_at_nat (p := p) (K := K) a
        have heq : (∑ i ∈ Finset.range p, ∏ j ∈ Finset.range (p - 1), ((a : K) + ((i : K) + (j : K)))) =
            -1 := by
          simpa only [add_assoc] using hev
        rw [heq]; ring
      · rw [ZMod.card]; exact hdeg
    have heval := congrArg (eval u) hzero
    simp only [Q, eval_add, eval_one, eval_finsetSum, eval_prod, eval_X, eval_C, eval_zero] at heval
    have heval' : (∑ i ∈ Finset.range p, ∏ j ∈ Finset.range (p - 1), (u + (i : K) + (j : K))) + 1 = 0 := by
      simpa only [add_assoc] using heval
    exact eq_neg_of_add_eq_zero_left heval'
