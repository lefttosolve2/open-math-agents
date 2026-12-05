import OMAStatements.S_mo_149734

-- Problem: A question on Castelnuovo-Mumford regularity
-- Upstream: formal-conjectures statements/mo-149734.lean:0 (declaration OMA.S_mo_149734.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Refute EXACTLY this target via the Euler sequence O(-1) -> O(0)^2 -> O(1) at m = 0.

namespace MO149734Disproof

open OMA.S_mo_149734 LaurentPolynomial

private def dVec : Fin 1 → ℤ := fun _ => -1
private def eVec : Fin 2 → ℤ := fun _ => 0
private def fVec : Fin 1 → ℤ := fun _ => 1

private noncomputable def iMap : Sec 1 →ₗ[L] Sec 2 where
  toFun a := ![T 1 * a 0, -(a 0)]
  map_add' a b := by
    funext j
    fin_cases j
    · simp [mul_add]
    · change -(a 0 + b 0) = -(a 0) + -(b 0); ring
  map_smul' c a := by
    funext j
    fin_cases j
    · simp [mul_left_comm]
    · simp

private noncomputable def pMap : Sec 2 →ₗ[L] Sec 1 where
  toFun b _ := b 0 + T 1 * b 1
  map_add' a b := by
    funext j
    simp [mul_add]
    ring
  map_smul' c a := by
    funext j
    simp [mul_add, mul_left_comm]

private lemma coeff_add_eq (x y : L) (k : ℤ) : (x + y).coeff k = x.coeff k + y.coeff k := by
  simp [AddMonoidAlgebra.coeff_add]

private lemma coeff_zero_eq (k : ℤ) : (0 : L).coeff k = 0 := by
  simp

private lemma coeff_neg_eq (x : L) (k : ℤ) : (-x).coeff k = -(x.coeff k) := by
  have h : (-x + x).coeff k = (0 : L).coeff k := by rw [neg_add_cancel]
  rw [coeff_add_eq, coeff_zero_eq] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma coeff_sub_eq (x y : L) (k : ℤ) : (x - y).coeff k = x.coeff k - y.coeff k := by
  rw [sub_eq_add_neg, coeff_add_eq, coeff_neg_eq, ← sub_eq_add_neg]

private lemma coeff_sum_eq {ι : Type*} (s : Finset ι) (g : ι → L) (k : ℤ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add_eq, ih]

private lemma coeff_C_mul_T_eq (q : ℚ) (n k : ℤ) :
    (C q * T n).coeff k = if n = k then q else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_apply]

private lemma eq_sum_C_mul_T (x : L) :
    x = ∑ m ∈ x.coeff.support, C (x.coeff m) * T m := by
  apply LaurentPolynomial.ext
  intro k
  rw [coeff_sum_eq]
  have hrew : ∀ m ∈ x.coeff.support, (C (x.coeff m) * T m).coeff k = if m = k then x.coeff m else 0 := by
    intro m _; exact coeff_C_mul_T_eq (x.coeff m) m k
  rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq']
  by_cases hmem : k ∈ x.coeff.support
  · rw [if_pos hmem]
  · rw [if_neg hmem]
    exact Finsupp.notMem_support_iff.mp hmem

private lemma coeff_T_one_mul (x : L) (k : ℤ) : (T 1 * x).coeff k = x.coeff (k - 1) := by
  conv_lhs => rw [eq_sum_C_mul_T x]
  rw [Finset.mul_sum, coeff_sum_eq]
  have hrew : ∀ m ∈ x.coeff.support,
      (T 1 * (C (x.coeff m) * T m)).coeff k = if m = k - 1 then x.coeff m else 0 := by
    intro m _
    have hmul : T 1 * (C (x.coeff m) * T m) = C (x.coeff m) * T (1 + m) := by
      rw [mul_left_comm, ← LaurentPolynomial.T_add]
    rw [hmul, coeff_C_mul_T_eq]
    by_cases h : m = k - 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq']
  by_cases hmem : k - 1 ∈ x.coeff.support
  · rw [if_pos hmem]
  · rw [if_neg hmem]
    exact (Finsupp.notMem_support_iff.mp hmem).symm

private lemma split_laurent (x : L) :
    ∃ b c : L, (∀ k : ℤ, k < 0 → b.coeff k = 0) ∧ (∀ k : ℤ, -1 < k → c.coeff k = 0) ∧ x = b + c := by
  let b : L := ∑ m ∈ x.coeff.support.filter (0 ≤ ·), C (x.coeff m) * T m
  let c : L := ∑ m ∈ x.coeff.support.filter (· < 0), C (x.coeff m) * T m
  refine ⟨b, c, ?_, ?_, ?_⟩
  · intro k hk
    dsimp only [b]
    rw [coeff_sum_eq]
    apply Finset.sum_eq_zero
    intro m hm
    have hm0 : 0 ≤ m := (Finset.mem_filter.mp hm).2
    rw [coeff_C_mul_T_eq, if_neg (by omega)]
  · intro k hk
    dsimp only [c]
    rw [coeff_sum_eq]
    apply Finset.sum_eq_zero
    intro m hm
    have hm0 : m < 0 := (Finset.mem_filter.mp hm).2
    rw [coeff_C_mul_T_eq, if_neg (by omega)]
  · apply LaurentPolynomial.ext
    intro k
    rw [coeff_add_eq]
    dsimp only [b, c]
    rw [coeff_sum_eq, coeff_sum_eq]
    have hsum : ∀ (p : ℤ → Prop) [DecidablePred p],
        (∑ m ∈ x.coeff.support.filter p, (C (x.coeff m) * T m).coeff k) =
        if p k then x.coeff k else 0 := by
      intro p _
      have hrew : ∀ m ∈ x.coeff.support.filter p,
          (C (x.coeff m) * T m).coeff k = if m = k then x.coeff m else 0 := by
        intro m _; exact coeff_C_mul_T_eq (x.coeff m) m k
      rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq']
      by_cases hpk : p k
      · rw [if_pos hpk]
        by_cases hmem : k ∈ x.coeff.support
        · rw [if_pos (Finset.mem_filter.mpr ⟨hmem, hpk⟩)]
        · rw [if_neg (fun h => hmem (Finset.mem_filter.mp h).1)]
          exact (Finsupp.notMem_support_iff.mp hmem).symm
      · rw [if_neg hpk, if_neg (fun h => hpk (Finset.mem_filter.mp h).2)]
    rw [hsum (0 ≤ ·), hsum (· < 0)]
    by_cases hk : 0 ≤ k
    · rw [if_pos hk, if_neg (by omega), add_zero]
    · rw [if_neg hk, if_pos (by omega), zero_add]

private lemma reg_f_neg1 : reg fVec (0 - 1) := by
  intro a
  rcases split_laurent (a 0) with ⟨b0, c0, hb0, hc0, hsum⟩
  refine ⟨fun _ => b0, fun _ => c0, ?_, ?_, ?_⟩
  · intro j k hk
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    exact hb0 k hk
  · intro j k hk
    simp only [↓reduceIte, fVec] at hk
    exact hc0 k (by omega)
  · funext j
    fin_cases j
    exact hsum

private lemma reg_e_zero : reg eVec 0 := by
  intro a
  rcases split_laurent (a 0) with ⟨b0, c0, hb0, hc0, hsum0⟩
  rcases split_laurent (a 1) with ⟨b1, c1, hb1, hc1, hsum1⟩
  refine ⟨![b0, b1], ![c0, c1], ?_, ?_, ?_⟩
  · intro j k hk
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    fin_cases j
    · exact hb0 k hk
    · exact hb1 k hk
  · intro j k hk
    simp only [↓reduceIte, eVec] at hk
    fin_cases j
    · exact hc0 k (by omega)
    · exact hc1 k (by omega)
  · funext j
    fin_cases j
    · exact hsum0
    · exact hsum1

private lemma not_reg_d_zero : ¬ reg dVec 0 := by
  intro hreg
  rcases hreg (fun _ => T (-1)) with ⟨b, c, hb, hc, hsum⟩
  have h1 : (T (-1) : L).coeff (-1) = (b 0).coeff (-1) + (c 0).coeff (-1) := by
    have h0 := congrFun hsum 0
    have := congrArg (fun x : L => x.coeff (-1)) h0
    simpa [coeff_add_eq] using this
  have hb0 : (b 0).coeff (-1) = 0 := hb 0 (-1) (by simp)
  have hc0 : (c 0).coeff (-1) = 0 := hc 0 (-1) (by simp [dVec])
  have hT : (T (-1) : L).coeff (-1) = 1 := by
    have : (T (-1) : L) = C 1 * T (-1) := by simp
    rw [this, coeff_C_mul_T_eq]
    simp
  rw [hT, hb0, hc0, add_zero] at h1
  norm_num at h1

private lemma ses_euler : SES dVec eVec fVec iMap pMap := by
  intro t v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- i preserves localSec
    intro a ha j k hk
    cases v
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk
      fin_cases j
      · change (T 1 * a 0).coeff k = 0
        rw [coeff_T_one_mul]
        exact ha 0 (k - 1) (by simp; omega)
      · change (-(a 0)).coeff k = 0
        rw [coeff_neg_eq, neg_eq_zero]
        exact ha 0 k (by simp; omega)
    · simp only [↓reduceIte, eVec] at hk
      fin_cases j
      · change (T 1 * a 0).coeff k = 0
        rw [coeff_T_one_mul]
        exact ha 0 (k - 1) (by simp [dVec]; omega)
      · change (-(a 0)).coeff k = 0
        rw [coeff_neg_eq, neg_eq_zero]
        exact ha 0 k (by simp [dVec]; omega)
  · -- p preserves localSec
    intro b hb j k hk
    cases v
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk
      change (b 0 + T 1 * b 1).coeff k = 0
      rw [coeff_add_eq, coeff_T_one_mul, hb 0 k (by simp; omega),
        hb 1 (k - 1) (by simp; omega), add_zero]
    · simp only [↓reduceIte, fVec] at hk
      change (b 0 + T 1 * b 1).coeff k = 0
      rw [coeff_add_eq, coeff_T_one_mul, hb 0 k (by simp [eVec]; omega),
        hb 1 (k - 1) (by simp [eVec]; omega), add_zero]
  · -- i is injective
    intro a1 a2 h
    have h1 : -(a1 0) = -(a2 0) := congrFun h 1
    have h0 : a1 0 = a2 0 := neg_inj.mp h1
    funext j
    fin_cases j
    exact h0
  · -- exactness at Sec 2
    intro b hb
    constructor
    · intro hp0
      have hb0 : b 0 + T 1 * b 1 = 0 := congrFun hp0 0
      refine ⟨fun _ => -(b 1), ?_, ?_⟩
      · intro j k hk
        cases v
        · simp only [Bool.false_eq_true, ↓reduceIte] at hk
          rw [coeff_neg_eq, neg_eq_zero]
          exact hb 1 k (by simp; omega)
        · simp only [↓reduceIte, dVec] at hk
          rw [coeff_neg_eq, neg_eq_zero]
          have hc := congrArg (fun x : L => x.coeff (k + 1)) hb0
          rw [coeff_add_eq, coeff_T_one_mul, coeff_zero_eq] at hc
          have hk1 : k + 1 - 1 = k := by omega
          rw [hk1, hb 0 (k + 1) (by simp [eVec]; omega), zero_add] at hc
          exact hc
      · funext j
        fin_cases j
        · change T 1 * -(b 1) = b 0
          have hbe : b 0 = -(T 1 * b 1) := eq_neg_of_add_eq_zero_left hb0
          rw [hbe, mul_neg]
        · change -(-(b 1)) = b 1
          exact neg_neg (b 1)
    · rintro ⟨a, -, rfl⟩
      funext j
      change T 1 * a 0 + T 1 * -(a 0) = 0
      rw [mul_neg, add_neg_cancel]
  · -- p is surjective on localSec
    intro c hc
    cases v
    · refine ⟨![c 0, 0], ?_, ?_⟩
      · intro j k hk
        simp only [Bool.false_eq_true, ↓reduceIte] at hk
        fin_cases j
        · exact hc 0 k (by simp; omega)
        · simp
      · funext j
        fin_cases j
        change c 0 + T 1 * 0 = c 0
        simp
    · set q : ℚ := (c 0).coeff (1 + t)
      refine ⟨![c 0 - C q * T (1 + t), C q * T t], ?_, ?_⟩
      · intro j k hk
        simp only [↓reduceIte, eVec] at hk
        fin_cases j
        · change (c 0 - C q * T (1 + t)).coeff k = 0
          rw [coeff_sub_eq, coeff_C_mul_T_eq]
          by_cases hkt : 1 + t = k
          · subst hkt
            simp [q]
          · rw [if_neg hkt, hc 0 k (by simp [fVec]; omega), sub_zero]
        · change (C q * T t).coeff k = 0
          rw [coeff_C_mul_T_eq, if_neg (by omega)]
      · funext j
        fin_cases j
        change (c 0 - C q * T (1 + t)) + T 1 * (C q * T t) = c 0
        have hT : T 1 * (C q * T t) = C q * T (1 + t) := by
          rw [mul_left_comm, ← LaurentPolynomial.T_add]
        rw [hT, sub_add_cancel]

end MO149734Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149734.main) := by
  intro hmain
  exact MO149734Disproof.not_reg_d_zero
    (hmain MO149734Disproof.dVec MO149734Disproof.eVec MO149734Disproof.fVec
      MO149734Disproof.iMap MO149734Disproof.pMap 0
      MO149734Disproof.ses_euler MO149734Disproof.reg_f_neg1 MO149734Disproof.reg_e_zero)
