import OMAStatements.S_mo_416732

-- Problem: Perturbation of Neumann Laplacian
-- Upstream: formal-conjectures statements/mo-416732.lean:0 (declaration OMA.S_mo_416732.main)
-- Credit: @MattPrig (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped BigOperators
open OMA.S_mo_416732

namespace OMA_Proof_mo_416732

/-! ### Step 1: Real edge weights and Laplacian row identity -/

private def ewR {m : ℕ} (a : ℝ) (i j : Fin m) : ℝ :=
  if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
  else if i.val + 2 = j.val ∨ j.val + 2 = i.val then a
  else 0

private lemma edgeWeight_eq_ofReal {m : ℕ} (a : ℝ) (i j : Fin m) :
    edgeWeight a i j = ((ewR a i j : ℝ) : ℂ) := by
  unfold edgeWeight ewR
  split_ifs <;> simp

private lemma ewR_symm {m : ℕ} (a : ℝ) (i j : Fin m) : ewR a i j = ewR a j i := by
  unfold ewR
  by_cases h1 : i.val + 1 = j.val ∨ j.val + 1 = i.val
  · have h1' : j.val + 1 = i.val ∨ i.val + 1 = j.val := h1.symm
    simp [h1, h1']
  · have h1' : ¬ (j.val + 1 = i.val ∨ i.val + 1 = j.val) := fun h => h1 h.symm
    by_cases h2 : i.val + 2 = j.val ∨ j.val + 2 = i.val
    · have h2' : j.val + 2 = i.val ∨ i.val + 2 = j.val := h2.symm
      simp [h1, h1', h2, h2']
    · have h2' : ¬ (j.val + 2 = i.val ∨ i.val + 2 = j.val) := fun h => h2 h.symm
      simp [h1, h1', h2, h2']

private lemma ewR_self {m : ℕ} (a : ℝ) (i : Fin m) : ewR a i i = 0 := by
  unfold ewR; simp

private lemma ewR_nonneg {m : ℕ} {a : ℝ} (ha : 0 ≤ a) (i j : Fin m) : 0 ≤ ewR a i j := by
  unfold ewR
  split_ifs <;> linarith

private lemma ewR_rev {m : ℕ} (a : ℝ) (i j : Fin m) :
    ewR a (Fin.rev i) (Fin.rev j) = ewR a i j := by
  unfold ewR
  have h1 : (Fin.rev i).val + 1 = (Fin.rev j).val ∨ (Fin.rev j).val + 1 = (Fin.rev i).val ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    simp only [Fin.val_rev]; omega
  have h2 : (Fin.rev i).val + 2 = (Fin.rev j).val ∨ (Fin.rev j).val + 2 = (Fin.rev i).val ↔
      i.val + 2 = j.val ∨ j.val + 2 = i.val := by
    simp only [Fin.val_rev]; omega
  simp only [h1, h2]

private lemma mulVec_A_eq {n : ℕ} (a : ℝ) (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (A n a).mulVec v i = ∑ j : Fin (n + 1), ((ewR a i j : ℝ) : ℂ) * (v i - v j) := by
  simp only [Matrix.mulVec, dotProduct, A, edgeWeight_eq_ofReal]
  have hsplit : ∑ j : Fin (n + 1), (if i = j then ∑ k : Fin (n + 1), ((ewR a i k : ℝ) : ℂ) else -((ewR a i j : ℝ) : ℂ)) * v j =
      (∑ k : Fin (n + 1), ((ewR a i k : ℝ) : ℂ)) * v i - ∑ j : Fin (n + 1), ((ewR a i j : ℝ) : ℂ) * v j := by
    have h1 : ∀ j : Fin (n + 1),
        (if i = j then ∑ k : Fin (n + 1), ((ewR a i k : ℝ) : ℂ) else -((ewR a i j : ℝ) : ℂ)) * v j =
        (if i = j then (∑ k : Fin (n + 1), ((ewR a i k : ℝ) : ℂ)) * v i else 0) - ((ewR a i j : ℝ) : ℂ) * v j := by
      intro j
      by_cases hij : i = j
      · subst hij; simp [ewR_self]
      · simp [hij]
    simp_rw [h1]
    simp [Finset.sum_sub_distrib, Finset.sum_ite_eq]
  rw [hsplit, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-! ### Step 2: Explicit row-sum evaluation via neighbor offsets -/

private def termAt {n : ℕ} (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (k : ℤ) : ℝ :=
  if h : 0 ≤ k ∧ k ≤ n then w i - w ⟨k.toNat, by omega⟩ else 0

private lemma sum_ewR_mul_eq {n : ℕ} (a : ℝ) (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), ewR a i j * (w i - w j) =
      termAt w i (i.val - 1) + termAt w i (i.val + 1) +
        a * termAt w i (i.val - 2) + a * termAt w i (i.val + 2) := by
  have hterm : ∀ j : Fin (n + 1),
      ewR a i j * (w i - w j) =
        (if (j.val : ℤ) = (i.val : ℤ) - 1 then w i - w j else 0) +
        (if (j.val : ℤ) = (i.val : ℤ) + 1 then w i - w j else 0) +
        (if (j.val : ℤ) = (i.val : ℤ) - 2 then a * (w i - w j) else 0) +
        (if (j.val : ℤ) = (i.val : ℤ) + 2 then a * (w i - w j) else 0) := by
    intro j
    unfold ewR
    by_cases h1 : (j.val : ℤ) = (i.val : ℤ) - 1
    · have hc0 : i.val + 1 = j.val ∨ j.val + 1 = i.val := Or.inr (by omega)
      have ha : (j.val : ℤ) ≠ (i.val : ℤ) + 1 := by omega
      have hb : (j.val : ℤ) ≠ (i.val : ℤ) - 2 := by omega
      have hc : (j.val : ℤ) ≠ (i.val : ℤ) + 2 := by omega
      rw [if_pos hc0, if_pos h1, if_neg ha, if_neg hb, if_neg hc]; ring
    · by_cases h2 : (j.val : ℤ) = (i.val : ℤ) + 1
      · have hc0 : i.val + 1 = j.val ∨ j.val + 1 = i.val := Or.inl (by omega)
        have hb : (j.val : ℤ) ≠ (i.val : ℤ) - 2 := by omega
        have hc : (j.val : ℤ) ≠ (i.val : ℤ) + 2 := by omega
        rw [if_pos hc0, if_neg h1, if_pos h2, if_neg hb, if_neg hc]; ring
      · have hnot1 : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
        by_cases h3 : (j.val : ℤ) = (i.val : ℤ) - 2
        · have hc0 : i.val + 2 = j.val ∨ j.val + 2 = i.val := Or.inr (by omega)
          have hc : (j.val : ℤ) ≠ (i.val : ℤ) + 2 := by omega
          rw [if_neg hnot1, if_pos hc0, if_neg h1, if_neg h2, if_pos h3, if_neg hc]; ring
        · by_cases h4 : (j.val : ℤ) = (i.val : ℤ) + 2
          · have hc0 : i.val + 2 = j.val ∨ j.val + 2 = i.val := Or.inl (by omega)
            rw [if_neg hnot1, if_pos hc0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]; ring
          · have hnot2 : ¬ (i.val + 2 = j.val ∨ j.val + 2 = i.val) := by omega
            rw [if_neg hnot1, if_neg hnot2, if_neg h1, if_neg h2, if_neg h3, if_neg h4]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsingle : ∀ (k : ℤ) (c : ℝ),
      (∑ j : Fin (n + 1), if (j.val : ℤ) = k then c * (w i - w j) else 0) = c * termAt w i k := by
    intro k c
    unfold termAt
    split_ifs with hk
    · let j0 : Fin (n + 1) := ⟨k.toNat, by omega⟩
      have hiff : ∀ j : Fin (n + 1), ((j.val : ℤ) = k) ↔ j = j0 := by
        intro j; constructor
        · intro hj; ext; dsimp only [j0]; omega
        · intro hj; subst hj; dsimp only [j0]; omega
      simp_rw [hiff]
      simp [Finset.sum_ite_eq', j0]
    · rw [mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro hj
      exact hk ⟨by omega, by omega⟩
  have h1 := hsingle ((i.val : ℤ) - 1) 1
  have h2 := hsingle ((i.val : ℤ) + 1) 1
  have h3 := hsingle ((i.val : ℤ) - 2) a
  have h4 := hsingle ((i.val : ℤ) + 2) a
  simp only [one_mul] at h1 h2
  rw [h1, h2, h3, h4]

private lemma sum_ewR_le {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), ewR a i j ≤ 2 + 2 * a := by
  have h := sum_ewR_mul_eq (n := n) a (fun j => if j = i then 1 else 0) i
  have hlhs : ∑ j : Fin (n + 1), ewR a i j * ((if i = i then (1 : ℝ) else 0) - (if j = i then 1 else 0)) =
      ∑ j : Fin (n + 1), ewR a i j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp [ewR_self]
    · simp [hji]
  rw [hlhs] at h
  rw [h]
  have hbd : ∀ k : ℤ, termAt (fun j => if j = i then (1 : ℝ) else 0) i k ≤ 1 := by
    intro k; unfold termAt; split_ifs <;> simp <;> split_ifs <;> norm_num
  have h1 := hbd ((i.val : ℤ) - 1)
  have h2 := hbd ((i.val : ℤ) + 1)
  have h3 := hbd ((i.val : ℤ) - 2)
  have h4 := hbd ((i.val : ℤ) + 2)
  nlinarith

/-! ### Step 3: Eigenvalues are real and lie in `[0, 4 + 4a]` -/

private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ : ℂ)) ^ 2 = starRingEnd ℂ z * z := by
  rw [mul_comm, Complex.mul_conj']

private lemma eigenvalue_real_and_bounds {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {μ : ℂ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) (heig : (A n a).mulVec v = μ • v) :
    μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re ≤ 4 + 4 * a := by
  have hnorm_pos : 0 < ∑ i : Fin (n + 1), ‖v i‖ ^ 2 := by
    have hex : ∃ i : Fin (n + 1), v i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (funext h)
    obtain ⟨i0, hi0⟩ := hex
    have hpos : 0 < ‖v i0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi0)
    have hle : ‖v i0‖ ^ 2 ≤ ∑ i : Fin (n + 1), ‖v i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ i0)
    linarith
  -- Compute 2 * μ * ∑ ‖v i‖^2 = ∑_i ∑_j ewR(i,j) * ‖v i - v j‖^2
  have hquad : (2 : ℂ) * μ * ((∑ i : Fin (n + 1), ‖v i‖ ^ 2 : ℝ) : ℂ) =
      ((∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ewR a i j * ‖v i - v j‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : μ * ((∑ i : Fin (n + 1), ‖v i‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ((ewR a i j : ℝ) : ℂ) * (starRingEnd ℂ (v i) * (v i - v j)) := by
      have hsum_norm : ((∑ i : Fin (n + 1), ‖v i‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : Fin (n + 1), starRingEnd ℂ (v i) * v i := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ofReal_norm_sq (v i)
      rw [hsum_norm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrow := congrFun heig i
      simp only [Pi.smul_apply, smul_eq_mul] at hrow
      rw [mulVec_A_eq] at hrow
      calc μ * (starRingEnd ℂ (v i) * v i) = starRingEnd ℂ (v i) * (μ * v i) := by ring
        _ = starRingEnd ℂ (v i) * ∑ j : Fin (n + 1), ((ewR a i j : ℝ) : ℂ) * (v i - v j) := by rw [← hrow]
        _ = ∑ j : Fin (n + 1), ((ewR a i j : ℝ) : ℂ) * (starRingEnd ℂ (v i) * (v i - v j)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : μ * ((∑ i : Fin (n + 1), ‖v i‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ((ewR a i j : ℝ) : ℂ) * (starRingEnd ℂ (v j) * (v j - v i)) := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [ewR_symm a j i]
    have hadd : (2 : ℂ) * μ * ((∑ i : Fin (n + 1), ‖v i‖ ^ 2 : ℝ) : ℂ) =
        μ * ((∑ i : Fin (n + 1), ‖v i‖ ^ 2 : ℝ) : ℂ) + μ * ((∑ i : Fin (n + 1), ‖v i‖ ^ 2 : ℝ) : ℂ) := by ring
    rw [hadd]
    conv_lhs => arg 1; rw [h1]
    conv_lhs => arg 2; rw [h2]
    rw [← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ofReal_norm_sq (v i - v j), map_sub]
    ring
  have him_eq := congrArg Complex.im hquad
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul] at him_eq
  have hμim : μ.im = 0 := by nlinarith
  have hre_eq := congrArg Complex.re hquad
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul] at hre_eq
  have hsum_nn : 0 ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ewR a i j * ‖v i - v j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (ewR_nonneg ha i j) (sq_nonneg _)
  have hμge : 0 ≤ μ.re := by nlinarith
  have hsum_ub : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ewR a i j * ‖v i - v j‖ ^ 2 ≤
      (2 * (4 + 4 * a)) * ∑ i : Fin (n + 1), ‖v i‖ ^ 2 := by
    have hpt : ∀ i j : Fin (n + 1), ewR a i j * ‖v i - v j‖ ^ 2 ≤
        ewR a i j * (2 * ‖v i‖ ^ 2 + 2 * ‖v j‖ ^ 2) := by
      intro i j
      refine mul_le_mul_of_nonneg_left ?_ (ewR_nonneg ha i j)
      have htri : ‖v i - v j‖ ≤ ‖v i‖ + ‖v j‖ := norm_sub_le (v i) (v j)
      have hsq : ‖v i - v j‖ ^ 2 ≤ (‖v i‖ + ‖v j‖) ^ 2 := by
        nlinarith [norm_nonneg (v i - v j), norm_nonneg (v i), norm_nonneg (v j)]
      nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
    calc ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ewR a i j * ‖v i - v j‖ ^ 2
        ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (2 * ewR a i j * ‖v i‖ ^ 2 + 2 * ewR a i j * ‖v j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          linarith [hpt i j]
      _ = (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), 2 * ewR a i j * ‖v i‖ ^ 2) +
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), 2 * ewR a i j * ‖v j‖ ^ 2) := by
          simp only [Finset.sum_add_distrib]
      _ = 4 * ∑ i : Fin (n + 1), (∑ j : Fin (n + 1), ewR a i j) * ‖v i‖ ^ 2 := by
          have hs1 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), 2 * ewR a i j * ‖v i‖ ^ 2 =
              2 * ∑ i : Fin (n + 1), (∑ j : Fin (n + 1), ewR a i j) * ‖v i‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          have hs2 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), 2 * ewR a i j * ‖v j‖ ^ 2 =
              2 * ∑ i : Fin (n + 1), (∑ j : Fin (n + 1), ewR a i j) * ‖v i‖ ^ 2 := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [ewR_symm a j i]; ring
          linarith
      _ ≤ 4 * ∑ i : Fin (n + 1), (2 + 2 * a) * ‖v i‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_right (sum_ewR_le ha i) (sq_nonneg _)
      _ = (2 * (4 + 4 * a)) * ∑ i : Fin (n + 1), ‖v i‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring
  have hμle : μ.re ≤ 4 + 4 * a := by nlinarith
  exact ⟨hμim, hμge, hμle⟩

/-! ### Step 4: Real eigenvector cannot vanish at index `0` for `0 < a < 1 / 20` -/

private lemma real_eigenvector_zero_ne {n : ℕ} {a μ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1 / 20) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 4 + 4 * a)
    {w : Fin (n + 1) → ℝ} (hw_ne : w ≠ 0)
    (heq : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), ewR a i j * (w i - w j) = μ * w i) :
    w 0 ≠ 0 := by
  intro hw0
  -- Handle n = 0 and n = 1
  by_cases hn0 : n = 0
  · subst hn0
    apply hw_ne; ext i; fin_cases i; exact hw0
  by_cases hn1 : n = 1
  · subst hn1
    have hrow0 := heq 0
    rw [sum_ewR_mul_eq] at hrow0
    have ht1 : termAt w 0 (0 - 1) = 0 := by unfold termAt; simp
    have ht2 : termAt w 0 (0 + 1) = w 0 - w 1 := by unfold termAt; simp
    have ht3 : termAt w 0 (0 - 2) = 0 := by unfold termAt; simp
    have ht4 : termAt w 0 (0 + 2) = 0 := by unfold termAt; simp
    simp only [Fin.val_zero, Nat.cast_zero, ht1, ht2, ht3, ht4, hw0] at hrow0
    have hw1 : w 1 = 0 := by linarith
    apply hw_ne; ext i; fin_cases i; exact hw0; exact hw1
  have hn2 : 2 ≤ n := by omega
  -- Helper to extract row equations for each index
  have hrow_eq : ∀ (i : Fin (n + 1)),
      termAt w i (i.val - 1) + termAt w i (i.val + 1) +
        a * termAt w i (i.val - 2) + a * termAt w i (i.val + 2) = μ * w i := by
    intro i; rw [← sum_ewR_mul_eq]; exact heq i
  -- Prove w 1 ≠ 0 (else strong induction kills all w k)
  have hw1_ne : w ⟨1, by omega⟩ ≠ 0 := by
    intro hw1
    have hall : ∀ k : ℕ, (hk : k ≤ n) → w ⟨k, by omega⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        match k with
        | 0 => exact hw0
        | 1 => exact hw1
        | k + 2 =>
          have hr := hrow_eq ⟨k, by omega⟩
          have hk0 : w ⟨k, by omega⟩ = 0 := ih k (by omega) (by omega)
          have hk1 : w ⟨k + 1, by omega⟩ = 0 := ih (k + 1) (by omega) (by omega)
          have ht_m1 : termAt w ⟨k, by omega⟩ ((k : ℤ) - 1) = 0 := by
            unfold termAt; split_ifs with h
            · have he : (⟨((k : ℤ) - 1).toNat, by omega⟩ : Fin (n + 1)) = ⟨k - 1, by omega⟩ := by ext; dsimp; omega
              rw [he, hk0, ih (k - 1) (by omega) (by omega), sub_zero]
            · rfl
          have ht_p1 : termAt w ⟨k, by omega⟩ ((k : ℤ) + 1) = 0 := by
            unfold termAt; split_ifs with h
            · have he : (⟨((k : ℤ) + 1).toNat, by omega⟩ : Fin (n + 1)) = ⟨k + 1, by omega⟩ := by ext; dsimp
              rw [he, hk0, hk1, sub_zero]
            · rfl
          have ht_m2 : termAt w ⟨k, by omega⟩ ((k : ℤ) - 2) = 0 := by
            unfold termAt; split_ifs with h
            · have he : (⟨((k : ℤ) - 2).toNat, by omega⟩ : Fin (n + 1)) = ⟨k - 2, by omega⟩ := by ext; dsimp; omega
              rw [he, hk0, ih (k - 2) (by omega) (by omega), sub_zero]
            · rfl
          have ht_p2 : termAt w ⟨k, by omega⟩ ((k : ℤ) + 2) = -w ⟨k + 2, by omega⟩ := by
            unfold termAt
            have hcond : (0 : ℤ) ≤ (k : ℤ) + 2 ∧ (k : ℤ) + 2 ≤ (n : ℤ) := by omega
            rw [dif_pos hcond]
            have he : (⟨((k : ℤ) + 2).toNat, by omega⟩ : Fin (n + 1)) = ⟨k + 2, by omega⟩ := by ext; dsimp; omega
            rw [he, hk0, zero_sub]
          simp only [ht_m1, ht_p1, ht_m2, ht_p2, hk0, mul_zero, zero_add, add_zero] at hr
          nlinarith
    apply hw_ne; ext i; exact hall i.val (by omega)
  -- WLOG w 1 > 0 by negating w if needed
  suffices hpos_case : ∀ (w : Fin (n + 1) → ℝ),
      w 0 = 0 → 0 < w ⟨1, by omega⟩ →
      (∀ i : Fin (n + 1), termAt w i (i.val - 1) + termAt w i (i.val + 1) +
        a * termAt w i (i.val - 2) + a * termAt w i (i.val + 2) = μ * w i) → False by
    rcases lt_or_gt_of_ne hw1_ne with hlt | hgt
    · refine hpos_case (-w) (by simp [hw0]) (by simp [hlt]) fun i => ?_
      have hr := hrow_eq i
      have hneg_t : ∀ k : ℤ, termAt (-w) i k = -termAt w i k := by
        intro k; unfold termAt; split_ifs <;> simp <;> ring
      simp only [hneg_t, Pi.neg_apply]
      linarith
    · exact hpos_case w hw0 hgt hrow_eq
  clear hw_ne heq hrow_eq hw0 hw1_ne w
  intro w hw0 hw1 hrow
  -- Define alternating sequence u_k = (-1)^(k-1) * w_k for k ≥ 1, u_0 = 0
  let u : Fin (n + 1) → ℝ := fun i => if i.val = 0 then 0 else (-1 : ℝ) ^ (i.val - 1) * w i
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u ⟨1, by omega⟩ = w ⟨1, by omega⟩ := by simp [u]
  have hterm_val : ∀ (i : Fin (n + 1)) (k : ℕ) (hk : k ≤ n),
      termAt w i (k : ℤ) = w i - w ⟨k, by omega⟩ := by
    intro i k hk
    unfold termAt
    have hc : (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ (n : ℤ) := by omega
    rw [dif_pos hc]
    rfl
  -- Row 0: -w 1 - a * w 2 = 0, so a * u 2 = u 1
  have hrow0_u : a * u ⟨2, by omega⟩ = u ⟨1, by omega⟩ := by
    have hr := hrow 0
    have ht1 : termAt w 0 ((0 : ℕ) - 1 : ℤ) = 0 := by unfold termAt; simp
    have ht2 : termAt w 0 ((0 : ℕ) + 1 : ℤ) = w 0 - w ⟨1, by omega⟩ := by
      simpa using hterm_val 0 1 (by omega)
    have ht3 : termAt w 0 ((0 : ℕ) - 2 : ℤ) = 0 := by unfold termAt; simp
    have ht4 : termAt w 0 ((0 : ℕ) + 2 : ℤ) = w 0 - w ⟨2, by omega⟩ := by
      simpa using hterm_val 0 2 (by omega)
    simp only [Fin.val_zero, ht1, ht2, ht3, ht4, hw0] at hr
    have hu2 : u ⟨2, by omega⟩ = -w ⟨2, by omega⟩ := by simp [u]
    rw [hu2, hu1]; linarith
  -- Case n = 2
  by_cases hn2eq : n = 2
  · subst hn2eq
    have hr := hrow ⟨1, by omega⟩
    have ht1 : termAt w ⟨1, by omega⟩ ((1 : ℕ) - 1 : ℤ) = w ⟨1, by omega⟩ - w 0 := by
      simpa using hterm_val ⟨1, by omega⟩ 0 (by omega)
    have ht2 : termAt w ⟨1, by omega⟩ ((1 : ℕ) + 1 : ℤ) = w ⟨1, by omega⟩ - w ⟨2, by omega⟩ := by
      simpa using hterm_val ⟨1, by omega⟩ 2 (by omega)
    have ht3 : termAt w ⟨1, by omega⟩ ((1 : ℕ) - 2 : ℤ) = 0 := by unfold termAt; simp
    have ht4 : termAt w ⟨1, by omega⟩ ((1 : ℕ) + 2 : ℤ) = 0 := by unfold termAt; simp
    simp only [ht1, ht2, ht3, ht4, hw0] at hr
    have hu2 : u ⟨2, by omega⟩ = -w ⟨2, by omega⟩ := by simp [u]
    have heq2 : u ⟨2, by omega⟩ + (2 - μ) * u ⟨1, by omega⟩ = 0 := by rw [hu2, hu1]; linarith
    have : 20 * u ⟨1, by omega⟩ < u ⟨2, by omega⟩ := by nlinarith [hrow0_u, hu1, hw1]
    nlinarith [hu1, hw1]
  have hn3 : 3 ≤ n := by omega
  -- Row 1: a * u 3 = u 2 + (2 + a - μ) * u 1
  have hrow1_u : a * u ⟨3, by omega⟩ = u ⟨2, by omega⟩ + (2 + a - μ) * u ⟨1, by omega⟩ := by
    have hr := hrow ⟨1, by omega⟩
    have ht1 : termAt w ⟨1, by omega⟩ ((1 : ℕ) - 1 : ℤ) = w ⟨1, by omega⟩ - w 0 := by
      simpa using hterm_val ⟨1, by omega⟩ 0 (by omega)
    have ht2 : termAt w ⟨1, by omega⟩ ((1 : ℕ) + 1 : ℤ) = w ⟨1, by omega⟩ - w ⟨2, by omega⟩ := by
      simpa using hterm_val ⟨1, by omega⟩ 2 (by omega)
    have ht3 : termAt w ⟨1, by omega⟩ ((1 : ℕ) - 2 : ℤ) = 0 := by unfold termAt; simp
    have ht4 : termAt w ⟨1, by omega⟩ ((1 : ℕ) + 2 : ℤ) = w ⟨1, by omega⟩ - w ⟨3, by omega⟩ := by
      simpa using hterm_val ⟨1, by omega⟩ 3 (by omega)
    simp only [ht1, ht2, ht3, ht4, hw0] at hr
    have hu2 : u ⟨2, by omega⟩ = -w ⟨2, by omega⟩ := by simp [u]
    have hu3 : u ⟨3, by omega⟩ = w ⟨3, by omega⟩ := by simp [u]
    rw [hu3, hu2, hu1]; linarith
  -- General interior row k (2 ≤ k ≤ n - 2)
  have hrow_int : ∀ (k : ℕ) (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n),
      a * u ⟨k + 2, by omega⟩ =
        u ⟨k + 1, by omega⟩ + (2 + 2 * a - μ) * u ⟨k, by omega⟩ +
          u ⟨k - 1, by omega⟩ - a * u ⟨k - 2, by omega⟩ := by
    intro k hk2 hkn
    have hr := hrow ⟨k, by omega⟩
    have ht1 : termAt w ⟨k, by omega⟩ ((k : ℕ) - 1 : ℤ) = w ⟨k, by omega⟩ - w ⟨k - 1, by omega⟩ := by
      rw [show ((k : ℕ) - 1 : ℤ) = ((k - 1 : ℕ) : ℤ) by omega]
      exact hterm_val ⟨k, by omega⟩ (k - 1) (by omega)
    have ht2 : termAt w ⟨k, by omega⟩ ((k : ℕ) + 1 : ℤ) = w ⟨k, by omega⟩ - w ⟨k + 1, by omega⟩ := by
      rw [show ((k : ℕ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by omega]
      exact hterm_val ⟨k, by omega⟩ (k + 1) (by omega)
    have ht3 : termAt w ⟨k, by omega⟩ ((k : ℕ) - 2 : ℤ) = w ⟨k, by omega⟩ - w ⟨k - 2, by omega⟩ := by
      rw [show ((k : ℕ) - 2 : ℤ) = ((k - 2 : ℕ) : ℤ) by omega]
      exact hterm_val ⟨k, by omega⟩ (k - 2) (by omega)
    have ht4 : termAt w ⟨k, by omega⟩ ((k : ℕ) + 2 : ℤ) = w ⟨k, by omega⟩ - w ⟨k + 2, by omega⟩ := by
      rw [show ((k : ℕ) + 2 : ℤ) = ((k + 2 : ℕ) : ℤ) by omega]
      exact hterm_val ⟨k, by omega⟩ (k + 2) (by omega)
    simp only [ht1, ht2, ht3, ht4] at hr
    -- Multiply hr by (-1)^(k - 1)
    have hmul := congrArg (fun x => (-1 : ℝ) ^ (k - 1) * x) hr
    have hs_k : (-1 : ℝ) ^ (k - 1) * w ⟨k, by omega⟩ = u ⟨k, by omega⟩ := by
      simp only [u, show k ≠ 0 by omega, ↓reduceIte]
    have hs_p1 : (-1 : ℝ) ^ (k - 1) * w ⟨k + 1, by omega⟩ = -u ⟨k + 1, by omega⟩ := by
      simp only [u, show k + 1 ≠ 0 by omega, ↓reduceIte]
      have : (k + 1 - 1 : ℕ) = (k - 1) + 1 := by omega
      rw [this, pow_succ]; ring
    have hs_p2 : (-1 : ℝ) ^ (k - 1) * w ⟨k + 2, by omega⟩ = u ⟨k + 2, by omega⟩ := by
      simp only [u, show k + 2 ≠ 0 by omega, ↓reduceIte]
      have : (k + 2 - 1 : ℕ) = (k - 1) + 2 := by omega
      rw [this, pow_add]; norm_num
    have hs_m1 : (-1 : ℝ) ^ (k - 1) * w ⟨k - 1, by omega⟩ = -u ⟨k - 1, by omega⟩ := by
      simp only [u, show k - 1 ≠ 0 by omega, ↓reduceIte]
      have : (k - 1 : ℕ) = (k - 1 - 1) + 1 := by omega
      conv_lhs => arg 1; rw [this, pow_succ]
      ring
    have hs_m2 : (-1 : ℝ) ^ (k - 1) * w ⟨k - 2, by omega⟩ = u ⟨k - 2, by omega⟩ := by
      by_cases hk2' : k = 2
      · subst hk2'; simp [u, hw0]
      · simp only [u, show k - 2 ≠ 0 by omega, ↓reduceIte]
        have : (k - 1 : ℕ) = (k - 2 - 1) + 2 := by omega
        conv_lhs => arg 1; rw [this, pow_add]
        norm_num
    have hmul' : (2 + 2 * a - μ) * ((-1 : ℝ) ^ (k - 1) * w ⟨k, by omega⟩) -
        ((-1 : ℝ) ^ (k - 1) * w ⟨k - 1, by omega⟩) -
        ((-1 : ℝ) ^ (k - 1) * w ⟨k + 1, by omega⟩) -
        a * ((-1 : ℝ) ^ (k - 1) * w ⟨k - 2, by omega⟩) -
        a * ((-1 : ℝ) ^ (k - 1) * w ⟨k + 2, by omega⟩) = 0 := by
      linear_combination hmul
    rw [hs_k, hs_m1, hs_p1, hs_m2, hs_p2] at hmul'
    linarith
  -- Strong induction: for all m ≤ n, (1 ≤ m → 0 < u m) and (2 ≤ m → u (m-1) ≤ 2*a*u m) and (1 ≤ m → u (m-1) ≤ u m)
  have hind : ∀ (m : ℕ) (hm : m ≤ n),
      (0 ≤ u ⟨m, by omega⟩) ∧
      (1 ≤ m → 0 < u ⟨m, by omega⟩) ∧
      (1 ≤ m → u ⟨m - 1, by omega⟩ ≤ u ⟨m, by omega⟩) ∧
      (2 ≤ m → u ⟨m - 1, by omega⟩ ≤ 2 * a * u ⟨m, by omega⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      match m with
      | 0 => exact ⟨by simpa using hu0.ge, by omega, by omega, by omega⟩
      | 1 =>
        have hpos : 0 < u ⟨1, by omega⟩ := by rw [hu1]; exact hw1
        exact ⟨hpos.le, fun _ => hpos, fun _ => by simpa [hu0] using hpos.le, by omega⟩
      | 2 =>
        have h1pos : 0 < u ⟨1, by omega⟩ := by rw [hu1]; exact hw1
        have h2pos : 0 < u ⟨2, by omega⟩ := by nlinarith only [hrow0_u, ha0, h1pos]
        have hstep : u ⟨1, by omega⟩ ≤ 2 * a * u ⟨2, by omega⟩ := by nlinarith only [hrow0_u, ha0, h2pos]
        have hle : u ⟨1, by omega⟩ ≤ u ⟨2, by omega⟩ := by nlinarith only [hstep, ha1, h2pos]
        exact ⟨h2pos.le, fun _ => h2pos, fun _ => hle, fun _ => hstep⟩
      | 3 =>
        have h1pos : 0 < u ⟨1, by omega⟩ := by rw [hu1]; exact hw1
        have h2 := ih 2 (by omega) (by omega)
        have h2pos : 0 < u ⟨2, by omega⟩ := h2.2.1 (by omega)
        have h12 : u ⟨1, by omega⟩ ≤ 2 * a * u ⟨2, by omega⟩ := h2.2.2.2 (by omega)
        have hstep : u ⟨2, by omega⟩ ≤ 2 * a * u ⟨3, by omega⟩ := by
          have : -(2 + 3 * a) ≤ 2 + a - μ := by linarith only [hμ1]
          have hmul : -(2 + 3 * a) * u ⟨1, by omega⟩ ≤ (2 + a - μ) * u ⟨1, by omega⟩ :=
            mul_le_mul_of_nonneg_right this h1pos.le
          have hb1 : (2 + 3 * a) * u ⟨1, by omega⟩ ≤ (2 + 3 * a) * (2 * a * u ⟨2, by omega⟩) :=
            mul_le_mul_of_nonneg_left h12 (by linarith only [ha0])
          have hb2 : (2 + 3 * a) * (2 * a) ≤ 1 / 2 := by nlinarith only [ha0, ha1]
          have hb3 : (2 + 3 * a) * (2 * a * u ⟨2, by omega⟩) ≤ (1 / 2) * u ⟨2, by omega⟩ := by
            have := mul_le_mul_of_nonneg_right hb2 h2pos.le
            linarith only [this]
          linarith only [hrow1_u, hmul, hb1, hb3]
        have h3pos : 0 < u ⟨3, by omega⟩ := by nlinarith only [hstep, h2pos, ha0]
        have hle : u ⟨2, by omega⟩ ≤ u ⟨3, by omega⟩ := by nlinarith only [hstep, ha1, h3pos]
        exact ⟨h3pos.le, fun _ => h3pos, fun _ => hle, fun _ => hstep⟩
      | k + 4 =>
        have hrec := hrow_int (k + 2) (by omega) (by omega)
        have ih3 := ih (k + 3) (by omega) (by omega)
        have ih2 := ih (k + 2) (by omega) (by omega)
        have ih1 := ih (k + 1) (by omega) (by omega)
        have h3pos : 0 < u ⟨k + 3, by omega⟩ := ih3.2.1 (by omega)
        have h2pos : 0 < u ⟨k + 2, by omega⟩ := ih2.2.1 (by omega)
        have h1nn : 0 ≤ u ⟨k + 1, by omega⟩ := ih1.1
        have h23 : u ⟨k + 2, by omega⟩ ≤ 2 * a * u ⟨k + 3, by omega⟩ := ih3.2.2.2 (by omega)
        have h01 : u ⟨k, by omega⟩ ≤ u ⟨k + 1, by omega⟩ := ih1.2.2.1 (by omega)
        have h12 : u ⟨k + 1, by omega⟩ ≤ u ⟨k + 2, by omega⟩ := ih2.2.2.1 (by omega)
        have h03 : u ⟨k, by omega⟩ ≤ 2 * a * u ⟨k + 3, by omega⟩ := by linarith only [h01, h12, h23]
        have hstep : u ⟨k + 3, by omega⟩ ≤ 2 * a * u ⟨k + 4, by omega⟩ := by
          have : -(2 + 2 * a) ≤ 2 + 2 * a - μ := by linarith only [hμ1]
          have hmul : -(2 + 2 * a) * u ⟨k + 2, by omega⟩ ≤ (2 + 2 * a - μ) * u ⟨k + 2, by omega⟩ :=
            mul_le_mul_of_nonneg_right this h2pos.le
          have hrec' : a * u ⟨k + 4, by omega⟩ =
              u ⟨k + 3, by omega⟩ + (2 + 2 * a - μ) * u ⟨k + 2, by omega⟩ +
                u ⟨k + 1, by omega⟩ - a * u ⟨k, by omega⟩ := by
            simpa [Nat.add_sub_cancel] using hrec
          have hb1 : (2 + 2 * a) * u ⟨k + 2, by omega⟩ ≤ (2 + 2 * a) * (2 * a * u ⟨k + 3, by omega⟩) :=
            mul_le_mul_of_nonneg_left h23 (by linarith only [ha0])
          have hb2 : a * u ⟨k, by omega⟩ ≤ a * (2 * a * u ⟨k + 3, by omega⟩) :=
            mul_le_mul_of_nonneg_left h03 ha0.le
          have hb3 : (2 + 2 * a) * (2 * a) + a * (2 * a) ≤ 1 / 2 := by nlinarith only [ha0, ha1]
          have hb4 : ((2 + 2 * a) * (2 * a) + a * (2 * a)) * u ⟨k + 3, by omega⟩ ≤ (1 / 2) * u ⟨k + 3, by omega⟩ :=
            mul_le_mul_of_nonneg_right hb3 h3pos.le
          linarith only [hrec', hmul, hb1, hb2, hb4, h1nn]
        have h4pos : 0 < u ⟨k + 4, by omega⟩ := by nlinarith only [hstep, h3pos, ha0]
        have hle : u ⟨k + 3, by omega⟩ ≤ u ⟨k + 4, by omega⟩ := by nlinarith only [hstep, ha1, h4pos]
        exact ⟨h4pos.le, fun _ => h4pos, fun _ => hle, fun _ => hstep⟩
  -- Contradiction at row n - 1 (n ≥ 3)!
  have hr_last := hrow ⟨n - 1, by omega⟩
  have ht1 : termAt w ⟨n - 1, by omega⟩ ((n - 1 : ℕ) - 1 : ℤ) = w ⟨n - 1, by omega⟩ - w ⟨n - 2, by omega⟩ := by
    rw [show ((n - 1 : ℕ) - 1 : ℤ) = ((n - 2 : ℕ) : ℤ) by omega]
    exact hterm_val ⟨n - 1, by omega⟩ (n - 2) (by omega)
  have ht2 : termAt w ⟨n - 1, by omega⟩ ((n - 1 : ℕ) + 1 : ℤ) = w ⟨n - 1, by omega⟩ - w ⟨n, by omega⟩ := by
    rw [show ((n - 1 : ℕ) + 1 : ℤ) = ((n : ℕ) : ℤ) by omega]
    exact hterm_val ⟨n - 1, by omega⟩ n le_rfl
  have ht3 : termAt w ⟨n - 1, by omega⟩ ((n - 1 : ℕ) - 2 : ℤ) = w ⟨n - 1, by omega⟩ - w ⟨n - 3, by omega⟩ := by
    rw [show ((n - 1 : ℕ) - 2 : ℤ) = ((n - 3 : ℕ) : ℤ) by omega]
    exact hterm_val ⟨n - 1, by omega⟩ (n - 3) (by omega)
  have ht4 : termAt w ⟨n - 1, by omega⟩ ((n - 1 : ℕ) + 2 : ℤ) = 0 := by
    unfold termAt; rw [dif_neg]; omega
  simp only [ht1, ht2, ht3, ht4, mul_zero, add_zero] at hr_last
  have hmul := congrArg (fun x => (-1 : ℝ) ^ (n - 2) * x) hr_last
  have hs_n1 : (-1 : ℝ) ^ (n - 2) * w ⟨n - 1, by omega⟩ = u ⟨n - 1, by omega⟩ := by
    simp only [u, show n - 1 ≠ 0 by omega, ↓reduceIte]
    have : n - 1 - 1 = n - 2 := by omega
    rw [this]
  have hs_n : (-1 : ℝ) ^ (n - 2) * w ⟨n, by omega⟩ = -u ⟨n, by omega⟩ := by
    simp only [u, show n ≠ 0 by omega, ↓reduceIte]
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, pow_succ]; ring
  have hs_n2 : (-1 : ℝ) ^ (n - 2) * w ⟨n - 2, by omega⟩ = -u ⟨n - 2, by omega⟩ := by
    simp only [u, show n - 2 ≠ 0 by omega, ↓reduceIte]
    have : n - 2 = (n - 2 - 1) + 1 := by omega
    conv_lhs => arg 1; rw [this, pow_succ]
    ring
  have hs_n3 : (-1 : ℝ) ^ (n - 2) * w ⟨n - 3, by omega⟩ = u ⟨n - 3, by omega⟩ := by
    by_cases hn3eq : n = 3
    · subst hn3eq; simp [u, hw0]
    · simp only [u, show n - 3 ≠ 0 by omega, ↓reduceIte]
      have : n - 2 = (n - 3 - 1) + 2 := by omega
      conv_lhs => arg 1; rw [this, pow_add]
      norm_num
  have hzero_eq : u ⟨n, by omega⟩ + (2 + a - μ) * u ⟨n - 1, by omega⟩ +
      u ⟨n - 2, by omega⟩ - a * u ⟨n - 3, by omega⟩ = 0 := by
    have hmul' : (2 + a - μ) * ((-1 : ℝ) ^ (n - 2) * w ⟨n - 1, by omega⟩) -
        ((-1 : ℝ) ^ (n - 2) * w ⟨n - 2, by omega⟩) -
        ((-1 : ℝ) ^ (n - 2) * w ⟨n, by omega⟩) -
        a * ((-1 : ℝ) ^ (n - 2) * w ⟨n - 3, by omega⟩) = 0 := by
      linear_combination hmul
    rw [hs_n1, hs_n, hs_n2, hs_n3] at hmul'
    linarith
  have ihn := hind n le_rfl
  have ihn1 := hind (n - 1) (by omega)
  have ihn2 := hind (n - 2) (by omega)
  have hun1_pos : 0 < u ⟨n - 1, by omega⟩ := ihn1.2.1 (by omega)
  have hstep_n : u ⟨n - 1, by omega⟩ ≤ 2 * a * u ⟨n, by omega⟩ := ihn.2.2.2 (by omega)
  have hun2_nn : 0 ≤ u ⟨n - 2, by omega⟩ := ihn2.1
  have h3_le_2 : u ⟨n - 3, by omega⟩ ≤ u ⟨n - 2, by omega⟩ := by
    have := ihn2.2.2.1 (by omega)
    simpa [show n - 2 - 1 = n - 3 by omega] using this
  have h2_le_1 : u ⟨n - 2, by omega⟩ ≤ u ⟨n - 1, by omega⟩ := by
    have := ihn1.2.2.1 (by omega)
    simpa [show n - 1 - 1 = n - 2 by omega] using this
  have h3_le_1 : u ⟨n - 3, by omega⟩ ≤ u ⟨n - 1, by omega⟩ := le_trans h3_le_2 h2_le_1
  have hbig : 10 * u ⟨n - 1, by omega⟩ ≤ u ⟨n, by omega⟩ := by
    have h1 : 2 * a ≤ 1 / 10 := by linarith only [ha1]
    have h2 := mul_le_mul_of_nonneg_right h1 ihn.1
    linarith only [hstep_n, h2]
  have hmid : -3 * u ⟨n - 1, by omega⟩ ≤ (2 + a - μ) * u ⟨n - 1, by omega⟩ :=
    mul_le_mul_of_nonneg_right (by linarith only [hμ1, ha1]) hun1_pos.le
  have h3a : a * u ⟨n - 3, by omega⟩ ≤ u ⟨n - 1, by omega⟩ := by
    have h1 := mul_le_mul_of_nonneg_left h3_le_1 ha0.le
    have h2 := mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith only [ha1]) hun1_pos.le
    linarith only [h1, h2]
  linarith only [hzero_eq, hbig, hmid, hun2_nn, h3a, hun1_pos]

/-! ### Step 5: Complex eigenvectors and centrosymmetry -/

private lemma complex_eigenvector_zero_ne {n : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 20)
    {μ : ℂ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) (heig : (A n a).mulVec v = μ • v) :
    v 0 ≠ 0 := by
  obtain ⟨hμim, hμ0, hμ1⟩ := eigenvalue_real_and_bounds ha0.le hv heig
  intro hv0
  have hrow_re : ∀ i : Fin (n + 1),
      ∑ j : Fin (n + 1), ewR a i j * ((v i).re - (v j).re) = μ.re * (v i).re := by
    intro i
    have h := congrArg Complex.re (congrFun heig i)
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, hμim, zero_mul, sub_zero] at h
    rw [mulVec_A_eq, Complex.re_sum] at h
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re] using h
  have hrow_im : ∀ i : Fin (n + 1),
      ∑ j : Fin (n + 1), ewR a i j * ((v i).im - (v j).im) = μ.re * (v i).im := by
    intro i
    have h := congrArg Complex.im (congrFun heig i)
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im, hμim, zero_mul, add_zero] at h
    rw [mulVec_A_eq, Complex.im_sum] at h
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im] using h
  by_cases hre0 : (fun i => (v i).re) = 0
  · have him_ne : (fun i => (v i).im) ≠ 0 := by
      intro him0
      apply hv; funext i; apply Complex.ext
      · exact congrFun hre0 i
      · exact congrFun him0 i
    exact real_eigenvector_zero_ne ha0 ha1 hμ0 hμ1 him_ne hrow_im (by simp [hv0])
  · exact real_eigenvector_zero_ne ha0 ha1 hμ0 hμ1 hre0 hrow_re (by simp [hv0])

theorem main_proof : ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (a : ℝ), 0 < a → a < ε →
    ∀ (μ : ℂ) (v : Fin (n + 1) → ℂ), v ≠ 0 →
      (A n a).mulVec v = μ • v → v 0 ≠ 0 ∧ v (Fin.last n) ≠ 0 := by
  refine ⟨1 / 20, by norm_num, ?_⟩
  intro n a ha0 ha1 μ v hv heig
  refine ⟨complex_eigenvector_zero_ne ha0 ha1 hv heig, ?_⟩
  -- Centrosymmetry: reverse v to vRev i = v (Fin.rev i)
  let vRev : Fin (n + 1) → ℂ := fun i => v (Fin.rev i)
  have hvRev_ne : vRev ≠ 0 := by
    intro h0; apply hv; ext i
    have := congrFun h0 (Fin.rev i)
    simpa [vRev] using this
  have hvRev_eig : (A n a).mulVec vRev = μ • vRev := by
    ext i
    rw [mulVec_A_eq]
    have hrow := congrFun heig (Fin.rev i)
    rw [mulVec_A_eq] at hrow
    simp only [Pi.smul_apply, smul_eq_mul, vRev] at hrow ⊢
    rw [← hrow]
    calc ∑ j : Fin (n + 1), ((ewR a i j : ℝ) : ℂ) * (v (Fin.rev i) - v (Fin.rev j))
        = ∑ j : Fin (n + 1), ((ewR a (Fin.rev i) (Fin.rev j) : ℝ) : ℂ) * (v (Fin.rev i) - v (Fin.rev j)) := by
            refine Finset.sum_congr rfl fun j _ => by rw [ewR_rev]
      _ = ∑ j : Fin (n + 1), ((ewR a (Fin.rev i) j : ℝ) : ℂ) * (v (Fin.rev i) - v j) :=
            Equiv.sum_comp Fin.revPerm (fun j => ((ewR a (Fin.rev i) j : ℝ) : ℂ) * (v (Fin.rev i) - v j))
  have h0 := complex_eigenvector_zero_ne ha0 ha1 hvRev_ne hvRev_eig
  simpa [vRev, Fin.rev_zero] using h0

end OMA_Proof_mo_416732

theorem OMA.solution : type_of% @OMA.S_mo_416732.main :=
  OMA_Proof_mo_416732.main_proof
