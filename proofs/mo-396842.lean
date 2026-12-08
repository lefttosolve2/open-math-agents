import OMAStatements.S_mo_396842

/-!
# Extension of a Hermitian vector bundle to the Riemannian double

Complete proof of `OMA.S_mo_396842.main` (MathOverflow 396842): every smooth
finite-rank complex vector bundle with smooth Hermitian metric and compatible
connection on a compact smooth manifold with boundary extends smoothly (bundle,
Hermitian metric, and compatible connection) to any Riemannian double.
-/

namespace MO396842Proof

open scoped Manifold ContDiff BigOperators Matrix
open Bundle OMA.S_mo_396842

/-! ### Section 1: Seeley's half-space smooth extension operator -/

private noncomputable def seeleyApprox (k M : ℕ) : ℝ :=
  ∏ j ∈ (Finset.range (M + 1)).erase k,
    (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)

private lemma seeleyApprox_lagrange {M m : ℕ} (hm : m ≤ M) :
    ∑ k ∈ Finset.range (M + 1), seeleyApprox k M * (-(2 : ℝ) ^ k) ^ m = 1 := by
  let node : ℕ → ℝ := fun j => -((2 : ℝ) ^ j)
  have hnode_inj : ∀ i j : ℕ, i ≠ j → node i ≠ node j := by
    intro i j hij heq
    have h1 : (2 : ℝ) ^ i = (2 : ℝ) ^ j := by dsimp [node] at heq; linarith
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd h1 (ne_of_lt (pow_lt_pow_right₀ (by norm_num) hlt))
    · exact hij rfl
    · exact absurd h1 (ne_of_gt (pow_lt_pow_right₀ (by norm_num) hgt))
  let L : ℕ → Polynomial ℝ := fun k =>
    ∏ j ∈ (Finset.range (M + 1)).erase k,
      Polynomial.C ((node k - node j)⁻¹) * (Polynomial.X - Polynomial.C (node j))
  let P : Polynomial ℝ :=
    (∑ k ∈ Finset.range (M + 1), Polynomial.C (node k ^ m) * L k) - Polynomial.X ^ m
  have hL_eval : ∀ k ∈ Finset.range (M + 1), ∀ i ∈ Finset.range (M + 1),
      (L k).eval (node i) = if i = k then 1 else 0 := by
    intro k _ i hi
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl]
      refine Finset.prod_eq_one fun j hj => ?_
      have hjk : i ≠ j := fun h => (Finset.mem_erase.mp hj).1 h.symm
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hnode_inj i j hjk))
    · rw [if_neg hik]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, hi⟩) ?_
      simp
  have hP_root : ∀ i ∈ Finset.range (M + 1), P.eval (node i) = 0 := by
    intro i hi
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_congr rfl fun k hk => by rw [hL_eval k hk i hi]]
    simp [hi]
  have hL_deg : ∀ k ∈ Finset.range (M + 1), (L k).degree ≤ (M : WithBot ℕ) := by
    intro k hk
    refine (Polynomial.degree_prod_le _ _).trans ?_
    have hcard : ((Finset.range (M + 1)).erase k).card = M := by
      rw [Finset.card_erase_of_mem hk, Finset.card_range]; omega
    calc ∑ j ∈ (Finset.range (M + 1)).erase k,
          (Polynomial.C (node k - node j)⁻¹ * (Polynomial.X - Polynomial.C (node j))).degree
        ≤ ∑ _j ∈ (Finset.range (M + 1)).erase k, (1 : WithBot ℕ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (Polynomial.degree_mul_le _ _).trans ?_
          have hc : (Polynomial.C (node k - node j)⁻¹).degree ≤ 0 := Polynomial.degree_C_le
          rw [Polynomial.degree_X_sub_C]
          simpa using add_le_add_left hc (1 : WithBot ℕ)
      _ = (M : WithBot ℕ) := by simp [hcard]
  have hP_deg : P.degree ≤ (M : WithBot ℕ) := by
    refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have hc : (Polynomial.C (node k ^ m)).degree ≤ 0 := Polynomial.degree_C_le
      simpa using add_le_add hc (hL_deg k hk)
    · rw [Polynomial.degree_X_pow]
      exact WithBot.coe_le_coe.mpr hm
  have hP_zero : P = 0 := by
    by_contra hne
    have hnd : P.natDegree ≤ M := Polynomial.natDegree_le_of_degree_le hP_deg
    let S : Finset ℝ := (Finset.range (M + 1)).image node
    have hScard : S.card = M + 1 := by
      rw [Finset.card_image_of_injOn (fun i _ j _ h => by
        by_contra hij; exact hnode_inj i j hij h), Finset.card_range]
    have hsub : S.val ⊆ P.roots := by
      rw [Multiset.subset_iff]
      intro r hr
      rcases Finset.mem_image.mp (Finset.mem_def.mpr hr) with ⟨i, hi, rfl⟩
      exact (Polynomial.mem_roots hne).mpr (hP_root i hi)
    have hle : S.card ≤ P.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
    have hlt := Polynomial.card_roots' P
    omega
  have hev1 : P.eval 1 = 0 := by rw [hP_zero, Polynomial.eval_zero]
  simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, sub_eq_zero] at hev1
  rw [← hev1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
  congr 1
  simp only [L, seeleyApprox, node, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [div_eq_mul_inv, mul_comm]
  congr 1 <;> ring

private lemma prod_one_add_le_exp {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∏ i ∈ s, (1 + g i) ≤ Real.exp (∑ i ∈ s, g i) := by
  calc ∏ i ∈ s, (1 + g i)
      ≤ ∏ i ∈ s, Real.exp (g i) :=
        Finset.prod_le_prod (fun i hi => by linarith [hg i hi])
          (fun i hi => by linarith [Real.add_one_le_exp (g i)])
    _ = Real.exp (∑ i ∈ s, g i) := (Real.exp_sum s g).symm

private lemma abs_prod_sub_one_le {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    |∏ i ∈ s, (1 + g i) - 1| ≤ (∑ i ∈ s, |g i|) * Real.exp (∑ i ∈ s, |g i|) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    have hdecomp : (1 + g a) * (∏ i ∈ s, (1 + g i)) - 1 =
        (1 + g a) * ((∏ i ∈ s, (1 + g i)) - 1) + g a := by ring
    rw [hdecomp]
    have h1 : |1 + g a| ≤ 1 + |g a| := by
      refine (abs_add_le 1 (g a)).trans ?_; simp
    have h2 : 1 + |g a| ≤ Real.exp |g a| := by linarith [Real.add_one_le_exp |g a|]
    have hsum_nn : 0 ≤ ∑ i ∈ s, |g i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hexp_ge : 1 ≤ Real.exp (|g a| + ∑ i ∈ s, |g i|) :=
      Real.one_le_exp (add_nonneg (abs_nonneg _) hsum_nn)
    calc |(1 + g a) * ((∏ i ∈ s, (1 + g i)) - 1) + g a|
        ≤ |1 + g a| * |(∏ i ∈ s, (1 + g i)) - 1| + |g a| :=
          (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ Real.exp |g a| * ((∑ i ∈ s, |g i|) * Real.exp (∑ i ∈ s, |g i|)) +
            |g a| * Real.exp (|g a| + ∑ i ∈ s, |g i|) := by
          refine add_le_add ?_ (le_mul_of_one_le_right (abs_nonneg _) hexp_ge)
          exact mul_le_mul (h1.trans h2) ih (abs_nonneg _) (Real.exp_nonneg _)
      _ = (|g a| + ∑ i ∈ s, |g i|) * Real.exp (|g a| + ∑ i ∈ s, |g i|) := by
          rw [Real.exp_add]; ring

private lemma seeleyApprox_bound {k M : ℕ} (hkM : k ≤ M) :
    |seeleyApprox k M| ≤ Real.exp 8 * (2 : ℝ) ^ (2 * (k : ℤ) - ((k * (k - 1) / 2 : ℕ) : ℤ)) := by
  unfold seeleyApprox
  rw [Finset.abs_prod]
  let S := (Finset.range (M + 1)).erase k
  let S₁ := S.filter (· < k)
  let S₂ := S.filter (k < ·)
  have hpart : S = S₁ ∪ S₂ := by
    ext j; simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_range]
    omega
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_left.mpr fun j h1 h2 => by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
  change ∏ j ∈ S, _ ≤ _
  rw [hpart, Finset.prod_union hdisj]
  have hP₁ : ∏ j ∈ S₁, |(1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)| ≤
      (2 : ℝ) ^ (2 * (k : ℤ) - ((k * (k - 1) / 2 : ℕ) : ℤ)) := by
    have hterm : ∀ j < k, |(1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)| ≤
        (2 : ℝ) ^ ((j : ℤ) + 2 - (k : ℤ)) := by
      intro j hjk
      have hj1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hnum : (1 : ℝ) + (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ j := by linarith
      have hk_split : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hj_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hden : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k - (2 : ℝ) ^ j := by linarith
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
      have habs : |(1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)| =
          (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ k - (2 : ℝ) ^ j) := by
        rw [abs_div, abs_of_pos (by positivity), ← neg_sub ((2 : ℝ) ^ k), abs_neg,
          abs_of_pos (by linarith)]
      rw [habs]
      calc (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ k - (2 : ℝ) ^ j)
          ≤ (2 * (2 : ℝ) ^ j) / (2 : ℝ) ^ (k - 1) := by
            exact div_le_div₀ (by positivity) hnum hden_pos hden
        _ = (2 : ℝ) ^ ((j : ℤ) + 2 - (k : ℤ)) := by
            rw [zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]
            have : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := hk_split
            rw [this]; norm_num; field_simp; ring
    have hS₁_eq : S₁ = Finset.range k := by
      ext j; simp only [S₁, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; omega
    rw [hS₁_eq]
    calc ∏ j ∈ Finset.range k, |(1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)|
        ≤ ∏ j ∈ Finset.range k, (2 : ℝ) ^ ((j : ℤ) + 2 - (k : ℤ)) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _)
            (fun j hj => hterm j (Finset.mem_range.mp hj))
      _ = (2 : ℝ) ^ (∑ j ∈ Finset.range k, ((j : ℤ) + 2 - (k : ℤ))) := by
          have hgen : ∀ s : Finset ℕ, ∀ f : ℕ → ℤ,
              ∏ j ∈ s, (2 : ℝ) ^ (f j) = (2 : ℝ) ^ (∑ j ∈ s, f j) := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s has ihs =>
              rw [Finset.prod_insert has, Finset.sum_insert has, ihs,
                zpow_add₀ (by norm_num)]
          exact hgen _ _
      _ ≤ (2 : ℝ) ^ (2 * (k : ℤ) - ((k * (k - 1) / 2 : ℕ) : ℤ)) := by
          refine zpow_le_zpow_right₀ (by norm_num) ?_
          have hsum_nat : 2 * (∑ j ∈ Finset.range k, j) = k * (k - 1) := by
            rw [Finset.sum_range_id, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
          have hdiv : (∑ j ∈ Finset.range k, j) = k * (k - 1) / 2 := by omega
          have hsum_int : ∑ j ∈ Finset.range k, ((j : ℤ) + 2 - (k : ℤ)) =
              ((∑ j ∈ Finset.range k, j : ℕ) : ℤ) + 2 * (k : ℤ) - (k : ℤ) * (k : ℤ) := by
            simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
          rw [hsum_int, hdiv]
          have h2d : 2 * ((k * (k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
            cases k with
            | zero => simp
            | succ n =>
              have : 2 * ((n + 1) * n / 2) = (n + 1) * n :=
                Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd
              have hz : (2 : ℤ) * (((n + 1) * n / 2 : ℕ) : ℤ) =
                  ((n + 1 : ℕ) : ℤ) * (n : ℤ) := by exact_mod_cast this
              simp only [Nat.add_sub_cancel] at hz ⊢
              push_cast at hz ⊢; linarith
          have hk_nn : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
          nlinarith
  have hP₂ : ∏ j ∈ S₂, |(1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)| ≤ Real.exp 8 := by
    have hterm : ∀ j ∈ S₂, |(1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)| ≤
        1 + 4 * ((1 / 2 : ℝ) ^ (j - k - 1)) := by
      intro j hj
      have hkj : k < j := (Finset.mem_filter.mp hj).2
      have hgt : (2 : ℝ) ^ k < (2 : ℝ) ^ j := pow_lt_pow_right₀ (by norm_num) hkj
      rw [abs_of_pos (div_pos (by positivity) (by linarith))]
      have hdiff : (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k) =
          1 + (1 + (2 : ℝ) ^ k) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k) := by
        have : (2 : ℝ) ^ j - (2 : ℝ) ^ k ≠ 0 := by linarith
        field_simp; ring
      rw [hdiff]
      have hk1 : (1 : ℝ) + (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ k := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith
      have hj_split : (2 : ℝ) ^ j = (2 : ℝ) ^ k * 2 * (2 : ℝ) ^ (j - k - 1) := by
        rw [show (2 : ℝ) ^ k * 2 * (2 : ℝ) ^ (j - k - 1) =
          (2 : ℝ) ^ (k + 1 + (j - k - 1)) by rw [pow_add, pow_add, pow_one]]
        congr 1; omega
      have hden : (2 : ℝ) ^ k * (2 : ℝ) ^ (j - k - 1) ≤ (2 : ℝ) ^ j - (2 : ℝ) ^ k := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - k - 1) := one_le_pow₀ (by norm_num)
        have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        rw [hj_split]; nlinarith
      have hfrac : (1 + (2 : ℝ) ^ k) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k) ≤
          4 * (1 / 2 : ℝ) ^ (j - k - 1) := by
        calc (1 + (2 : ℝ) ^ k) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)
            ≤ (2 * (2 : ℝ) ^ k) / ((2 : ℝ) ^ k * (2 : ℝ) ^ (j - k - 1)) :=
              div_le_div₀ (by positivity) hk1 (by positivity) hden
          _ = 2 * (1 / 2 : ℝ) ^ (j - k - 1) := by
              rw [one_div, inv_pow]; field_simp
          _ ≤ 4 * (1 / 2 : ℝ) ^ (j - k - 1) := by
              have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j - k - 1) := by positivity
              linarith
      linarith
    calc ∏ j ∈ S₂, |(1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)|
        ≤ ∏ j ∈ S₂, (1 + 4 * (1 / 2 : ℝ) ^ (j - k - 1)) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) hterm
      _ ≤ Real.exp (∑ j ∈ S₂, 4 * (1 / 2 : ℝ) ^ (j - k - 1)) :=
          prod_one_add_le_exp _ _ (fun _ _ => by positivity)
      _ ≤ Real.exp 8 := by
          apply Real.exp_le_exp.mpr
          rw [← Finset.mul_sum]
          have hsum_le : ∑ j ∈ S₂, (1 / 2 : ℝ) ^ (j - k - 1) ≤ 2 := by
            have hinj : ∑ j ∈ S₂, (1 / 2 : ℝ) ^ (j - k - 1) ≤
                ∑ l ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ l := by
              have hmap : S₂.image (fun j => j - k - 1) ⊆ Finset.range (M + 1) := by
                intro l hl
                rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
                have hjM : j < M + 1 :=
                  Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).2
                exact Finset.mem_range.mpr (by omega)
              have hinj_on : Set.InjOn (fun j => j - k - 1) S₂ := by
                intro j₁ h₁ j₂ h₂ heq
                have := (Finset.mem_filter.mp h₁).2
                have := (Finset.mem_filter.mp h₂).2
                dsimp at heq; omega
              rw [← Finset.sum_image hinj_on]
              exact Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
            refine hinj.trans ?_
            rw [geom_sum_eq (by norm_num)]
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
            have heq : ((1 / 2 : ℝ) ^ (M + 1) - 1) / ((1 / 2 : ℝ) - 1) =
                2 - 2 * (1 / 2 : ℝ) ^ (M + 1) := by ring
            linarith
          linarith
  rw [mul_comm (Real.exp 8)]
  exact mul_le_mul hP₁ hP₂ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)

private lemma exists_seeley_weights :
    ∃ a : ℕ → ℝ,
      (∀ m : ℕ, Summable (fun k : ℕ => |a k| * ((2 : ℝ) ^ k) ^ m)) ∧
      (∀ m : ℕ, ∑' k : ℕ, a k * (-(2 : ℝ) ^ k) ^ m = 1) := by
  -- Upper bound valid for `k ≤ M + 1`
  have hbound : ∀ k : ℕ, ∃ B : ℝ, ∀ M : ℕ, k ≤ M → |seeleyApprox k M| ≤ B := fun k =>
    ⟨Real.exp 8 * (2 : ℝ) ^ (2 * (k : ℤ) - ((k * (k - 1) / 2 : ℕ) : ℤ)),
     fun _ hM => seeleyApprox_bound hM⟩
  have hconv : ∀ k : ℕ, ∃ L : ℝ,
      Filter.Tendsto (fun M => seeleyApprox k M) Filter.atTop (nhds L) := by
    intro k
    refine CompleteSpace.complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    rcases hbound k with ⟨Bk, hBk⟩
    have hBk_pos : 0 < Bk + 1 := by
      have := (abs_nonneg (seeleyApprox k k)).trans (hBk k le_rfl); linarith
    -- Choose `N₀ ≥ k + 1` so `4 * (1 + 2^k) * 2^{-N₀} * exp(4 * (1 + 2^k)) < ε / (Bk + 1)`
    let Ck : ℝ := 4 * (1 + (2 : ℝ) ^ k)
    have hCk_pos : 0 < Ck := by positivity
    have htend : Filter.Tendsto (fun N : ℕ =>
        (Bk + 1) * (Ck * (1 / 2 : ℝ) ^ N * Real.exp Ck)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h0.const_mul Ck |>.mul_const (Real.exp Ck)).const_mul (Bk + 1)
    rcases (Metric.tendsto_atTop.mp htend ε hε) with ⟨N₁, hN₁⟩
    refine ⟨max (k + 1) N₁, fun M₁ hM₁ M₂ hM₂ => ?_⟩
    have hdist : ∀ a b : ℕ, max (k + 1) N₁ ≤ a → a ≤ b →
        |seeleyApprox k b - seeleyApprox k a| < ε := by
      intro a b ha hab
      have hka : k < a := by omega
      have hsplit : (Finset.range (b + 1)).erase k =
          ((Finset.range (a + 1)).erase k) ∪ Finset.Ico (a + 1) (b + 1) := by
        ext j; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj : Disjoint ((Finset.range (a + 1)).erase k) (Finset.Ico (a + 1) (b + 1)) :=
        Finset.disjoint_left.mpr fun j h1 h2 => by
          have := Finset.mem_range.mp (Finset.mem_erase.mp h1).2
          have := (Finset.mem_Ico.mp h2).1; omega
      have hprod_eq : seeleyApprox k b = seeleyApprox k a *
          ∏ j ∈ Finset.Ico (a + 1) (b + 1),
            (1 + (1 + (2 : ℝ) ^ k) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)) := by
        unfold seeleyApprox
        rw [hsplit, Finset.prod_union hdisj]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hkj : k < j := by have := (Finset.mem_Ico.mp hj).1; omega
        have hgt : (2 : ℝ) ^ k < (2 : ℝ) ^ j := pow_lt_pow_right₀ (by norm_num) hkj
        have : (2 : ℝ) ^ j - (2 : ℝ) ^ k ≠ 0 := by linarith
        field_simp; ring
      let g : ℕ → ℝ := fun j => (1 + (2 : ℝ) ^ k) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)
      have hsum_g : ∑ j ∈ Finset.Ico (a + 1) (b + 1), |g j| ≤ Ck * (1 / 2 : ℝ) ^ a := by
        have hterm : ∀ j ∈ Finset.Ico (a + 1) (b + 1),
            |g j| ≤ (2 * (1 + (2 : ℝ) ^ k)) * (1 / 2 : ℝ) ^ j := by
          intro j hj
          have hkj : k + 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
          have h1 : (2 : ℝ) ^ k ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ j := by
            have : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hkj
            rw [pow_succ] at this; linarith
          have hden : (1 / 2 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ j - (2 : ℝ) ^ k := by linarith
          have hj_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          rw [abs_of_pos (div_pos (by positivity) (by linarith))]
          calc (1 + (2 : ℝ) ^ k) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)
              ≤ (1 + (2 : ℝ) ^ k) / ((1 / 2 : ℝ) * (2 : ℝ) ^ j) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            _ = (2 * (1 + (2 : ℝ) ^ k)) * (1 / 2 : ℝ) ^ j := by
                rw [one_div, inv_pow]; field_simp
        calc ∑ j ∈ Finset.Ico (a + 1) (b + 1), |g j|
            ≤ ∑ j ∈ Finset.Ico (a + 1) (b + 1), (2 * (1 + (2 : ℝ) ^ k)) * (1 / 2 : ℝ) ^ j :=
              Finset.sum_le_sum hterm
          _ = (2 * (1 + (2 : ℝ) ^ k)) * ((1 / 2 : ℝ) ^ (a + 1) *
                ∑ l ∈ Finset.range (b - a), (1 / 2 : ℝ) ^ l) := by
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun j _ => j - (a + 1))
                (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
                (fun j₁ h₁ j₂ h₂ h => by
                  have := (Finset.mem_Ico.mp h₁).1; have := (Finset.mem_Ico.mp h₂).1; omega)
                (fun l hl => ⟨a + 1 + l, Finset.mem_Ico.mpr
                  ⟨by omega, by have := Finset.mem_range.mp hl; omega⟩, by omega⟩)
                (fun j hj => by
                  rw [← pow_add, show a + 1 + (j - (a + 1)) = j by
                    have := (Finset.mem_Ico.mp hj).1; omega])
          _ ≤ (2 * (1 + (2 : ℝ) ^ k)) * ((1 / 2 : ℝ) ^ (a + 1) * 2) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
                (by positivity)
              rw [geom_sum_eq (by norm_num)]
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (b - a) := by positivity
              have heq : ((1 / 2 : ℝ) ^ (b - a) - 1) / ((1 / 2 : ℝ) - 1) =
                  2 - 2 * (1 / 2 : ℝ) ^ (b - a) := by ring
              linarith
          _ ≤ Ck * (1 / 2 : ℝ) ^ a := by
              have hnn : (0 : ℝ) ≤ (1 + (2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ a := by positivity
              dsimp [Ck]; rw [pow_succ]; linarith
      have hsum_le_Ck : ∑ j ∈ Finset.Ico (a + 1) (b + 1), |g j| ≤ Ck :=
        hsum_g.trans (mul_le_of_le_one_right hCk_pos.le (pow_le_one₀ (by norm_num) (by norm_num)))
      have htail := abs_prod_sub_one_le (Finset.Ico (a + 1) (b + 1)) g
      have hdiff_eq : seeleyApprox k b - seeleyApprox k a =
          seeleyApprox k a * (∏ j ∈ Finset.Ico (a + 1) (b + 1), (1 + g j) - 1) := by
        rw [hprod_eq]; ring
      rw [hdiff_eq, abs_mul]
      have haB : |seeleyApprox k a| ≤ Bk + 1 := by linarith [hBk a (by omega)]
      have hN := hN₁ a (by omega)
      simp only [Real.dist_eq, sub_zero, abs_of_pos
        (show 0 < (Bk + 1) * (Ck * (1 / 2 : ℝ) ^ a * Real.exp Ck) by positivity)] at hN
      calc |seeleyApprox k a| * |∏ j ∈ Finset.Ico (a + 1) (b + 1), (1 + g j) - 1|
          ≤ (Bk + 1) * (Ck * (1 / 2 : ℝ) ^ a * Real.exp Ck) := by
            refine mul_le_mul haB (htail.trans ?_) (abs_nonneg _) hBk_pos.le
            exact mul_le_mul hsum_g (Real.exp_le_exp.mpr hsum_le_Ck)
              (Real.exp_nonneg _) (by positivity)
        _ < ε := hN
    rw [Real.dist_eq]
    rcases le_total M₁ M₂ with hle | hle
    · rw [abs_sub_comm]; exact hdist M₁ M₂ hM₁ hle
    · exact hdist M₂ M₁ hM₂ hle
  choose a ha using hconv
  let dom : ℕ → ℕ → ℝ := fun m k =>
    Real.exp 8 * (2 : ℝ) ^ ((m + 2 : ℤ) * (k : ℤ) - ((k * (k - 1) / 2 : ℕ) : ℤ))
  have hdom_le : ∀ m k M : ℕ, k ≤ M → |seeleyApprox k M| * ((2 : ℝ) ^ k) ^ m ≤ dom m k := by
    intro m k M hkM
    calc |seeleyApprox k M| * ((2 : ℝ) ^ k) ^ m
        ≤ (Real.exp 8 * (2 : ℝ) ^ (2 * (k : ℤ) - ((k * (k - 1) / 2 : ℕ) : ℤ))) *
            (2 : ℝ) ^ ((m : ℤ) * (k : ℤ)) := by
          have h1 : |seeleyApprox k M| * ((2 : ℝ) ^ k) ^ m ≤
              (Real.exp 8 * (2 : ℝ) ^ (2 * (k : ℤ) - ((k * (k - 1) / 2 : ℕ) : ℤ))) *
                ((2 : ℝ) ^ k) ^ m :=
            mul_le_mul_of_nonneg_right (seeleyApprox_bound hkM) (by positivity)
          have h2 : ((2 : ℝ) ^ k) ^ m = (2 : ℝ) ^ ((m : ℤ) * (k : ℤ)) := by
            rw [← pow_mul, mul_comm k m, ← zpow_natCast, Nat.cast_mul]
          rwa [← h2]
      _ = dom m k := by
          dsimp [dom]; rw [mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  have hdom_sum : ∀ m : ℕ, Summable (dom m) := by
    intro m
    let K : ℕ := 2 * m + 8
    refine (summable_nat_add_iff K).mp ?_
    refine Summable.of_nonneg_of_le (fun _ => by dsimp [dom]; positivity)
      (f := fun j : ℕ => Real.exp 8 * (1 / 2 : ℝ) ^ j) (fun j => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    dsimp [dom]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    set k := j + K
    have hk_ge : 2 * m + 8 ≤ k := by omega
    set d : ℕ := k * (k - 1) / 2
    have h2 : 2 * d = k * (k - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have hz : (2 : ℤ) * (d : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
      have hpos_k : 1 ≤ k := by omega
      have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hpos_k
      have h2z : (2 : ℤ) * (d : ℤ) = (k : ℤ) * ((k - 1 : ℕ) : ℤ) := by exact_mod_cast h2
      rwa [hcast] at h2z
    have hjk : (j : ℤ) ≤ (k : ℤ) := by omega
    have hk_z : (2 * (m : ℤ) + 8) ≤ (k : ℤ) := by exact_mod_cast hk_ge
    change ((m : ℤ) + 2) * (k : ℤ) - (d : ℤ) ≤ -(j : ℤ)
    nlinarith
  have ha_le : ∀ m k : ℕ, |a k| * ((2 : ℝ) ^ k) ^ m ≤ dom m k := by
    intro m k
    refine le_of_tendsto ((ha k).abs.mul_const (((2 : ℝ) ^ k) ^ m)) ?_
    filter_upwards [Filter.eventually_ge_atTop k] with M hM
    exact hdom_le m k M hM
  refine ⟨a, fun m => Summable.of_nonneg_of_le (fun _ => by positivity) (ha_le m) (hdom_sum m),
    fun m => ?_⟩
  let seq : ℕ → ℕ → ℝ := fun M k =>
    if k ≤ M then seeleyApprox k M * (-(2 : ℝ) ^ k) ^ m else 0
  have hlim : Filter.Tendsto (fun M => ∑' k : ℕ, seq M k) Filter.atTop
      (nhds (∑' k : ℕ, a k * (-(2 : ℝ) ^ k) ^ m)) := by
    refine tendsto_tsum_of_dominated_convergence (hdom_sum m) (fun k => ?_) ?_
    · refine ((ha k).mul_const _).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop k] with M hM
      simp [seq, hM]
    · filter_upwards with M k
      dsimp [seq]
      split_ifs with hkM
      · simp only [abs_mul, abs_pow, abs_neg,
          abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ k by positivity)]
        exact hdom_le m k M hkM
      · simp only [abs_zero]; dsimp [dom]; positivity
  have hseq_eq : ∀ᶠ M in Filter.atTop, ∑' k : ℕ, seq M k = 1 := by
    filter_upwards [Filter.eventually_ge_atTop m] with M hM
    rw [tsum_eq_sum (s := Finset.range (M + 1)) fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk
      simp [seq, show ¬ k ≤ M by omega]]
    refine (Finset.sum_congr rfl fun k hk => ?_).trans (seeleyApprox_lagrange hM)
    simp [seq, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
  exact tendsto_nhds_unique (hlim.congr' hseq_eq) tendsto_const_nhds

private noncomputable def seeleyWeight : ℕ → ℝ := exists_seeley_weights.choose

private lemma seeleyWeight_summable (m : ℕ) :
    Summable (fun k : ℕ => |seeleyWeight k| * ((2 : ℝ) ^ k) ^ m) :=
  exists_seeley_weights.choose_spec.1 m

private lemma seeleyWeight_moment (m : ℕ) :
    ∑' k : ℕ, seeleyWeight k * (-(2 : ℝ) ^ k) ^ m = 1 :=
  exists_seeley_weights.choose_spec.2 m

/-! Smooth cutoff `φ : ℝ → ℝ` with `φ = 1` on `[-1/2, 1/2]` and `φ = 0` outside `(-1, 1)` -/

private noncomputable def seeleyBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def seeleyCutoff (s : ℝ) : ℝ := seeleyBump s

private lemma seeleyCutoff_contDiff : ContDiff ℝ ∞ seeleyCutoff :=
  seeleyBump.contDiff

private lemma seeleyCutoff_one {s : ℝ} (hs : |s| ≤ 1 / 2) : seeleyCutoff s = 1 :=
  seeleyBump.one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, seeleyBump]; linarith)

private lemma seeleyCutoff_zero {s : ℝ} (hs : 1 ≤ |s|) : seeleyCutoff s = 0 :=
  seeleyBump.zero_of_le_dist (by
    simp only [Real.dist_eq, sub_zero, seeleyBump]; linarith)

private lemma seeleyCutoff_iterDeriv_zero_of_gt_one (j : ℕ) {s : ℝ} (hs : 1 < |s|) :
    iteratedDeriv j seeleyCutoff s = 0 := by
  have hev : seeleyCutoff =ᶠ[nhds s] (fun _ => (0 : ℝ)) := by
    filter_upwards [Metric.ball_mem_nhds s (show 0 < |s| - 1 by linarith)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at ht
    exact seeleyCutoff_zero (by linarith [abs_sub_abs_le_abs_sub s t])
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
  split_ifs <;> rfl

private lemma seeleyCutoff_iterDeriv_bound (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, |iteratedDeriv j seeleyCutoff s| ≤ B := by
  have hcd : Continuous (iteratedDeriv j seeleyCutoff) :=
    seeleyCutoff_contDiff.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)
  rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-2 : ℝ) 2) hcd.continuousOn
    with ⟨B, hB⟩
  refine ⟨max B 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : |s| ≤ 2
  · have hmem : s ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp hs
    have hBs : |iteratedDeriv j seeleyCutoff s| ≤ B := by
      simpa [Real.norm_eq_abs] using hB s hmem
    exact hBs.trans (le_max_left _ _)
  · rw [seeleyCutoff_iterDeriv_zero_of_gt_one j (by linarith [lt_of_not_ge hs]), abs_zero]
    exact le_max_right _ _

private lemma seeleyCutoff_iterDeriv_zero_near {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : |s| < 1 / 2) :
    iteratedDeriv j seeleyCutoff s = 0 := by
  have hone : seeleyCutoff =ᶠ[nhds s] (fun _ => (1 : ℝ)) := by
    filter_upwards [Metric.ball_mem_nhds s (show 0 < 1 / 2 - |s| by linarith)] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have h1 : |t| ≤ 1 / 2 := by
      have := abs_sub_abs_le_abs_sub t s; linarith
    exact seeleyCutoff_one h1
  rw [hone.iteratedDeriv_eq, iteratedDeriv_const, if_neg (by omega)]

/-! Coordinate coordinate derivatives and Seeley's half-space extension on `EuclideanSpace ℝ (Fin n)` -/

private noncomputable def stdVec (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

private lemma stdVec_apply (n : ℕ) (i j : Fin n) :
    stdVec n i j = if j = i then (1 : ℝ) else 0 := by
  simp [stdVec, EuclideanSpace.single, PiLp.single_apply]

private lemma stdVec_norm (n : ℕ) (i : Fin n) : ‖stdVec n i‖ = 1 := by
  simp [stdVec]

private def halfSpace (n : ℕ) [NeZero n] : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | 0 ≤ u 0}

private lemma halfSpace_nhds {n : ℕ} [NeZero n] {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < w 0) :
    halfSpace n ∈ nhds w := by
  refine Filter.mem_of_superset
    ((isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).mem_nhds hw) ?_
  intro z hz
  change 0 ≤ z 0
  exact le_of_lt hz

private lemma halfSpace_eq_range (n : ℕ) [NeZero n] :
    Set.range (boundaryModel n) = halfSpace n := by
  ext u
  simp only [boundaryModel, modelWithCornersEuclideanHalfSpace, halfSpace, Set.mem_range]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hu => ⟨⟨u, hu⟩, rfl⟩⟩

private noncomputable def reflCoord (n : ℕ) [NeZero n] (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  u - ((1 + (2 : ℝ) ^ k) * u 0) • stdVec n 0

private lemma reflCoord_apply (n : ℕ) [NeZero n] (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    reflCoord n k u i = if i = 0 then -((2 : ℝ) ^ k) * u 0 else u i := by
  simp only [reflCoord, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, stdVec_apply]
  split_ifs with h
  · subst h; ring
  · ring

private noncomputable def partDeriv {n : ℕ} (i : Fin n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun t : ℝ => g (u + t • stdVec n i)) 0

private noncomputable def partDerivHalf {n : ℕ} [NeZero n] (i : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if i = 0 then derivWithin (fun t : ℝ => f (u + t • stdVec n 0)) (Set.Ici 0) 0
  else deriv (fun t : ℝ => f (u + t • stdVec n i)) 0

private noncomputable def iterPartHalf {n : ℕ} [NeZero n] :
    List (Fin n) → (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ
  | [], f => f
  | i :: L, f => partDerivHalf i (iterPartHalf L f)

private lemma iterPartHalf_contDiffOn {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U ∩ halfSpace n)) :
    ∀ L : List (Fin n),
      ContDiffOn ℝ ∞ (iterPartHalf L f) (U ∩ halfSpace n) ∧
      (∀ u ∈ U ∩ halfSpace n, ∀ i : Fin n,
        partDerivHalf i (iterPartHalf L f) u =
          fderivWithin ℝ (iterPartHalf L f) (U ∩ halfSpace n) u (stdVec n i)) := by
  have huniq : UniqueDiffOn ℝ (U ∩ halfSpace n) := by
    rw [Set.inter_comm, ← halfSpace_eq_range]
    exact (boundaryModel n).uniqueDiffOn.inter hU
  have hstep : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ g (U ∩ halfSpace n) →
      ∀ i : Fin n,
        (∀ u ∈ U ∩ halfSpace n,
          partDerivHalf i g u = fderivWithin ℝ g (U ∩ halfSpace n) u (stdVec n i)) ∧
        ContDiffOn ℝ ∞ (partDerivHalf i g) (U ∩ halfSpace n) := by
    intro g hg i
    have heq : ∀ u ∈ U ∩ halfSpace n,
        partDerivHalf i g u = fderivWithin ℝ g (U ∩ halfSpace n) u (stdVec n i) := by
      intro u hu
      have hfd : HasFDerivWithinAt g (fderivWithin ℝ g (U ∩ halfSpace n) u)
          (U ∩ halfSpace n) u :=
        (hg.differentiableOn (by simp) u hu).hasFDerivWithinAt
      have hline : HasDerivAt (fun t : ℝ => u + t • stdVec n i) (stdVec n i) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (stdVec n i) |>.const_add u
      unfold partDerivHalf
      by_cases hi : i = 0
      · subst hi
        rw [if_pos rfl]
        rcases Metric.isOpen_iff.mp hU u hu.1 with ⟨δ, hδ, hball⟩
        have hnorm0 : ‖stdVec n (0 : Fin n)‖ = 1 := by simp [stdVec]
        have hmaps : Set.MapsTo (fun t : ℝ => u + t • stdVec n 0)
            (Set.Ico 0 δ) (U ∩ halfSpace n) := by
          intro t ht
          refine ⟨hball ?_, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm0,
              mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
            exact ht.2
          · change 0 ≤ (u + t • stdVec n 0) 0
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdVec_apply, if_true, mul_one]
            have hu0 : 0 ≤ u 0 := hu.2
            linarith [hu0, ht.1]
        have hfd0 : HasFDerivWithinAt g (fderivWithin ℝ g (U ∩ halfSpace n) u)
            (U ∩ halfSpace n) (u + (0 : ℝ) • stdVec n 0) := by simpa using hfd
        have hline0 : HasDerivWithinAt (fun t : ℝ => u + t • stdVec n 0)
            (stdVec n 0) (Set.Ico 0 δ) 0 := by simpa using hline.hasDerivWithinAt
        have hcomp : HasDerivWithinAt (fun t : ℝ => g (u + t • stdVec n 0))
            (fderivWithin ℝ g (U ∩ halfSpace n) u (stdVec n 0)) (Set.Ico 0 δ) 0 :=
          HasFDerivWithinAt.comp_hasDerivWithinAt (x := (0 : ℝ)) hfd0 hline0 hmaps
        have hnhds : (Set.Ico (0 : ℝ) δ : Set ℝ) =ᶠ[nhds 0] Set.Ici 0 := by
          filter_upwards [Iio_mem_nhds hδ] with t ht
          exact propext ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
        exact (hcomp.congr_set hnhds).derivWithin (uniqueDiffWithinAt_Ici 0)
      · rw [if_neg hi]
        rcases Metric.isOpen_iff.mp hU u hu.1 with ⟨δ, hδ, hball⟩
        have hnormi : ‖stdVec n i‖ = 1 := stdVec_norm n i
        have hmaps : Set.MapsTo (fun t : ℝ => u + t • stdVec n i)
            (Metric.ball 0 δ) (U ∩ halfSpace n) := by
          intro t ht
          refine ⟨hball ?_, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hnormi,
              mul_one]
            simpa [Metric.mem_ball, dist_zero_right] using ht
          · change 0 ≤ (u + t • stdVec n i) 0
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdVec_apply,
              if_neg (Ne.symm hi), mul_zero, add_zero]
            exact hu.2
        have hfd0 : HasFDerivWithinAt g (fderivWithin ℝ g (U ∩ halfSpace n) u)
            (U ∩ halfSpace n) (u + (0 : ℝ) • stdVec n i) := by simpa using hfd
        have hlinei : HasDerivWithinAt (fun t : ℝ => u + t • stdVec n i)
            (stdVec n i) (Metric.ball 0 δ) 0 := by simpa using hline.hasDerivWithinAt
        have hcomp : HasDerivWithinAt (fun t : ℝ => g (u + t • stdVec n i))
            (fderivWithin ℝ g (U ∩ halfSpace n) u (stdVec n i)) (Metric.ball 0 δ) 0 :=
          HasFDerivWithinAt.comp_hasDerivWithinAt (x := (0 : ℝ)) hfd0 hlinei hmaps
        exact (hcomp.hasDerivAt (Metric.ball_mem_nhds 0 hδ)).deriv
    refine ⟨heq, ?_⟩
    have hfd_smooth : ContDiffOn ℝ ∞ (fderivWithin ℝ g (U ∩ halfSpace n)) (U ∩ halfSpace n) :=
      hg.fderivWithin huniq (by simp)
    exact (hfd_smooth.clm_apply contDiffOn_const).congr heq
  intro L
  induction L with
  | nil => exact ⟨hf, fun u hu i => (hstep f hf i).1 u hu⟩
  | cons i L ih =>
    have hcd := (hstep _ ih.1 i).2
    exact ⟨hcd, fun u hu j => (hstep _ hcd j).1 u hu⟩

private lemma hasDerivAt_of_continuous_and_tendsto {h h' : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn h (Set.Ioo (-δ) δ))
    (hdiff : ∀ t ∈ Set.Ioo (-δ) δ, t ≠ 0 → HasDerivAt h (h' t) t)
    (hlim : Filter.Tendsto h' (nhds 0) (nhds (h' 0))) :
    HasDerivAt h (h' 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
  rcases Metric.tendsto_nhds_nhds.mp hlim ε hε with ⟨η, hη, hclose⟩
  refine ⟨min δ η, lt_min hδ hη, fun t ht hlt => ?_⟩
  have hne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  rw [Real.dist_eq, sub_zero] at hlt
  have htd : |t| < δ := hlt.trans_le (min_le_left _ _)
  have hte : |t| < η := hlt.trans_le (min_le_right _ _)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hab : Set.Icc t 0 ⊆ Set.Ioo (-δ) δ := fun s hs =>
      ⟨by linarith [abs_lt.mp htd, hs.1], by linarith [hs.2]⟩
    rcases exists_hasDerivAt_eq_slope h h' hneg (hcont.mono hab)
      (fun s hs => hdiff s (hab ⟨hs.1.le, hs.2.le⟩) hs.2.ne) with ⟨c, hc, hslope⟩
    have hc_close : dist c 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have := abs_lt.mp hte; constructor <;> linarith [hc.1, hc.2]
    have hsc : slope h 0 t = h' c := by
      rw [slope_comm, slope_def_field, hslope]
    rw [hsc]; exact hclose hc_close
  · have hab : Set.Icc 0 t ⊆ Set.Ioo (-δ) δ := fun s hs =>
      ⟨by linarith [hs.1], by linarith [abs_lt.mp htd, hs.2]⟩
    rcases exists_hasDerivAt_eq_slope h h' hpos (hcont.mono hab)
      (fun s hs => hdiff s (hab ⟨hs.1.le, hs.2.le⟩) hs.1.ne') with ⟨c, hc, hslope⟩
    have hc_close : dist c 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have := abs_lt.mp hte; constructor <;> linarith [hc.1, hc.2]
    have hsc : slope h 0 t = h' c := by rw [slope_def_field, hslope]
    rw [hsc]; exact hclose hc_close

private lemma contDiffOn_of_all_partDeriv {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (D : List (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hcont : ∀ L, ContinuousOn (D L) U)
    (hderiv : ∀ L, ∀ u ∈ U, ∀ i : Fin n,
      HasDerivAt (fun t : ℝ => D L (u + t • stdVec n i)) (D (i :: L) u) 0) :
    ContDiffOn ℝ ∞ (D []) U := by
  -- Every `D L` has continuous Fréchet derivative `∑ i, D (i :: L) u • proj_i` on `U`!
  have hfderiv : ∀ L, ∀ u ∈ U,
      HasFDerivAt (D L)
        (∑ i : Fin n, (D (i :: L) u) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
        u := by
    intro L u hu
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let ε : ℝ := c / ((n : ℝ) + 1)
    have hε : 0 < ε := div_pos hc hnpos
    rcases Metric.isOpen_iff.mp hU u hu with ⟨δ₀, hδ₀, hball₀⟩
    have hclose_all : ∀ i : Fin n, ∃ δ > 0, ∀ w, ‖w - u‖ < δ →
        |D (i :: L) w - D (i :: L) u| < ε := by
      intro i
      have hci := (hcont (i :: L) u hu).continuousAt (hU.mem_nhds hu)
      rcases Metric.continuousAt_iff.mp hci ε hε with ⟨δ, hδ, h⟩
      exact ⟨δ, hδ, fun w hw => by simpa [Real.dist_eq] using h (by rwa [dist_eq_norm])⟩
    choose δi hδi hclose using hclose_all
    let Sopt : Finset (Option (Fin n)) := Finset.univ
    let δ : ℝ := Sopt.inf' ⟨none, Finset.mem_univ _⟩ (Option.rec δ₀ δi)
    have hδ_pos : 0 < δ := by
      refine (Finset.lt_inf'_iff _).mpr fun o _ => ?_
      cases o with
      | none => exact hδ₀
      | some i => exact hδi i
    have hδ_le0 : δ ≤ δ₀ := Sopt.inf'_le (f := Option.rec δ₀ δi) (Finset.mem_univ none)
    have hδ_lei : ∀ i, δ ≤ δi i := fun i =>
      Sopt.inf'_le (f := Option.rec δ₀ δi) (Finset.mem_univ (some i))
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ_pos] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    -- Telescoping along coordinates `0, 1, ..., n - 1`
    let path : ℕ → EuclideanSpace ℝ (Fin n) := fun m =>
      u + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), (h i) • stdVec n i
    have hpath_norm : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin n,
        i.val = m → ‖(path m + (t * h i) • stdVec n i) - u‖ ≤ ‖h‖ := by
      intro m t ht i him
      have hvec : (path m + (t * h i) • stdVec n i) - u =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), (h j) • stdVec n j) +
            (t * h i) • stdVec n i := by dsimp [path]; abel
      rw [hvec, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
      simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        stdVec_apply, mul_ite, mul_one, mul_zero,
        Real.norm_eq_abs, sq_abs]
      by_cases hkm : k.val < m
      · have hki : k ≠ i := fun he => by subst he; omega
        rw [Finset.sum_eq_single k (fun j _ hjk => if_neg hjk.symm)
          (fun hnot => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkm⟩) hnot),
          if_pos rfl, if_neg hki, add_zero]
      · rw [Finset.sum_eq_zero fun j hj => if_neg fun he => by
          subst he; exact hkm (Finset.mem_filter.mp hj).2, zero_add]
        by_cases hki : k = i
        · subst hki; rw [if_pos rfl, mul_pow]
          have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          nlinarith [sq_nonneg (h k)]
        · rw [if_neg hki]; simpa using sq_nonneg (h k)
    have hpath0 : path 0 = u := by simp [path]
    have hpathn : path n = u + h := by
      ext k
      simp only [path, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, stdVec_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single k (fun j _ hjk => if_neg hjk.symm)
        (fun hnot => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, k.isLt⟩) hnot),
        if_pos rfl]
    have hstep_bound : ∀ i : Fin n,
        |D L (path (i.val + 1)) - D L (path i.val) - D (i :: L) u * h i| ≤ ε * ‖h‖ := by
      intro i
      have hnext : path (i.val + 1) = path i.val + (h i) • stdVec n i := by
        dsimp [path]
        have hf_eq : Finset.univ.filter (fun j : Fin n => j.val < i.val + 1) =
            insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun hlt => if hji : j = i then Or.inl hji
                   else Or.inr (lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Fin.val_ne_of_ne hji)),
                 fun h => h.elim (fun e => by subst e; omega) (fun hlt => by omega)⟩
        have hnot : i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by simp
        rw [hf_eq, Finset.sum_insert hnot]; abel
      rw [hnext]
      by_cases hhi : h i = 0
      · simp [hhi]; positivity
      · let g : ℝ → ℝ := fun s => D L (path i.val + s • stdVec n i)
        let g' : ℝ → ℝ := fun s => D (i :: L) (path i.val + s • stdVec n i)
        have hmem_seg : ∀ s, (0 ≤ s ∧ s ≤ h i ∨ h i ≤ s ∧ s ≤ 0) →
            ‖(path i.val + s • stdVec n i) - u‖ < δ := by
          intro s hs
          let t : ℝ := s / h i
          have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hp : 0 < h i := lt_of_le_of_ne (h1.trans h2) (Ne.symm hhi)
              exact ⟨div_nonneg h1 hp.le, (div_le_one hp).mpr h2⟩
            · have hn : h i < 0 := lt_of_le_of_ne (h1.trans h2) hhi
              exact ⟨div_nonneg_of_nonpos h2 hn.le, (div_le_one_of_neg hn).mpr h1⟩
          have hth : t * h i = s := div_mul_cancel₀ s hhi
          have hle := hpath_norm i.val t ht i rfl
          rw [hth] at hle
          exact hle.trans_lt hh
        have hg_deriv : ∀ s, (0 ≤ s ∧ s ≤ h i ∨ h i ≤ s ∧ s ≤ 0) → HasDerivAt g (g' s) s := by
          intro s hs
          have hmemU : path i.val + s • stdVec n i ∈ U :=
            hball₀ (by rw [Metric.mem_ball, dist_eq_norm]; exact (hmem_seg s hs).trans_le hδ_le0)
          have hd0 := hderiv L (path i.val + s • stdVec n i) hmemU i
          have hsub_d : HasDerivAt (fun τ : ℝ => τ - s) 1 s := by
            simpa using (hasDerivAt_id s).sub_const s
          have hd0' : HasDerivAt (fun τ : ℝ => D L (path i.val + s • stdVec n i + τ • stdVec n i))
              (g' s) (s - s) := by simpa [g', sub_self] using hd0
          have hcomp := HasDerivAt.comp s (h := fun τ : ℝ => τ - s) hd0' hsub_d
          have hfn : ((fun τ : ℝ => D L (path i.val + s • stdVec n i + τ • stdVec n i)) ∘
              (fun τ : ℝ => τ - s)) = g := by
            ext τ; dsimp [g, Function.comp_apply]; congr 1; rw [add_assoc, ← add_smul]; simp
          rw [hfn, mul_one] at hcomp; exact hcomp
        have hex_c : ∃ c, (0 ≤ c ∧ c ≤ h i ∨ h i ≤ c ∧ c ≤ 0) ∧
            D L (path i.val + (h i) • stdVec n i) - D L (path i.val) = g' c * h i := by
          rcases lt_or_gt_of_ne hhi with hneg | hpos
          · rcases exists_hasDerivAt_eq_slope g g' hneg
              (fun s hs => (hg_deriv s (Or.inr hs)).continuousAt.continuousWithinAt)
              (fun s hs => hg_deriv s (Or.inr ⟨hs.1.le, hs.2.le⟩)) with ⟨c, hc, hsc⟩
            refine ⟨c, Or.inr ⟨hc.1.le, hc.2.le⟩, ?_⟩
            have hsc' : (g 0 - g (h i)) / (0 - h i) = g' c := hsc.symm
            have h0 : g 0 = D L (path i.val) := by simp [g]
            rw [h0, zero_sub, div_neg, ← neg_div] at hsc'
            have hmul : -(D L (path i.val) - g (h i)) = g' c * h i :=
              (div_eq_iff hhi).mp hsc'
            dsimp [g] at hmul; linarith
          · rcases exists_hasDerivAt_eq_slope g g' hpos
              (fun s hs => (hg_deriv s (Or.inl hs)).continuousAt.continuousWithinAt)
              (fun s hs => hg_deriv s (Or.inl ⟨hs.1.le, hs.2.le⟩)) with ⟨c, hc, hsc⟩
            refine ⟨c, Or.inl ⟨hc.1.le, hc.2.le⟩, ?_⟩
            have hsc' : (g (h i) - g 0) / (h i - 0) = g' c := hsc.symm
            have h0 : g 0 = D L (path i.val) := by simp [g]
            rw [h0, sub_zero] at hsc'
            exact (div_eq_iff hhi).mp hsc'
        rcases hex_c with ⟨c, hc, hceq⟩
        rw [hceq, show g' c * h i - D (i :: L) u * h i = (g' c - D (i :: L) u) * h i by ring,
          abs_mul]
        have hcc : |g' c - D (i :: L) u| ≤ ε :=
          (hclose i _ ((hmem_seg c hc).trans_le (hδ_lei i))).le
        have hhi_le : |h i| ≤ ‖h‖ := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le h i)
        exact mul_le_mul hcc hhi_le (abs_nonneg _) hε.le
    have htele : D L (u + h) - D L u -
        (∑ i : Fin n, D (i :: L) u • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) h =
        ∑ i : Fin n, (D L (path (i.val + 1)) - D L (path i.val) - D (i :: L) u * h i) := by
      have h1 : ∑ m ∈ Finset.range n, (D L (path (m + 1)) - D L (path m)) =
          D L (path n) - D L (path 0) := Finset.sum_range_sub (fun m => D L (path m)) n
      have h2 : ∑ i : Fin n, (D L (path (i.val + 1)) - D L (path i.val)) =
          ∑ m ∈ Finset.range n, (D L (path (m + 1)) - D L (path m)) :=
        Finset.sum_bij (fun (i : Fin n) _ => i.val)
          (fun i _ => Finset.mem_range.mpr i.isLt)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [Finset.sum_sub_distrib, h2, h1, hpathn, hpath0]
      have happ : (∑ i : Fin n,
          D (i :: L) u • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) h =
          ∑ i : Fin n, D (i :: L) u * h i := by
        simp [smul_eq_mul]
      rw [happ]
    rw [Real.norm_eq_abs, htele]
    calc |∑ i : Fin n, (D L (path (i.val + 1)) - D L (path i.val) - D (i :: L) u * h i)|
        ≤ ∑ i : Fin n, |D L (path (i.val + 1)) - D L (path i.val) - D (i :: L) u * h i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ε * ‖h‖ := Finset.sum_le_sum fun i _ => hstep_bound i
      _ = (n : ℝ) * ε * ‖h‖ := by simp [mul_assoc]
      _ ≤ c * ‖h‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
          dsimp [ε]
          rw [← mul_div_assoc, div_le_iff₀ hnpos]
          nlinarith
  have hck : ∀ k : ℕ, ∀ L : List (Fin n), ContDiffOn ℝ k (D L) U := by
    intro k
    induction k with
    | zero => intro L; exact contDiffOn_zero.mpr (hcont L)
    | succ k ih =>
      intro L
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun u hu => (hfderiv L u hu).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have heq : Set.EqOn (fderiv ℝ (D L))
          (fun u => ∑ i : Fin n,
            (D (i :: L) u) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) U :=
        fun u hu => (hfderiv L u hu).fderiv
      refine (ContDiffOn.sum fun i _ => ?_).congr heq
      exact (ih (i :: L)).smul contDiffOn_const
  exact contDiffOn_infty.mpr fun k => hck k []

/-- Reorder/drop zeros: `L.filter (· ≠ 0)` preceded by `r` copies of `0`. -/
private def canonList {n : ℕ} [NeZero n] (r : ℕ) (L : List (Fin n)) : List (Fin n) :=
  List.replicate r 0 ++ L.filter (· ≠ 0)

private lemma iterPartHalf_comm {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U ∩ halfSpace n)) :
    ∀ (L : List (Fin n)) (i j : Fin n), ∀ u ∈ U ∩ halfSpace n,
      partDerivHalf i (partDerivHalf j (iterPartHalf L f)) u =
      partDerivHalf j (partDerivHalf i (iterPartHalf L f)) u := by
  intro L i j u hu
  have huniq : UniqueDiffOn ℝ (U ∩ halfSpace n) := by
    rw [Set.inter_comm, ← halfSpace_eq_range]
    exact (boundaryModel n).uniqueDiffOn.inter hU
  let g := iterPartHalf L f
  have hg : ContDiffOn ℝ ∞ g (U ∩ halfSpace n) := (iterPartHalf_contDiffOn hU hf L).1
  have h1 : ∀ w ∈ U ∩ halfSpace n,
      partDerivHalf j g w = fderivWithin ℝ g (U ∩ halfSpace n) w (stdVec n j) :=
    fun w hw => (iterPartHalf_contDiffOn hU hf L).2 w hw j
  have h2 : ∀ w ∈ U ∩ halfSpace n,
      partDerivHalf i g w = fderivWithin ℝ g (U ∩ halfSpace n) w (stdVec n i) :=
    fun w hw => (iterPartHalf_contDiffOn hU hf L).2 w hw i
  have h1' := (iterPartHalf_contDiffOn hU hf (j :: L)).2 u hu i
  have h2' := (iterPartHalf_contDiffOn hU hf (i :: L)).2 u hu j
  change partDerivHalf i (iterPartHalf (j :: L) f) u = partDerivHalf j (iterPartHalf (i :: L) f) u
  rw [h1', h2']
  have hS_smooth : ContDiffOn ℝ ∞ (fderivWithin ℝ g (U ∩ halfSpace n)) (U ∩ halfSpace n) :=
    hg.fderivWithin huniq (by simp)
  have heval : ∀ a b : Fin n,
      fderivWithin ℝ (fun w => fderivWithin ℝ g (U ∩ halfSpace n) w (stdVec n b))
        (U ∩ halfSpace n) u (stdVec n a) =
      (fderivWithin ℝ (fderivWithin ℝ g (U ∩ halfSpace n)) (U ∩ halfSpace n) u
        (stdVec n a)) (stdVec n b) := by
    intro a b
    have hd : HasFDerivWithinAt (fderivWithin ℝ g (U ∩ halfSpace n))
        (fderivWithin ℝ (fderivWithin ℝ g (U ∩ halfSpace n)) (U ∩ halfSpace n) u)
        (U ∩ halfSpace n) u :=
      (hS_smooth.differentiableOn (by simp) u hu).hasFDerivWithinAt
    have happ := hd.clm_apply (hasFDerivWithinAt_const (stdVec n b) u (U ∩ halfSpace n))
    rw [happ.fderivWithin (huniq u hu)]
    simp [ContinuousLinearMap.flip_apply]
  have hc1 : fderivWithin ℝ (iterPartHalf (j :: L) f) (U ∩ halfSpace n) u =
      fderivWithin ℝ (fun w => fderivWithin ℝ g (U ∩ halfSpace n) w (stdVec n j))
        (U ∩ halfSpace n) u :=
    fderivWithin_congr (fun w hw => h1 w hw) (h1 u hu)
  have hc2 : fderivWithin ℝ (iterPartHalf (i :: L) f) (U ∩ halfSpace n) u =
      fderivWithin ℝ (fun w => fderivWithin ℝ g (U ∩ halfSpace n) w (stdVec n i))
        (U ∩ halfSpace n) u :=
    fderivWithin_congr (fun w hw => h2 w hw) (h2 u hu)
  rw [hc1, hc2, heval i j, heval j i]
  have hcont2 : ContinuousOn
      (fderivWithin ℝ (fderivWithin ℝ g (U ∩ halfSpace n)) (U ∩ halfSpace n))
      (U ∩ halfSpace n) :=
    (hS_smooth.fderivWithin huniq (m := 1) (WithTop.coe_le_coe.mpr le_top)).continuousOn
  have hint_symm : ∀ w ∈ U, 0 < w 0 →
      (fderivWithin ℝ (fderivWithin ℝ g (U ∩ halfSpace n)) (U ∩ halfSpace n) w
        (stdVec n i)) (stdVec n j) =
      (fderivWithin ℝ (fderivWithin ℝ g (U ∩ halfSpace n)) (U ∩ halfSpace n) w
        (stdVec n j)) (stdVec n i) := by
    intro w hwU hw0
    have hnhds : U ∩ halfSpace n ∈ nhds w :=
      Filter.inter_mem (hU.mem_nhds hwU) (halfSpace_nhds hw0)
    have hfg_eq : fderivWithin ℝ g (U ∩ halfSpace n) =ᶠ[nhds w] fderiv ℝ g := by
      filter_upwards [eventually_mem_nhds_iff.mpr hnhds] with z hz
      exact fderivWithin_of_mem_nhds hz
    have hf2 : fderivWithin ℝ (fderivWithin ℝ g (U ∩ halfSpace n)) (U ∩ halfSpace n) w =
        fderiv ℝ (fderiv ℝ g) w := by
      rw [fderivWithin_of_mem_nhds hnhds]
      exact hfg_eq.fderiv_eq
    rw [hf2]
    have hcg : ContDiffAt ℝ ∞ g w := hg.contDiffAt hnhds
    have h2top : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
    exact hcg.isSymmSndFDerivAt h2top (stdVec n i) (stdVec n j)
  let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k =>
    u + ((1 : ℝ) / ((k : ℝ) + 1)) • stdVec n 0
  have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds u) := by
    have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [seq] using (h0.smul_const (stdVec n 0)).const_add u
  have hseq_pos : ∀ k : ℕ, 0 < (seq k) 0 := fun k => by
    simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdVec_apply, if_true, mul_one]
    have hkp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hu0 : 0 ≤ u 0 := hu.2
    linarith
  have hseq_mem : ∀ᶠ k in Filter.atTop, seq k ∈ U ∩ halfSpace n := by
    filter_upwards [hseq_lim.eventually (hU.mem_nhds hu.1)] with k hk
    exact ⟨hk, (hseq_pos k).le⟩
  have htL : Filter.Tendsto
      (fun k => (fderivWithin ℝ (fderivWithin ℝ g (U ∩ halfSpace n)) (U ∩ halfSpace n)
        (seq k) (stdVec n i)) (stdVec n j))
      Filter.atTop
      (nhds ((fderivWithin ℝ (fderivWithin ℝ g (U ∩ halfSpace n)) (U ∩ halfSpace n) u
        (stdVec n i)) (stdVec n j))) := by
    have ht := (hcont2 u hu).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, hseq_mem⟩)
    exact ((ContinuousLinearMap.apply ℝ _ (stdVec n j)).continuous.comp
      (ContinuousLinearMap.apply ℝ _ (stdVec n i)).continuous).continuousAt.tendsto.comp ht
  have htR : Filter.Tendsto
      (fun k => (fderivWithin ℝ (fderivWithin ℝ g (U ∩ halfSpace n)) (U ∩ halfSpace n)
        (seq k) (stdVec n j)) (stdVec n i))
      Filter.atTop
      (nhds ((fderivWithin ℝ (fderivWithin ℝ g (U ∩ halfSpace n)) (U ∩ halfSpace n) u
        (stdVec n j)) (stdVec n i))) := by
    have ht := (hcont2 u hu).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, hseq_mem⟩)
    exact ((ContinuousLinearMap.apply ℝ _ (stdVec n i)).continuous.comp
      (ContinuousLinearMap.apply ℝ _ (stdVec n j)).continuous).continuousAt.tendsto.comp ht
  refine tendsto_nhds_unique htL (htR.congr' ?_)
  filter_upwards [hseq_mem] with k hk
  exact (hint_symm (seq k) hk.1 (hseq_pos k)).symm

private lemma iterPartHalf_perm {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U ∩ halfSpace n))
    {L₁ L₂ : List (Fin n)} (hp : L₁.Perm L₂) :
    ∀ u ∈ U ∩ halfSpace n, iterPartHalf L₁ f u = iterPartHalf L₂ f u := by
  induction hp with
  | nil => intro _ _; rfl
  | cons i _ ih =>
    intro u hu
    change partDerivHalf i (iterPartHalf _ f) u = partDerivHalf i (iterPartHalf _ f) u
    rw [(iterPartHalf_contDiffOn hU hf _).2 u hu i,
        (iterPartHalf_contDiffOn hU hf _).2 u hu i,
        fderivWithin_congr ih (ih u hu)]
  | swap i j L =>
    intro u hu
    exact (iterPartHalf_comm hU hf L i j u hu).symm
  | trans _ _ ih₁ ih₂ =>
    intro u hu; exact (ih₁ u hu).trans (ih₂ u hu)

private lemma canonList_perm {n : ℕ} [NeZero n] (L : List (Fin n)) :
    (canonList (L.count 0) L).Perm L := by
  unfold canonList
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases ha : a = 0
    · subst ha
      have hflt0 : ((0 : Fin n) :: L).filter (· ≠ 0) = L.filter (· ≠ 0) := by simp
      rw [List.count_cons_self, hflt0, List.replicate_succ, List.cons_append]
      exact ih.cons (0 : Fin n)
    · have hflt : (a :: L).filter (· ≠ 0) = a :: L.filter (· ≠ 0) := by simp [ha]
      rw [List.count_cons_of_ne ha, hflt]
      exact List.perm_middle.trans (ih.cons a)

private noncomputable def seeleyTerm {n : ℕ} [NeZero n] (r : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : List (Fin n)) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let m := L.count 0
  seeleyWeight k * (-(2 : ℝ) ^ k) ^ m *
    ∑ j ∈ Finset.range (m + 1),
      (Nat.choose m j : ℝ) * r⁻¹ ^ j *
        iteratedDeriv j seeleyCutoff (-((2 : ℝ) ^ k) * u 0 / r) *
        iterPartHalf (canonList (m - j) L) f (reflCoord n k u)

private lemma seeley_refl_mem {n : ℕ} [NeZero n] {p : EuclideanSpace ℝ (Fin n)} (hp0 : p 0 = 0)
    {r : ℝ} (hr : 0 < r) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Metric.ball p r)
    (hu0 : u 0 < 0) {k : ℕ} (hkr : -((2 : ℝ) ^ k) * u 0 ≤ r) :
    reflCoord n k u ∈ Metric.closedBall p (3 * r / 2) ∩ halfSpace n := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpos : 0 < -((2 : ℝ) ^ k) * u 0 := mul_pos_of_neg_of_neg (by linarith) hu0
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have hu_norm : ‖u - p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hsq : ‖reflCoord n k u - p‖ ^ 2 ≤ (3 * r / 2) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have husq : ∑ i : Fin n, ‖u i - p i‖ ^ 2 ≤ r ^ 2 := by
        have := sq_le_sq' (by linarith [norm_nonneg (u - p)]) hu_norm.le
        rwa [EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
      have h0 : ‖(reflCoord n k u - p) 0‖ ^ 2 ≤ r ^ 2 := by
        simp only [PiLp.sub_apply, reflCoord_apply, if_true, hp0, sub_zero,
          Real.norm_eq_abs, sq_abs]
        nlinarith
      have hrest : ∑ i ∈ Finset.univ.erase 0, ‖(reflCoord n k u - p) i‖ ^ 2 ≤ r ^ 2 :=
        (Finset.sum_congr rfl fun i hi => by
          simp [PiLp.sub_apply, reflCoord_apply, Finset.ne_of_mem_erase hi]).le.trans
          ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans husq)
      nlinarith
    exact le_of_sq_le_sq hsq (by linarith)
  · change 0 ≤ reflCoord n k u 0
    simp only [reflCoord_apply, if_true]; linarith

private lemma seeleyTerm_bound {n : ℕ} [NeZero n] {p : EuclideanSpace ℝ (Fin n)} (hp0 : p 0 = 0)
    {r : ℝ} (hr : 0 < r) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball p (2 * r) ∩ halfSpace n)) (L : List (Fin n)) :
    ∃ M_L : ℝ, 0 ≤ M_L ∧
      ∀ u ∈ Metric.ball p r, u 0 < 0 → ∀ k : ℕ,
        |seeleyTerm r f L k u| ≤ M_L * (|seeleyWeight k| * ((2 : ℝ) ^ k) ^ (L.count 0)) := by
  let K := Metric.closedBall p (3 * r / 2) ∩ halfSpace n
  have hK_sub : K ⊆ Metric.ball p (2 * r) ∩ halfSpace n := fun u hu =>
    ⟨Metric.closedBall_subset_ball (by linarith) hu.1, hu.2⟩
  have hK_comp : IsCompact K :=
    (isCompact_closedBall p (3 * r / 2)).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous)
  have hf_bound : ∀ L' : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ K, |iterPartHalf L' f u| ≤ C := fun L' => by
    have hcont := ((iterPartHalf_contDiffOn Metric.isOpen_ball hf L').1.continuousOn).mono hK_sub
    rcases hK_comp.exists_bound_of_continuousOn hcont with ⟨C, hC⟩
    refine ⟨max C 0, le_max_right _ _, fun u hu => ?_⟩
    have hCu : |iterPartHalf L' f u| ≤ C := by simpa [Real.norm_eq_abs] using hC u hu
    exact hCu.trans (le_max_left _ _)
  let m := L.count 0
  choose Bj hBj_nn hBj using fun j : ℕ => seeleyCutoff_iterDeriv_bound j
  choose Cj hCj_nn hCj using fun j : ℕ => hf_bound (canonList (m - j) L)
  let M_L : ℝ := ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * r⁻¹ ^ j * Bj j * Cj j
  refine ⟨M_L, Finset.sum_nonneg fun j _ => by
    have := hBj_nn j; have := hCj_nn j; positivity, fun u hu hu0 k => ?_⟩
  unfold seeleyTerm
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2km : (0 : ℝ) < ((2 : ℝ) ^ k) ^ m := by positivity
  change |seeleyWeight k * (-(2 : ℝ) ^ k) ^ m * _| ≤
    M_L * (|seeleyWeight k| * ((2 : ℝ) ^ k) ^ m)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos h2k, mul_comm M_L]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) h2km.le)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hle : -((2 : ℝ) ^ k) * u 0 ≤ r
  · have hkmem := seeley_refl_mem hp0 hr hu hu0 hle
    have hrinv : (0 : ℝ) < r⁻¹ ^ j := by positivity
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hrinv]
    have hb1 := hBj j (-((2 : ℝ) ^ k) * u 0 / r)
    have hb2 := hCj j _ hkmem
    have := hBj_nn j; have := hCj_nn j
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by positivity)) hb2
      (abs_nonneg _) (by positivity)
  · have hlt : r < -((2 : ℝ) ^ k) * u 0 := lt_of_not_ge hle
    have hgt : 1 < |-((2 : ℝ) ^ k) * u 0 / r| :=
      lt_of_lt_of_le ((one_lt_div hr).mpr hlt) (le_abs_self _)
    rw [seeleyCutoff_iterDeriv_zero_of_gt_one j hgt, mul_zero, zero_mul, abs_zero]
    have := hBj_nn j; have := hCj_nn j; positivity

private lemma seeleyTerm_deriv {n : ℕ} [NeZero n] {p : EuclideanSpace ℝ (Fin n)} (hp0 : p 0 = 0)
    {r : ℝ} (hr : 0 < r) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball p (2 * r) ∩ halfSpace n))
    (L : List (Fin n)) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Metric.ball p r)
    (hu0 : u 0 < 0) (i : Fin n) (k : ℕ) :
    HasDerivAt (fun t : ℝ => seeleyTerm r f L k (u + t • stdVec n i))
      (seeleyTerm r f (i :: L) k u) 0 := by
  let U₂ := Metric.ball p (2 * r)
  have hK_sub : Metric.closedBall p (3 * r / 2) ∩ halfSpace n ⊆ U₂ ∩ halfSpace n := fun w hw =>
    ⟨Metric.closedBall_subset_ball (by linarith) hw.1, hw.2⟩
  let m := L.count 0
  let α : ℝ := -((2 : ℝ) ^ k)
  have hα_neg : α < 0 := by
    have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    dsimp [α]; linarith
  by_cases hfar : r < α * u 0
  · have hcut0 : ∀ j : ℕ, ∀ s : ℝ, 1 < s → iteratedDeriv j seeleyCutoff s = 0 := fun j s hs =>
      seeleyCutoff_iterDeriv_zero_of_gt_one j (lt_of_lt_of_le hs (le_abs_self s))
    have harg_cont : Continuous (fun t : ℝ => α * (u + t • stdVec n i) 0 / r) := by
      have hc0 : Continuous (fun t : ℝ => (u + t • stdVec n i) 0) :=
        (EuclideanSpace.proj 0).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))
      exact (continuous_const.mul hc0).div_const r
    have hgt0 : 1 < α * (u + (0 : ℝ) • stdVec n i) 0 / r := by
      simpa using (one_lt_div hr).mpr hfar
    have hev0 : (fun t : ℝ => seeleyTerm r f L k (u + t • stdVec n i)) =ᶠ[nhds 0]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [harg_cont.continuousAt.eventually (Ioi_mem_nhds hgt0)] with t ht
      change seeleyWeight k * α ^ m * ∑ j ∈ Finset.range (m + 1), _ = 0
      rw [Finset.sum_eq_zero fun j _ => by rw [hcut0 j _ ht]; ring, mul_zero]
    have hrhs0 : seeleyTerm r f (i :: L) k u = 0 := by
      unfold seeleyTerm; dsimp only
      rw [Finset.sum_eq_zero fun j _ => by
        rw [hcut0 j _ ((one_lt_div hr).mpr hfar)]; ring, mul_zero]
    rw [hrhs0]
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0
  · have hfar' : α * u 0 ≤ r := le_of_not_gt hfar
    have hpos : 0 < α * u 0 := mul_pos_of_neg_of_neg hα_neg hu0
    have hw_mem : reflCoord n k u ∈ U₂ ∩ halfSpace n :=
      hK_sub (seeley_refl_mem hp0 hr hu hu0 hfar')
    have hw_pos : 0 < (reflCoord n k u) 0 := by
      simp only [reflCoord_apply, if_true]; exact hpos
    have hw_nhds : U₂ ∩ halfSpace n ∈ nhds (reflCoord n k u) :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds hw_mem.1) (halfSpace_nhds hw_pos)
    have hf_diff_at : ∀ r' : ℕ, ∀ v : EuclideanSpace ℝ (Fin n),
        HasDerivAt (fun t : ℝ =>
            iterPartHalf (canonList r' L) f (reflCoord n k u + t • v))
          (fderivWithin ℝ (iterPartHalf (canonList r' L) f) (U₂ ∩ halfSpace n)
            (reflCoord n k u) v) 0 := by
      intro r' v
      have hcd := ((iterPartHalf_contDiffOn Metric.isOpen_ball hf
        (canonList r' L)).1).contDiffAt hw_nhds
      have hfd0 : HasFDerivAt (iterPartHalf (canonList r' L) f)
          (fderiv ℝ (iterPartHalf (canonList r' L) f) (reflCoord n k u))
          (reflCoord n k u + (0 : ℝ) • v) := by
        simpa using (hcd.differentiableAt (by simp)).hasFDerivAt
      have hfeq : fderivWithin ℝ (iterPartHalf (canonList r' L) f) (U₂ ∩ halfSpace n)
          (reflCoord n k u) = fderiv ℝ (iterPartHalf (canonList r' L) f) (reflCoord n k u) :=
        fderivWithin_of_mem_nhds hw_nhds
      rw [hfeq]
      have hline : HasDerivAt (fun t : ℝ => reflCoord n k u + t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add (reflCoord n k u)
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd0 hline
    by_cases hi : i = 0
    · subst hi
      have hrefl_line : ∀ t : ℝ, reflCoord n k (u + t • stdVec n 0) =
          reflCoord n k u + t • (α • stdVec n 0) := by
        intro t; ext l
        simp only [reflCoord_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          stdVec_apply, α]
        split_ifs <;> ring
      have harg_line : ∀ t : ℝ,
          -((2 : ℝ) ^ k) * (u + t • stdVec n 0) 0 / r =
          (α * u 0 / r) + t * (α * r⁻¹) := by
        intro t
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdVec_apply,
          if_true, mul_one, α, div_eq_mul_inv]
        ring
      have hsum_d : HasDerivAt
          (fun t : ℝ => ∑ j ∈ Finset.range (m + 1),
            (Nat.choose m j : ℝ) * r⁻¹ ^ j *
              iteratedDeriv j seeleyCutoff (-((2 : ℝ) ^ k) * (u + t • stdVec n 0) 0 / r) *
              iterPartHalf (canonList (m - j) L) f (reflCoord n k (u + t • stdVec n 0)))
          (α * ∑ j ∈ Finset.range (m + 2),
            (Nat.choose (m + 1) j : ℝ) * r⁻¹ ^ j *
              iteratedDeriv j seeleyCutoff (α * u 0 / r) *
              iterPartHalf (canonList (m + 1 - j) L) f (reflCoord n k u)) 0 := by
        have heach : ∀ j ∈ Finset.range (m + 1), HasDerivAt
            (fun t : ℝ => (Nat.choose m j : ℝ) * r⁻¹ ^ j *
              iteratedDeriv j seeleyCutoff (-((2 : ℝ) ^ k) * (u + t • stdVec n 0) 0 / r) *
              iterPartHalf (canonList (m - j) L) f (reflCoord n k (u + t • stdVec n 0)))
            (α * ((Nat.choose m j : ℝ) * r⁻¹ ^ (j + 1) *
                iteratedDeriv (j + 1) seeleyCutoff (α * u 0 / r) *
                iterPartHalf (canonList (m - j) L) f (reflCoord n k u) +
              (Nat.choose m j : ℝ) * r⁻¹ ^ j *
                iteratedDeriv j seeleyCutoff (α * u 0 / r) *
                iterPartHalf (canonList (m - j + 1) L) f (reflCoord n k u))) 0 := by
          intro j _
          have hd_phi : HasDerivAt
              (fun t : ℝ => iteratedDeriv j seeleyCutoff
                (-((2 : ℝ) ^ k) * (u + t • stdVec n 0) 0 / r))
              (iteratedDeriv (j + 1) seeleyCutoff (α * u 0 / r) * (α * r⁻¹)) 0 := by
            simp_rw [harg_line]
            have h1 : HasDerivAt (iteratedDeriv j seeleyCutoff)
                (iteratedDeriv (j + 1) seeleyCutoff (α * u 0 / r)) (α * u 0 / r) := by
              rw [iteratedDeriv_succ]
              exact (seeleyCutoff_contDiff.differentiable_iteratedDeriv j
                (by exact_mod_cast WithTop.coe_lt_top j)).differentiableAt.hasDerivAt
            have h2 : HasDerivAt (fun t : ℝ => α * u 0 / r + t * (α * r⁻¹)) (α * r⁻¹) 0 := by
              simpa using (hasDerivAt_id (0 : ℝ)).mul_const (α * r⁻¹) |>.const_add (α * u 0 / r)
            have h1' : HasDerivAt (iteratedDeriv j seeleyCutoff)
                (iteratedDeriv (j + 1) seeleyCutoff (α * u 0 / r))
                (α * u 0 / r + (0 : ℝ) * (α * r⁻¹)) := by simpa using h1
            exact HasDerivAt.comp (0 : ℝ) h1' h2
          have hd_f : HasDerivAt
              (fun t : ℝ => iterPartHalf (canonList (m - j) L) f
                (reflCoord n k (u + t • stdVec n 0)))
              (α * iterPartHalf (canonList (m - j + 1) L) f (reflCoord n k u)) 0 := by
            simp_rw [hrefl_line]
            have h1 := hf_diff_at (m - j) (α • stdVec n 0)
            rw [map_smul, smul_eq_mul,
              ← (iterPartHalf_contDiffOn Metric.isOpen_ball hf
                (canonList (m - j) L)).2 _ hw_mem 0] at h1
            exact h1
          have hprod := (hd_phi.const_mul ((Nat.choose m j : ℝ) * r⁻¹ ^ j)).mul hd_f
          have h0arg : -((2 : ℝ) ^ k) * (u + (0 : ℝ) • stdVec n 0) 0 / r = α * u 0 / r := by
            simp [α]
          have h0ref : reflCoord n k (u + (0 : ℝ) • stdVec n 0) = reflCoord n k u := by simp
          have hprod_eq :
              (iteratedDeriv (j + 1) seeleyCutoff (α * u 0 / r) * (α * r⁻¹) *
                ((Nat.choose m j : ℝ) * r⁻¹ ^ j) |> fun d1 =>
                ((Nat.choose m j : ℝ) * r⁻¹ ^ j * (iteratedDeriv (j + 1) seeleyCutoff (α * u 0 / r) * (α * r⁻¹))) *
                  iterPartHalf (canonList (m - j) L) f (reflCoord n k (u + (0 : ℝ) • stdVec n 0)) +
                (Nat.choose m j : ℝ) * r⁻¹ ^ j *
                  iteratedDeriv j seeleyCutoff (-((2 : ℝ) ^ k) * (u + (0 : ℝ) • stdVec n 0) 0 / r) *
                  (α * iterPartHalf (canonList (m - j + 1) L) f (reflCoord n k u))) =
              α * ((Nat.choose m j : ℝ) * r⁻¹ ^ (j + 1) *
                  iteratedDeriv (j + 1) seeleyCutoff (α * u 0 / r) *
                  iterPartHalf (canonList (m - j) L) f (reflCoord n k u) +
                (Nat.choose m j : ℝ) * r⁻¹ ^ j *
                  iteratedDeriv j seeleyCutoff (α * u 0 / r) *
                  iterPartHalf (canonList (m - j + 1) L) f (reflCoord n k u)) := by
            rw [h0arg, h0ref, pow_succ]; ring
          exact hprod_eq ▸ hprod
        have hsum_raw := HasDerivAt.fun_sum heach
        have hsum_eq : (∑ j ∈ Finset.range (m + 1),
            α * ((Nat.choose m j : ℝ) * r⁻¹ ^ (j + 1) *
                iteratedDeriv (j + 1) seeleyCutoff (α * u 0 / r) *
                iterPartHalf (canonList (m - j) L) f (reflCoord n k u) +
              (Nat.choose m j : ℝ) * r⁻¹ ^ j *
                iteratedDeriv j seeleyCutoff (α * u 0 / r) *
                iterPartHalf (canonList (m - j + 1) L) f (reflCoord n k u))) =
            α * ∑ j ∈ Finset.range (m + 2),
              (Nat.choose (m + 1) j : ℝ) * r⁻¹ ^ j *
                iteratedDeriv j seeleyCutoff (α * u 0 / r) *
                iterPartHalf (canonList (m + 1 - j) L) f (reflCoord n k u) := by
          rw [Finset.mul_sum]
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib]
          let A : ℕ → ℝ := fun j => r⁻¹ ^ j *
            iteratedDeriv j seeleyCutoff (α * u 0 / r) *
            iterPartHalf (canonList (m + 1 - j) L) f (reflCoord n k u)
          have hS1 : (∑ j ∈ Finset.range (m + 1),
              α * ((Nat.choose m j : ℝ) * r⁻¹ ^ (j + 1) *
                iteratedDeriv (j + 1) seeleyCutoff (α * u 0 / r) *
                iterPartHalf (canonList (m - j) L) f (reflCoord n k u))) =
              ∑ j ∈ Finset.range (m + 1), α * ((Nat.choose m j : ℝ) * A (j + 1)) :=
            Finset.sum_congr rfl fun j _ => by
              dsimp [A]; rw [show m + 1 - (j + 1) = m - j by omega]; ring
          have hS2 : (∑ j ∈ Finset.range (m + 1),
              α * ((Nat.choose m j : ℝ) * r⁻¹ ^ j *
                iteratedDeriv j seeleyCutoff (α * u 0 / r) *
                iterPartHalf (canonList (m - j + 1) L) f (reflCoord n k u))) =
              ∑ j ∈ Finset.range (m + 1), α * ((Nat.choose m j : ℝ) * A j) :=
            Finset.sum_congr rfl fun j hj => by
              have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              dsimp [A]; rw [show m + 1 - j = m - j + 1 by omega]; ring
          have hRHS : (∑ j ∈ Finset.range (m + 2),
              α * ((Nat.choose (m + 1) j : ℝ) * r⁻¹ ^ j *
                iteratedDeriv j seeleyCutoff (α * u 0 / r) *
                iterPartHalf (canonList (m + 1 - j) L) f (reflCoord n k u))) =
              ∑ j ∈ Finset.range (m + 2), α * ((Nat.choose (m + 1) j : ℝ) * A j) :=
            Finset.sum_congr rfl fun j _ => by dsimp [A]; ring
          rw [hRHS, hS1, hS2,
            Finset.sum_range_succ' (fun j => α * ((Nat.choose (m + 1) j : ℝ) * A j)),
            Finset.sum_range_succ' (fun j => α * ((Nat.choose m j : ℝ) * A j)),
            Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one]
          have hcomb :
              ∑ j ∈ Finset.range (m + 1),
                α * ((Nat.choose (m + 1) (j + 1) : ℝ) * A (j + 1)) =
              (∑ j ∈ Finset.range (m + 1), α * ((Nat.choose m j : ℝ) * A (j + 1))) +
              (∑ j ∈ Finset.range m, α * ((Nat.choose m (j + 1) : ℝ) * A (j + 1))) := by
            rw [Finset.sum_range_succ
                (fun j => α * ((Nat.choose (m + 1) (j + 1) : ℝ) * A (j + 1))),
              Finset.sum_range_succ (fun j => α * ((Nat.choose m j : ℝ) * A (j + 1))),
              Nat.choose_self, Nat.choose_self, Nat.cast_one]
            have hmid : (∑ j ∈ Finset.range m,
                  α * ((Nat.choose (m + 1) (j + 1) : ℝ) * A (j + 1))) =
                (∑ j ∈ Finset.range m, α * ((Nat.choose m j : ℝ) * A (j + 1))) +
                (∑ j ∈ Finset.range m, α * ((Nat.choose m (j + 1) : ℝ) * A (j + 1))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Nat.choose_succ_succ]; push_cast; ring
            rw [hmid]; ring
          rw [hcomb]; ring
        exact hsum_eq ▸ hsum_raw
      have hmain := hsum_d.const_mul (seeleyWeight k * α ^ m)
      have hmain_eq : seeleyWeight k * α ^ m *
          (α * ∑ j ∈ Finset.range (m + 2),
            (Nat.choose (m + 1) j : ℝ) * r⁻¹ ^ j *
              iteratedDeriv j seeleyCutoff (α * u 0 / r) *
              iterPartHalf (canonList (m + 1 - j) L) f (reflCoord n k u)) =
          seeleyTerm r f (0 :: L) k u := by
        unfold seeleyTerm; dsimp only [α]
        have hcnt : (0 :: L).count 0 = m + 1 := List.count_cons_self
        have hcn : ∀ q : ℕ, canonList q (0 :: L) = canonList q L := fun q => by simp [canonList]
        simp_rw [hcnt, hcn]; rw [pow_succ]; ring
      exact hmain_eq ▸ hmain
    · have hrefl_line : ∀ t : ℝ, reflCoord n k (u + t • stdVec n i) =
          reflCoord n k u + t • stdVec n i := by
        intro t; ext l
        simp only [reflCoord_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdVec_apply]
        by_cases hl : l = 0
        · subst hl; simp [Ne.symm hi]
        · simp only [if_neg hl]
      have h0_const : ∀ t : ℝ, (u + t • stdVec n i) 0 = u 0 := fun t => by
        simp [stdVec_apply, Ne.symm hi]
      have heach : ∀ j ∈ Finset.range (m + 1), HasDerivAt
          (fun t : ℝ => (Nat.choose m j : ℝ) * r⁻¹ ^ j *
            iteratedDeriv j seeleyCutoff (-((2 : ℝ) ^ k) * (u + t • stdVec n i) 0 / r) *
            iterPartHalf (canonList (m - j) L) f (reflCoord n k (u + t • stdVec n i)))
          ((Nat.choose m j : ℝ) * r⁻¹ ^ j *
            iteratedDeriv j seeleyCutoff (-((2 : ℝ) ^ k) * u 0 / r) *
            iterPartHalf (canonList (m - j) (i :: L)) f (reflCoord n k u)) 0 := by
        intro j _
        simp_rw [h0_const, hrefl_line]
        have h1 := hf_diff_at (m - j) (stdVec n i)
        rw [← (iterPartHalf_contDiffOn Metric.isOpen_ball hf
          (canonList (m - j) L)).2 _ hw_mem i] at h1
        have hflt : (i :: L).filter (· ≠ 0) = i :: L.filter (· ≠ 0) := by simp [hi]
        have hperm : (i :: canonList (m - j) L).Perm (canonList (m - j) (i :: L)) := by
          simp only [canonList, hflt]
          exact List.perm_middle.symm
        have heq_f : iterPartHalf (i :: canonList (m - j) L) f (reflCoord n k u) =
            iterPartHalf (canonList (m - j) (i :: L)) f (reflCoord n k u) :=
          iterPartHalf_perm Metric.isOpen_ball hf hperm _ hw_mem
        change HasDerivAt _ (iterPartHalf (i :: canonList (m - j) L) f (reflCoord n k u)) 0 at h1
        rw [heq_f] at h1
        exact h1.const_mul _
      have hmain := (HasDerivAt.fun_sum heach).const_mul (seeleyWeight k * α ^ m)
      have hmain_eq : seeleyWeight k * α ^ m *
          (∑ j ∈ Finset.range (m + 1),
            (Nat.choose m j : ℝ) * r⁻¹ ^ j *
              iteratedDeriv j seeleyCutoff (-((2 : ℝ) ^ k) * u 0 / r) *
              iterPartHalf (canonList (m - j) (i :: L)) f (reflCoord n k u)) =
          seeleyTerm r f (i :: L) k u := by
        unfold seeleyTerm; dsimp only [α]
        have hcnt : (i :: L).count 0 = m := List.count_cons_of_ne hi
        simp_rw [hcnt]
      exact hmain_eq ▸ hmain

private noncomputable def seeleyD {n : ℕ} [NeZero n] (r : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : List (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 ≤ u 0 then iterPartHalf L f u else ∑' k : ℕ, seeleyTerm r f L k u

private lemma seeleyD_continuousOn {n : ℕ} [NeZero n] {p : EuclideanSpace ℝ (Fin n)}
    (hp0 : p 0 = 0) {r : ℝ} (hr : 0 < r) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball p (2 * r) ∩ halfSpace n)) (L : List (Fin n)) :
    ContinuousOn (seeleyD r f L) (Metric.ball p r) := by
  let U₂ := Metric.ball p (2 * r)
  let U := Metric.ball p r
  have hK_sub : Metric.closedBall p (3 * r / 2) ∩ halfSpace n ⊆ U₂ ∩ halfSpace n := fun u hu =>
    ⟨Metric.closedBall_subset_ball (by linarith) hu.1, hu.2⟩
  intro u₀ hu₀
  have hcont_pos : ContinuousOn (iterPartHalf L f) (U ∩ halfSpace n) :=
    ((iterPartHalf_contDiffOn Metric.isOpen_ball hf L).1.continuousOn).mono
      fun w hw => ⟨Metric.ball_subset_ball (by linarith) hw.1, hw.2⟩
  rcases lt_trichotomy (u₀ 0) 0 with hneg | hzero | hpos
  · rcases seeleyTerm_bound hp0 hr hf L with ⟨M_L, _, hML⟩
    let Uneg := U ∩ {u : EuclideanSpace ℝ (Fin n) | u 0 < 0}
    have hUneg_open : IsOpen Uneg :=
      Metric.isOpen_ball.inter (isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const)
    have hsum_cont : ContinuousAt (fun u => ∑' k : ℕ, seeleyTerm r f L k u) u₀ := by
      refine (continuousOn_tsum (s := Uneg) (fun k u hu => ?_)
        ((seeleyWeight_summable (L.count 0)).mul_left M_L)
        (fun k u hu => by rw [Real.norm_eq_abs]; exact hML u hu.1 hu.2 k)).continuousAt
        (hUneg_open.mem_nhds ⟨hu₀, hneg⟩)
      unfold seeleyTerm
      have hsum_ca : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) =>
          ∑ j ∈ Finset.range (L.count 0 + 1),
            (Nat.choose (L.count 0) j : ℝ) * r⁻¹ ^ j *
              iteratedDeriv j seeleyCutoff (-((2 : ℝ) ^ k) * w 0 / r) *
              iterPartHalf (canonList (L.count 0 - j) L) f (reflCoord n k w)) u := by
        refine tendsto_finsetSum _ fun j _ => ?_
        by_cases hle : -((2 : ℝ) ^ k) * u 0 < 3 * r / 2
        · have hrefl_cont : Continuous (reflCoord n k) :=
            continuous_id.sub (((continuous_const.mul (EuclideanSpace.proj 0).continuous)).smul
              continuous_const)
          have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have hpos' : 0 < -((2 : ℝ) ^ k) * u 0 :=
            mul_pos_of_neg_of_neg (by linarith) hu.2
          have hw_U₂ : reflCoord n k u ∈ U₂ := by
            have hu_n : ‖u - p‖ < r := by simpa [U, Metric.mem_ball, dist_eq_norm] using hu.1
            rw [Metric.mem_ball, dist_eq_norm]
            have hsq : ‖reflCoord n k u - p‖ ^ 2 < (2 * r) ^ 2 := by
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
              have husq : ∑ i : Fin n, ‖u i - p i‖ ^ 2 < r ^ 2 := by
                have := sq_lt_sq' (by linarith [norm_nonneg (u - p)]) hu_n
                rwa [EuclideanSpace.norm_eq,
                  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
              have h0sq : ‖(reflCoord n k u - p) 0‖ ^ 2 < (3 * r / 2) ^ 2 := by
                simp only [PiLp.sub_apply, reflCoord_apply, if_true, hp0, sub_zero,
                  Real.norm_eq_abs, sq_abs]; nlinarith
              have hrsq : ∑ i ∈ Finset.univ.erase 0, ‖(reflCoord n k u - p) i‖ ^ 2 < r ^ 2 :=
                lt_of_le_of_lt (le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => by
                  simp [PiLp.sub_apply, reflCoord_apply, Finset.ne_of_mem_erase hi]))
                  (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)) husq
              nlinarith
            exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq
          have hw_pos : 0 < (reflCoord n k u) 0 := by
            simp only [reflCoord_apply, if_true]; exact hpos'
          have hf_ca : ContinuousAt (iterPartHalf (canonList (L.count 0 - j) L) f)
              (reflCoord n k u) :=
            ((iterPartHalf_contDiffOn Metric.isOpen_ball hf _).1.continuousOn _
              ⟨hw_U₂, hw_pos.le⟩).continuousAt
              (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hw_U₂) (halfSpace_nhds hw_pos))
          have hphi_c : Continuous (fun w : EuclideanSpace ℝ (Fin n) =>
              (Nat.choose (L.count 0) j : ℝ) * r⁻¹ ^ j *
                iteratedDeriv j seeleyCutoff (-((2 : ℝ) ^ k) * w 0 / r)) :=
            continuous_const.mul
              ((seeleyCutoff_contDiff.continuous_iteratedDeriv j
                (WithTop.coe_le_coe.mpr le_top)).comp
                ((continuous_const.mul (EuclideanSpace.proj 0).continuous).div_const r))
          exact hphi_c.continuousAt.mul (hf_ca.comp hrefl_cont.continuousAt)
        · have hge : 3 * r / 2 ≤ -((2 : ℝ) ^ k) * u 0 := le_of_not_gt hle
          have hgt : 1 < -((2 : ℝ) ^ k) * u 0 / r := (one_lt_div hr).mpr (by linarith)
          have harg_c : Continuous (fun w : EuclideanSpace ℝ (Fin n) =>
              -((2 : ℝ) ^ k) * w 0 / r) :=
            (continuous_const.mul (EuclideanSpace.proj 0).continuous).div_const r
          have hev : (fun w : EuclideanSpace ℝ (Fin n) =>
              (Nat.choose (L.count 0) j : ℝ) * r⁻¹ ^ j *
                iteratedDeriv j seeleyCutoff (-((2 : ℝ) ^ k) * w 0 / r) *
                iterPartHalf (canonList (L.count 0 - j) L) f (reflCoord n k w)) =ᶠ[nhds u]
              (fun _ => (0 : ℝ)) := by
            filter_upwards [harg_c.continuousAt.eventually (Ioi_mem_nhds hgt)] with w hw
            rw [seeleyCutoff_iterDeriv_zero_of_gt_one j (lt_of_lt_of_le hw (le_abs_self _))]
            ring
          exact (continuousAt_const : ContinuousAt (fun _ => (0 : ℝ)) u).congr hev.symm
      exact (continuousAt_const.mul hsum_ca).continuousWithinAt
    have heq_neg : seeleyD r f L =ᶠ[nhds u₀] (fun u => ∑' k : ℕ, seeleyTerm r f L k u) := by
      filter_upwards [hUneg_open.mem_nhds ⟨hu₀, hneg⟩] with u hu
      exact if_neg (not_le.mpr hu.2)
    exact (hsum_cont.congr heq_neg.symm).continuousWithinAt
  · have hu₀_mem : u₀ ∈ U ∩ halfSpace n := ⟨hu₀, hzero.ge⟩
    have hDu₀ : seeleyD r f L u₀ = iterPartHalf L f u₀ := if_pos hzero.ge
    have hval_canon : iterPartHalf (canonList (L.count 0) L) f u₀ = iterPartHalf L f u₀ :=
      iterPartHalf_perm Metric.isOpen_ball hf (canonList_perm L) u₀
        ⟨Metric.ball_subset_ball (by linarith) hu₀, hzero.ge⟩
    rcases seeleyTerm_bound hp0 hr hf L with ⟨M_L, _, hML⟩
    let sNeg : Set (EuclideanSpace ℝ (Fin n)) := U ∩ {u | u 0 < 0}
    have hneg_lim : Filter.Tendsto (fun u => ∑' k : ℕ, seeleyTerm r f L k u)
        (nhdsWithin u₀ sNeg) (nhds (iterPartHalf L f u₀)) := by
      have htarget : iterPartHalf L f u₀ =
          ∑' k : ℕ, seeleyWeight k * (-(2 : ℝ) ^ k) ^ (L.count 0) * iterPartHalf L f u₀ := by
        rw [tsum_mul_right, seeleyWeight_moment, one_mul]
      rw [htarget]
      refine tendsto_tsum_of_dominated_convergence
        ((seeleyWeight_summable (L.count 0)).mul_left M_L) (fun k => ?_) ?_
      · unfold seeleyTerm
        have harg0 : Filter.Tendsto
            (fun u : EuclideanSpace ℝ (Fin n) => -((2 : ℝ) ^ k) * u 0 / r)
            (nhdsWithin u₀ sNeg) (nhds 0) := by
          have hc : Continuous (fun u : EuclideanSpace ℝ (Fin n) => -((2 : ℝ) ^ k) * u 0 / r) :=
            (continuous_const.mul (EuclideanSpace.proj 0).continuous).div_const r
          have h0v : -((2 : ℝ) ^ k) * u₀ 0 / r = 0 := by simp [hzero]
          have ht := (hc.continuousAt (x := u₀)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := sNeg))
          rwa [h0v] at ht
        have hrefl0 : Filter.Tendsto (reflCoord n k)
            (nhdsWithin u₀ sNeg) (nhdsWithin u₀ (U₂ ∩ halfSpace n)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc : Continuous (reflCoord n k) :=
              continuous_id.sub ((continuous_const.mul (EuclideanSpace.proj 0).continuous).smul
                continuous_const)
            have hfix : reflCoord n k u₀ = u₀ := by simp [reflCoord, hzero]
            have ht := (hc.continuousAt (x := u₀)).tendsto.mono_left
              (nhdsWithin_le_nhds (s := sNeg))
            rwa [hfix] at ht
          · have hlt_r : ∀ᶠ u in nhdsWithin u₀ sNeg,
                -((2 : ℝ) ^ k) * u 0 / r < 1 := harg0.eventually (Iio_mem_nhds zero_lt_one)
            filter_upwards [self_mem_nhdsWithin, hlt_r] with u hu hlt
            exact hK_sub (seeley_refl_mem hp0 hr hu.1 hu.2 ((div_lt_one hr).mp hlt).le)
        have hsum_lim : Filter.Tendsto
            (fun u : EuclideanSpace ℝ (Fin n) => ∑ j ∈ Finset.range (L.count 0 + 1),
              (Nat.choose (L.count 0) j : ℝ) * r⁻¹ ^ j *
                iteratedDeriv j seeleyCutoff (-((2 : ℝ) ^ k) * u 0 / r) *
                iterPartHalf (canonList (L.count 0 - j) L) f (reflCoord n k u))
            (nhdsWithin u₀ sNeg)
            (nhds (∑ j ∈ Finset.range (L.count 0 + 1),
              if j = 0 then iterPartHalf L f u₀ else 0)) := by
          refine tendsto_finsetSum _ fun j _ => ?_
          by_cases hj : j = 0
          · subst hj
            simp only [if_true, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
              one_mul, iteratedDeriv_zero, Nat.sub_zero]
            have hphi1 : Filter.Tendsto
                (fun u : EuclideanSpace ℝ (Fin n) => seeleyCutoff (-((2 : ℝ) ^ k) * u 0 / r))
                (nhdsWithin u₀ sNeg) (nhds 1) := by
              have := seeleyCutoff_contDiff.continuous.continuousAt.tendsto.comp harg0
              rwa [seeleyCutoff_one (by norm_num)] at this
            have hf1 : Filter.Tendsto
                (fun u => iterPartHalf (canonList (L.count 0) L) f (reflCoord n k u))
                (nhdsWithin u₀ sNeg) (nhds (iterPartHalf L f u₀)) := by
              rw [← hval_canon]
              exact ((iterPartHalf_contDiffOn Metric.isOpen_ball hf _).1.continuousOn u₀
                ⟨Metric.ball_subset_ball (by linarith) hu₀, hzero.ge⟩).tendsto.comp hrefl0
            simpa using hphi1.mul hf1
          · rw [if_neg hj]
            have hev0 : (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) =ᶠ[nhdsWithin u₀ sNeg]
                (fun u => (Nat.choose (L.count 0) j : ℝ) * r⁻¹ ^ j *
                  iteratedDeriv j seeleyCutoff (-((2 : ℝ) ^ k) * u 0 / r) *
                  iterPartHalf (canonList (L.count 0 - j) L) f (reflCoord n k u)) := by
              filter_upwards [harg0.eventually
                (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 2 by norm_num))] with u hu
              have habs : |-((2 : ℝ) ^ k) * u 0 / r| < 1 / 2 := by
                have hd : dist (-((2 : ℝ) ^ k) * u 0 / r) 0 < 1 / 2 := hu
                rwa [Real.dist_eq, sub_zero] at hd
              rw [seeleyCutoff_iterDeriv_zero_near (by omega) habs]; ring
            exact tendsto_const_nhds.congr' hev0
        have hsum_val : (∑ j ∈ Finset.range (L.count 0 + 1),
            if j = 0 then iterPartHalf L f u₀ else 0) = iterPartHalf L f u₀ := by
          simp
        have hcm := hsum_lim.const_mul (seeleyWeight k * (-(2 : ℝ) ^ k) ^ (L.count 0))
        rwa [hsum_val] at hcm
      · filter_upwards [self_mem_nhdsWithin] with u hu k
        rw [Real.norm_eq_abs]; exact hML u hu.1 hu.2 k
    refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
    rcases Metric.continuousWithinAt_iff.mp (hcont_pos u₀ hu₀_mem) ε hε with ⟨δ₁, hδ₁, h₁⟩
    rcases Metric.tendsto_nhdsWithin_nhds.mp hneg_lim ε hε with ⟨δ₂, hδ₂, h₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hdu => ?_⟩
    rw [hDu₀]
    by_cases hu0 : 0 ≤ u 0
    · rw [show seeleyD r f L u = iterPartHalf L f u from if_pos hu0]
      exact h₁ ⟨hu, hu0⟩ (hdu.trans_le (min_le_left _ _))
    · rw [show seeleyD r f L u = ∑' k : ℕ, seeleyTerm r f L k u from if_neg hu0]
      exact h₂ ⟨hu, not_le.mp hu0⟩ (hdu.trans_le (min_le_right _ _))
  · have hopen : IsOpen (U ∩ {u : EuclideanSpace ℝ (Fin n) | 0 < u 0}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous)
    have hnhds_u₀ : U ∩ halfSpace n ∈ nhds u₀ :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds hu₀) (halfSpace_nhds hpos)
    have hca : ContinuousAt (iterPartHalf L f) u₀ :=
      (hcont_pos u₀ ⟨hu₀, hpos.le⟩).continuousAt hnhds_u₀
    have heq : seeleyD r f L =ᶠ[nhds u₀] iterPartHalf L f := by
      filter_upwards [hopen.mem_nhds ⟨hu₀, hpos⟩] with u hu
      have hu0 : 0 ≤ u 0 := le_of_lt hu.2
      exact if_pos hu0
    exact (hca.congr heq.symm).continuousWithinAt

/-- Seeley's half-space smooth extension theorem on `EuclideanSpace ℝ (Fin n)`. -/
private lemma seeley_extend_real (n : ℕ) [NeZero n] (p : EuclideanSpace ℝ (Fin n))
    (hp0 : p 0 = 0) {r : ℝ} (hr : 0 < r) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball p (2 * r) ∩ halfSpace n)) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ g (Metric.ball p r) ∧
      ∀ u ∈ Metric.ball p r, 0 ≤ u 0 → g u = f u := by
  let U₂ := Metric.ball p (2 * r)
  let U := Metric.ball p r
  let D : List (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := seeleyD r f
  have hD_cont : ∀ L : List (Fin n), ContinuousOn (D L) U := seeleyD_continuousOn hp0 hr hf
  have hD_deriv_ne0 : ∀ L : List (Fin n), ∀ u ∈ U, u 0 ≠ 0 → ∀ i : Fin n,
      HasDerivAt (fun t : ℝ => D L (u + t • stdVec n i)) (D (i :: L) u) 0 := by
    intro L u hu hne i
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rcases Metric.isOpen_iff.mp Metric.isOpen_ball u hu with ⟨δ₁, hδ₁, hball₁⟩
      let δ := min (δ₁ / 2) (-u 0 / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hmem : ∀ t ∈ Set.Ioo (-δ) δ,
          u + t • stdVec n i ∈ U ∧ (u + t • stdVec n i) 0 < 0 := by
        intro t ht
        have habs : |t| < δ := abs_lt.mpr ht
        refine ⟨hball₁ ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            stdVec_norm, mul_one, Real.norm_eq_abs]
          linarith [min_le_left (δ₁ / 2) (-u 0 / 2)]
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdVec_apply,
            mul_ite, mul_one, mul_zero]
          have htr : t < -u 0 / 2 := ht.2.trans_le (min_le_right _ _)
          split_ifs <;> linarith
      rcases seeleyTerm_bound hp0 hr hf (i :: L) with ⟨M', _, hM'⟩
      rcases seeleyTerm_bound hp0 hr hf L with ⟨M₀, _, hM₀⟩
      have h0mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
      have hsum0 : Summable (fun k : ℕ => seeleyTerm r f L k (u + (0 : ℝ) • stdVec n i)) := by
        simp only [zero_smul, add_zero]
        exact (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
          (fun k => hM₀ u hu hneg k)
          ((seeleyWeight_summable (L.count 0)).mul_left M₀)).of_abs
      have htsum_d : HasDerivAt
          (fun t : ℝ => ∑' k : ℕ, seeleyTerm r f L k (u + t • stdVec n i))
          (∑' k : ℕ, seeleyTerm r f (i :: L) k u) 0 := by
        let G : ℕ → ℝ → ℝ := fun k t => seeleyTerm r f L k (u + t • stdVec n i)
        let G' : ℕ → ℝ → ℝ := fun k t => seeleyTerm r f (i :: L) k (u + t • stdVec n i)
        let maj : ℕ → ℝ := fun k =>
          M' * (|seeleyWeight k| * ((2 : ℝ) ^ k) ^ ((i :: L).count 0))
        have hmaj : Summable maj :=
          (seeleyWeight_summable ((i :: L).count 0)).mul_left M'
        have hGd : ∀ k : ℕ, ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt (G k) (G' k t) t := by
          intro k t ht
          have hd := seeleyTerm_deriv hp0 hr hf L (hmem t ht).1 (hmem t ht).2 i k
          have hsub_d : HasDerivAt (fun s : ℝ => s - t) 1 t := by
            simpa using (hasDerivAt_id t).sub_const t
          have hd' : HasDerivAt (fun s : ℝ => seeleyTerm r f L k
              (u + t • stdVec n i + s • stdVec n i)) (G' k t) (t - t) := by
            simpa [G', sub_self] using hd
          have hc := HasDerivAt.comp t (h := fun s : ℝ => s - t) hd' hsub_d
          have hfn : ((fun s : ℝ => seeleyTerm r f L k
              (u + t • stdVec n i + s • stdVec n i)) ∘ (fun s : ℝ => s - t)) = G k := by
            ext s; dsimp [G, Function.comp_apply]; congr 1; rw [add_assoc, ← add_smul]; simp
          rw [hfn, mul_one] at hc; exact hc
        have hGb : ∀ k : ℕ, ∀ t ∈ Set.Ioo (-δ) δ, ‖G' k t‖ ≤ maj k := fun k t ht => by
          rw [Real.norm_eq_abs]; exact hM' _ (hmem t ht).1 (hmem t ht).2 k
        have hres := hasDerivAt_tsum_of_isPreconnected hmaj isOpen_Ioo isPreconnected_Ioo
          hGd hGb h0mem hsum0 h0mem
        have hG'0 : (fun k => G' k 0) = (fun k => seeleyTerm r f (i :: L) k u) := by
          ext k; simp [G']
        rwa [hG'0] at hres
      have heq : (fun t : ℝ => D L (u + t • stdVec n i)) =ᶠ[nhds 0]
          (fun t : ℝ => ∑' k : ℕ, seeleyTerm r f L k (u + t • stdVec n i)) := by
        filter_upwards [Ioo_mem_nhds (show -δ < 0 by linarith) hδ] with t ht
        exact if_neg (not_le.mpr (hmem t ht).2)
      rw [show D (i :: L) u = ∑' k : ℕ, seeleyTerm r f (i :: L) k u from
        if_neg (not_le.mpr hneg)]
      exact htsum_d.congr_of_eventuallyEq heq
    · have hw_nhds : U₂ ∩ halfSpace n ∈ nhds u :=
        Filter.inter_mem
          (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hu))
          (halfSpace_nhds hpos)
      have hcd := ((iterPartHalf_contDiffOn Metric.isOpen_ball hf L).1).contDiffAt hw_nhds
      have hfd0 : HasFDerivAt (iterPartHalf L f) (fderiv ℝ (iterPartHalf L f) u)
          (u + (0 : ℝ) • stdVec n i) := by
        simpa using (hcd.differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => u + t • stdVec n i) (stdVec n i) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (stdVec n i) |>.const_add u
      have h1 : HasDerivAt (fun t : ℝ => iterPartHalf L f (u + t • stdVec n i))
          (iterPartHalf (i :: L) f u) 0 := by
        have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd0 hline
        have hfeq : fderiv ℝ (iterPartHalf L f) u (stdVec n i) = iterPartHalf (i :: L) f u := by
          change _ = partDerivHalf i (iterPartHalf L f) u
          rw [(iterPartHalf_contDiffOn Metric.isOpen_ball hf L).2 u
            ⟨Metric.ball_subset_ball (by linarith) hu, hpos.le⟩ i,
            fderivWithin_of_mem_nhds hw_nhds]
        rwa [hfeq] at hc
      have h0c : Continuous (fun t : ℝ => (u + t • stdVec n i) 0) :=
        (EuclideanSpace.proj 0).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))
      have h0p : 0 < (u + (0 : ℝ) • stdVec n i) 0 := by simpa using hpos
      have heq : (fun t : ℝ => D L (u + t • stdVec n i)) =ᶠ[nhds 0]
          (fun t : ℝ => iterPartHalf L f (u + t • stdVec n i)) := by
        filter_upwards [(h0c.continuousAt (x := 0)).eventually (Ioi_mem_nhds h0p)] with t ht
        exact if_pos (le_of_lt ht)
      rw [show D (i :: L) u = iterPartHalf (i :: L) f u from if_pos hpos.le]
      exact h1.congr_of_eventuallyEq heq
  have hD_deriv : ∀ L : List (Fin n), ∀ u ∈ U, ∀ i : Fin n,
      HasDerivAt (fun t : ℝ => D L (u + t • stdVec n i)) (D (i :: L) u) 0 := by
    intro L u hu i
    by_cases hu0 : u 0 = 0
    · by_cases hi : i = 0
      · subst hi
        rcases Metric.isOpen_iff.mp Metric.isOpen_ball u hu with ⟨δ, hδ, hball⟩
        have hmemU : ∀ t ∈ Set.Ioo (-δ) δ, u + t • stdVec n 0 ∈ U := fun t ht => by
          refine hball ?_
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            stdVec_norm, mul_one, Real.norm_eq_abs, abs_lt]
          exact ht
        have hline_c : Continuous (fun t : ℝ => u + t • stdVec n 0) :=
          continuous_const.add (continuous_id.smul continuous_const)
        rw [show D (0 :: L) u = D (0 :: L) (u + (0 : ℝ) • stdVec n 0) by simp]
        refine hasDerivAt_of_continuous_and_tendsto
          (h := fun t => D L (u + t • stdVec n 0))
          (h' := fun t => D (0 :: L) (u + t • stdVec n 0)) hδ
          ((hD_cont L).comp hline_c.continuousOn hmemU)
          (fun t ht hne => ?_)
          (by
            have hca := ((hD_cont (0 :: L)) u hu).continuousAt (Metric.isOpen_ball.mem_nhds hu)
            have hlt0 : Filter.Tendsto (fun t : ℝ => u + t • stdVec n 0) (nhds 0) (nhds u) := by
              simpa using (hline_c.continuousAt (x := 0)).tendsto
            have hc : Filter.Tendsto (fun t : ℝ => D (0 :: L) (u + t • stdVec n 0))
                (nhds 0) (nhds (D (0 :: L) u)) := hca.tendsto.comp hlt0
            rwa [zero_smul, add_zero])
        have h0t : (u + t • stdVec n 0) 0 ≠ 0 := by
          simpa [hu0, stdVec_apply] using hne
        have hd := hD_deriv_ne0 L (u + t • stdVec n 0) (hmemU t ht) h0t 0
        have hsub_t : HasDerivAt (fun s : ℝ => s - t) 1 t := by
          simpa using (hasDerivAt_id t).sub_const t
        have hd' : HasDerivAt (fun s : ℝ => D L (u + t • stdVec n 0 + s • stdVec n 0))
            (D (0 :: L) (u + t • stdVec n 0)) (t - t) := by simpa [sub_self] using hd
        have hc := HasDerivAt.comp t (h := fun s : ℝ => s - t) hd' hsub_t
        have hfn : ((fun s : ℝ => D L (u + t • stdVec n 0 + s • stdVec n 0)) ∘
            (fun s : ℝ => s - t)) = (fun s : ℝ => D L (u + s • stdVec n 0)) := by
          ext s; dsimp [Function.comp_apply]; congr 1; rw [add_assoc, ← add_smul]; simp
        rw [hfn, mul_one] at hc; exact hc
      · rcases Metric.isOpen_iff.mp Metric.isOpen_ball u hu with ⟨δ, hδ, hball⟩
        have h0t : ∀ t : ℝ, (u + t • stdVec n i) 0 = 0 := fun t => by
          simp [hu0, stdVec_apply, Ne.symm hi]
        have heq : ∀ t ∈ Metric.ball (0 : ℝ) δ,
            D L (u + t • stdVec n i) = iterPartHalf L f (u + t • stdVec n i) :=
          fun t _ => if_pos (h0t t).ge
        have hDu : D (i :: L) u = iterPartHalf (i :: L) f u := if_pos hu0.ge
        rw [hDu]
        change HasDerivAt _ (partDerivHalf i (iterPartHalf L f) u) 0
        have hu₂ : u ∈ U₂ ∩ halfSpace n :=
          ⟨Metric.ball_subset_ball (by linarith) hu, hu0.ge⟩
        have hfd0 : HasFDerivWithinAt (iterPartHalf L f)
            (fderivWithin ℝ (iterPartHalf L f) (U₂ ∩ halfSpace n) u)
            (U₂ ∩ halfSpace n) (u + (0 : ℝ) • stdVec n i) := by
          simpa using (((iterPartHalf_contDiffOn Metric.isOpen_ball hf L).1).differentiableOn
            (by simp) u hu₂).hasFDerivWithinAt
        have hmaps : Set.MapsTo (fun t : ℝ => u + t • stdVec n i)
            (Metric.ball 0 δ) (U₂ ∩ halfSpace n) := fun t ht => by
          refine ⟨Metric.ball_subset_ball (by linarith) (hball ?_), (h0t t).ge⟩
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, stdVec_norm, mul_one]
          simpa [Metric.mem_ball, dist_zero_right] using ht
        have hline : HasDerivWithinAt (fun t : ℝ => u + t • stdVec n i)
            (stdVec n i) (Metric.ball 0 δ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdVec n i)
            |>.const_add u).hasDerivWithinAt
        have hcomp : HasDerivWithinAt (fun t : ℝ => iterPartHalf L f (u + t • stdVec n i))
            (fderivWithin ℝ (iterPartHalf L f) (U₂ ∩ halfSpace n) u (stdVec n i))
            (Metric.ball 0 δ) 0 :=
          HasFDerivWithinAt.comp_hasDerivWithinAt (x := (0 : ℝ)) hfd0 hline hmaps
        have hda := hcomp.hasDerivAt (Metric.ball_mem_nhds 0 hδ)
        rw [(iterPartHalf_contDiffOn Metric.isOpen_ball hf L).2 u hu₂ i]
        exact hda.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) heq)
    · exact hD_deriv_ne0 L u hu hu0 i
  exact ⟨D [], contDiffOn_of_all_partDeriv Metric.isOpen_ball D hD_cont hD_deriv,
    fun u _ hu0 => if_pos hu0⟩

/-- Unified local `C^∞` extension from `ball p (2*r) ∩ halfSpace n` to `ball p r` whenever
either `p 0 = 0` or `2 * r ≤ p 0`. -/
private lemma local_extend_vec (n : ℕ) [NeZero n]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (p : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (hp : p 0 = 0 ∨ 2 * r ≤ p 0)
    {f : EuclideanSpace ℝ (Fin n) → V}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball p (2 * r) ∩ halfSpace n)) :
    ∃ g : EuclideanSpace ℝ (Fin n) → V,
      ContDiffOn ℝ ∞ g (Metric.ball p r) ∧
      ∀ u ∈ Metric.ball p r, 0 ≤ u 0 → g u = f u := by
  rcases hp with hp0 | hppos
  · let b := Module.finBasis ℝ V
    let e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := b.equivFun.toContinuousLinearEquiv
    have hef : ContDiffOn ℝ ∞ (fun u => e (f u)) (Metric.ball p (2 * r) ∩ halfSpace n) :=
      e.contDiff.comp_contDiffOn hf
    have hcoord : ∀ i : Fin (Module.finrank ℝ V), ∃ gi : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ∞ gi (Metric.ball p r) ∧
        ∀ u ∈ Metric.ball p r, 0 ≤ u 0 → gi u = e (f u) i := fun i =>
      seeley_extend_real n p hp0 hr (contDiffOn_pi.mp hef i)
    choose g hg_cd hg_eq using hcoord
    refine ⟨fun u => e.symm (fun i => g i u),
      e.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hg_cd),
      fun u hu hu0 => ?_⟩
    dsimp only
    have hfg : (fun i => g i u) = e (f u) := funext fun i => hg_eq i u hu hu0
    rw [hfg, e.symm_apply_apply]
  · refine ⟨f, hf.mono fun u hu => ⟨Metric.ball_subset_ball (by linarith) hu, ?_⟩,
      fun _ _ _ => rfl⟩
    change 0 ≤ u 0
    have h1 : |u 0 - p 0| ≤ ‖u - p‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - p) 0
    have h2 : ‖u - p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    linarith [(abs_le.mp (h1.trans h2.le)).1]

/-! ### Section 2: Boundary straightening, smooth extension, reflection, and 1-forms on the double -/

private noncomputable def cleOfInjective {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hinj : Function.Injective L) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv

private lemma cleOfInjective_apply {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hinj : Function.Injective L) (v : EuclideanSpace ℝ (Fin n)) :
    cleOfInjective L hinj v = L v := rfl

private lemma injective_of_comp_close {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : ‖(e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp L -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ < (1 / 2 : ℝ)) :
    Function.Injective L := by
  intro v₁ v₂ heq
  let v := v₁ - v₂
  have hLv : L v = 0 := by simp [v, heq]
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp L -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hv_eq : B v = -v := by simp [B, hLv]
  have hnorm : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
    calc ‖v‖ = ‖-v‖ := (norm_neg v).symm
      _ = ‖B v‖ := by rw [hv_eq]
      _ ≤ ‖B‖ * ‖v‖ := ContinuousLinearMap.le_opNorm B v
      _ ≤ (1 / 2 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right h.le (norm_nonneg v)
  have hv0 : ‖v‖ = 0 := le_antisymm (by linarith) (norm_nonneg v)
  exact sub_eq_zero.mp (norm_eq_zero.mp hv0)

/-- Smooth inverse function theorem on a ball for a `C^∞` map with injective derivative. -/
private lemma smooth_local_diffeo {n : ℕ} [NeZero n]
    {u₀ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} (hr₁ : 0 < r₁)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hψ : ContDiffOn ℝ ∞ ψ (Metric.ball u₀ r₁))
    (hinj : Function.Injective (fderiv ℝ ψ u₀)) :
    ∃ (r₂ : ℝ) (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
      0 < r₂ ∧ r₂ ≤ r₁ ∧
      Metric.ball u₀ r₂ ⊆ φ.source ∧
      (∀ u ∈ Metric.ball u₀ r₂, φ u = ψ u) ∧
      ContDiffOn ℝ ∞ φ.symm (φ '' Metric.ball u₀ r₂) := by
  let En := EuclideanSpace ℝ (Fin n)
  let e₀ := cleOfInjective (fderiv ℝ ψ u₀) hinj
  have hcd₀ : ContDiffAt ℝ ∞ ψ u₀ := hψ.contDiffAt (Metric.ball_mem_nhds u₀ hr₁)
  have hfd₀ : HasFDerivAt ψ (e₀ : En →L[ℝ] En) u₀ :=
    (hcd₀.differentiableAt (by simp)).hasFDerivAt
  have hstr₀ : HasStrictFDerivAt ψ (e₀ : En →L[ℝ] En) u₀ :=
    hcd₀.hasStrictFDerivAt' hfd₀ (by norm_num)
  let φ := hstr₀.toOpenPartialHomeomorph ψ
  have hu₀_src : u₀ ∈ φ.source := hstr₀.mem_toOpenPartialHomeomorph_source
  let Fdiff : En → (En →L[ℝ] En) := fun u =>
    (e₀.symm : En →L[ℝ] En).comp (fderiv ℝ ψ u) - ContinuousLinearMap.id ℝ En
  have hfd_cont : ContinuousAt Fdiff u₀ := by
    have h1 : ContinuousAt (fderiv ℝ ψ) u₀ :=
      (hcd₀.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).continuousAt
    exact ((ContinuousLinearMap.compL ℝ En En En
      (e₀.symm : En →L[ℝ] En)).continuous.continuousAt.comp h1).sub continuousAt_const
  have hfd_at0 : Fdiff u₀ = 0 := by
    ext v
    have happ : e₀ (e₀.symm (fderiv ℝ ψ u₀ v)) = e₀ v := by
      rw [e₀.apply_symm_apply]; rfl
    simp [Fdiff, e₀.injective happ]
  have hev : ∀ᶠ u in nhds u₀,
      u ∈ Metric.ball u₀ r₁ ∧ u ∈ φ.source ∧ ‖Fdiff u‖ < (1 / 2 : ℝ) := by
    refine Filter.inter_mem (Metric.ball_mem_nhds u₀ hr₁)
      (Filter.inter_mem (φ.open_source.mem_nhds hu₀_src) ?_)
    have hball0 : Metric.ball (Fdiff u₀) (1 / 2) ∈ nhds (Fdiff u₀) :=
      Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [hfd_cont.eventually hball0] with u hu
    have hd : dist (Fdiff u) (Fdiff u₀) < 1 / 2 := hu
    rwa [hfd_at0, dist_zero_right] at hd
  rcases Metric.mem_nhds_iff.mp hev with ⟨r₂, hr₂, hsub⟩
  have hr₂_le : r₂ ≤ r₁ := by
    by_contra hgt
    have hr₁_lt : r₁ < r₂ := lt_of_not_ge hgt
    have hv : u₀ + r₁ • stdVec n 0 ∈ Metric.ball u₀ r₂ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, stdVec_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos hr₁]
      exact hr₁_lt
    have hv1 := (hsub hv).1
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, stdVec_norm, mul_one,
      Real.norm_eq_abs, abs_of_pos hr₁] at hv1
    exact lt_irrefl r₁ hv1
  refine ⟨r₂, φ, hr₂, hr₂_le, fun u hu => (hsub hu).2.1, fun _ _ => rfl, ?_⟩
  intro w hw
  rcases hw with ⟨u, hu, rfl⟩
  have hu_all := hsub hu
  have hcdu : ContDiffAt ℝ ∞ ψ u := hψ.contDiffAt (Metric.isOpen_ball.mem_nhds hu_all.1)
  let eu := cleOfInjective (fderiv ℝ ψ u) (injective_of_comp_close e₀ _ hu_all.2.2)
  have hfdu : HasFDerivAt ψ (eu : En →L[ℝ] En) u :=
    (hcdu.differentiableAt (by simp)).hasFDerivAt
  have hstru : HasStrictFDerivAt ψ (eu : En →L[ℝ] En) u :=
    hcdu.hasStrictFDerivAt' hfdu (by norm_num)
  let linv : En → En := hstru.localInverse ψ eu u
  have hinv_cd : ContDiffAt ℝ ∞ linv (ψ u) :=
    hcdu.to_localInverse hfdu (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have heq : linv =ᶠ[nhds (φ u)] φ.symm := by
    have hφu : φ u ∈ φ.target := φ.map_source hu_all.2.1
    have h1 : ∀ᶠ z in nhds (ψ u), linv z ∈ φ.source := by
      have hca : ContinuousAt linv (ψ u) := hinv_cd.continuousAt
      have hlu : linv (ψ u) = u := hstru.localInverse_apply_image
      refine hca.eventually ?_
      rw [hlu]; exact φ.open_source.mem_nhds hu_all.2.1
    filter_upwards [φ.open_target.mem_nhds hφu, h1, hstru.eventually_right_inverse]
      with z _ hsrc hri
    have hz : φ (linv z) = z := hri
    exact (congrArg φ.symm hz ▸ φ.left_inv hsrc).symm
  exact (hinv_cd.congr_of_eventuallyEq heq.symm).contDiffWithinAt

/-- Local boundary-straightening chart data around `x : M` in a Riemannian double `Mtilde`. -/
private structure StraightChart {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (boundaryModel n) ∞ M]
    {gM : RiemannianMetric (boundaryModel n) M}
    {Mtilde : Type} [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {gtilde : RiemannianMetric (interiorModel n) Mtilde}
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde) (x : M) where
  W : Set Mtilde
  r : ℝ
  coord : Mtilde → EuclideanSpace ℝ (Fin n)
  isOpen_W : IsOpen W
  mem_W : dbl.embed₁ x ∈ W
  r_pos : 0 < r
  center_cond : extChartAt (boundaryModel n) x x 0 = 0 ∨
    2 * r ≤ extChartAt (boundaryModel n) x x 0
  ball_sub_target : Metric.ball (extChartAt (boundaryModel n) x x) (4 * r) ∩ halfSpace n ⊆
    (extChartAt (boundaryModel n) x).target
  smooth_coord : ContMDiffOn (interiorModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ coord W
  coord_mem : ∀ q ∈ W, coord q ∈ Metric.ball (extChartAt (boundaryModel n) x x) r
  embed_mem : ∀ y : M, dbl.embed₁ y ∈ W →
    y ∈ (extChartAt (boundaryModel n) x).source ∧
    extChartAt (boundaryModel n) x y ∈
      Metric.ball (extChartAt (boundaryModel n) x x) r ∩ halfSpace n ∧
    coord (dbl.embed₁ y) = extChartAt (boundaryModel n) x y

private lemma exists_straightChart {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {gM : RiemannianMetric (boundaryModel n) M}
    {Mtilde : Type} [TopologicalSpace Mtilde] [T2Space Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {gtilde : RiemannianMetric (interiorModel n) Mtilde}
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde) (x : M) :
    Nonempty (StraightChart dbl x) := by
  let eM := extChartAt (boundaryModel n) x
  let eT := extChartAt (interiorModel n) (dbl.embed₁ x)
  let u₀ := eM x
  have hu₀_mem : u₀ ∈ eM.target := mem_extChartAt_target x
  have hu₀_half : u₀ ∈ halfSpace n := by
    rw [← halfSpace_eq_range]; exact extChartAt_target_subset_range x hu₀_mem
  have hpre_nhds : eM.target ∩ eM.symm ⁻¹' (dbl.embed₁ ⁻¹' eT.source) ∈
      nhdsWithin u₀ (halfSpace n) := by
    rw [← halfSpace_eq_range]
    refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
    have h1 : dbl.embed₁ ⁻¹' eT.source ∈ nhds (eM.symm u₀) := by
      rw [eM.left_inv (mem_extChartAt_source x)]
      exact dbl.smooth₁.continuous.continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds (dbl.embed₁ x))
    exact (continuousAt_extChartAt_symm x).continuousWithinAt.preimage_mem_nhdsWithin h1
  rcases Metric.mem_nhdsWithin_iff.mp hpre_nhds with ⟨δ₀, hδ₀, hδ₀_sub⟩
  let rA : ℝ := if u₀ 0 = 0 then δ₀ / 4 else min (δ₀ / 4) (u₀ 0 / 2)
  have hrA_pos : 0 < rA := by
    dsimp [rA]
    split_ifs with h0
    · linarith
    · have hp : 0 < u₀ 0 := lt_of_le_of_ne hu₀_half (Ne.symm h0)
      exact lt_min (by linarith) (by linarith)
  have hrA_cond : u₀ 0 = 0 ∨ 2 * rA ≤ u₀ 0 := by
    by_cases h0 : u₀ 0 = 0
    · exact Or.inl h0
    · right
      have : rA ≤ u₀ 0 / 2 := by simp [rA, h0]
      linarith
  have h4rA_sub : Metric.ball u₀ (4 * rA) ∩ halfSpace n ⊆
      eM.target ∩ eM.symm ⁻¹' (dbl.embed₁ ⁻¹' eT.source) := by
    have h4 : 4 * rA ≤ δ₀ := by
      dsimp [rA]; split_ifs <;> [linarith; linarith [min_le_left (δ₀ / 4) (u₀ 0 / 2)]]
    exact fun u hu => hδ₀_sub ⟨Metric.ball_subset_ball h4 hu.1, hu.2⟩
  have hrA_sub : Metric.ball u₀ (2 * rA) ∩ halfSpace n ⊆
      eM.target ∩ eM.symm ⁻¹' (dbl.embed₁ ⁻¹' eT.source) :=
    fun u hu => h4rA_sub ⟨Metric.ball_subset_ball (by linarith) hu.1, hu.2⟩
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := eT ∘ dbl.embed₁ ∘ eM.symm
  have hψ_smooth : ContDiffOn ℝ ∞ ψ (Metric.ball u₀ (2 * rA) ∩ halfSpace n) := by
    have h1 : ContMDiffOn (interiorModel n) (boundaryModel n) ∞ eM.symm
        (Metric.ball u₀ (2 * rA) ∩ halfSpace n) :=
      (contMDiffOn_extChartAt_symm x).mono fun u hu => (hrA_sub hu).1
    have h2 : ContMDiffOn (interiorModel n) (interiorModel n) ∞ (dbl.embed₁ ∘ eM.symm)
        (Metric.ball u₀ (2 * rA) ∩ halfSpace n) :=
      dbl.smooth₁.comp_contMDiffOn h1
    have h3 : ContMDiffOn (interiorModel n) (interiorModel n) ∞ ψ
        (Metric.ball u₀ (2 * rA) ∩ halfSpace n) :=
      (contMDiffOn_extChartAt (I := interiorModel n) (x := dbl.embed₁ x)).comp h2
        fun u hu => by simpa [eT] using (hrA_sub hu).2
    exact contMDiffOn_iff_contDiffOn.mp h3
  rcases local_extend_vec n u₀ hrA_pos hrA_cond hψ_smooth with ⟨ψtilde, hψt_cd, hψt_eq⟩
  have hfd_eq : ∀ v : EuclideanSpace ℝ (Fin n),
      (fderiv ℝ ψtilde u₀ v : EuclideanSpace ℝ (Fin n)) =
        (mfderiv (boundaryModel n) (interiorModel n) dbl.embed₁ x v : EuclideanSpace ℝ (Fin n)) := by
    intro v
    have hmd : MDifferentiableAt (boundaryModel n) (interiorModel n) dbl.embed₁ x :=
      (dbl.smooth₁.contMDiffAt (x := x)).mdifferentiableAt (by simp)
    have huniq : UniqueDiffWithinAt ℝ (Set.range (boundaryModel n)) u₀ :=
      (boundaryModel n).uniqueDiffOn u₀ (by rwa [halfSpace_eq_range])
    have hhas : HasFDerivWithinAt ψtilde (fderiv ℝ ψtilde u₀)
        (Set.range (boundaryModel n)) u₀ :=
      ((hψt_cd.contDiffAt (Metric.ball_mem_nhds u₀ hrA_pos)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hhas_ψ : HasFDerivWithinAt (writtenInExtChartAt (boundaryModel n) (interiorModel n)
        x dbl.embed₁) (fderiv ℝ ψtilde u₀) (Set.range (boundaryModel n)) u₀ := by
      refine hhas.congr_of_eventuallyEq ?_
        (hψt_eq u₀ (Metric.mem_ball_self hrA_pos) hu₀_half).symm
      rw [halfSpace_eq_range]
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds u₀ hrA_pos),
        self_mem_nhdsWithin] with u hu1 hu2
      exact (hψt_eq u hu1 hu2).symm
    simp only [mfderiv, hmd, ↓reduceIte]
    exact DFunLike.congr_fun (hhas_ψ.fderivWithin huniq).symm v
  have hinj_fd : Function.Injective (fderiv ℝ ψtilde u₀) := fun v₁ v₂ h => by
    apply dbl.immersion₁ x
    have h12 : (mfderiv (boundaryModel n) (interiorModel n) dbl.embed₁ x v₁ :
        EuclideanSpace ℝ (Fin n)) =
      (mfderiv (boundaryModel n) (interiorModel n) dbl.embed₁ x v₂ :
        EuclideanSpace ℝ (Fin n)) := by
      rw [← hfd_eq v₁, ← hfd_eq v₂, h]
    exact h12
  rcases smooth_local_diffeo hrA_pos hψt_cd hinj_fd with
    ⟨r₂, φ, hr₂, hr₂_le, hφ_src, hφ_eq, hφ_symm⟩
  have hφu₀ : φ u₀ = eT (dbl.embed₁ x) := by
    rw [hφ_eq u₀ (Metric.mem_ball_self hr₂),
      hψt_eq u₀ (Metric.mem_ball_self hrA_pos) hu₀_half]
    simp [ψ, u₀, eM.left_inv (mem_extChartAt_source x)]
  let r₀ : ℝ := r₂ / 2
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt2 : r₀ < r₂ := by dsimp [r₀]; linarith
  have h4r₀_le : 4 * r₀ ≤ 4 * rA := by dsimp [r₀]; linarith
  have hr₀_cond : u₀ 0 = 0 ∨ 2 * r₀ ≤ u₀ 0 :=
    hrA_cond.imp id fun h => by linarith
  let U_M : Set M := eM.source ∩ eM ⁻¹' Metric.ball u₀ r₀
  have hUM_open : IsOpen U_M :=
    (continuousOn_extChartAt x).isOpen_inter_preimage
      (isOpen_extChartAt_source x) Metric.isOpen_ball
  have hx_UM : x ∈ U_M := ⟨mem_extChartAt_source x, Metric.mem_ball_self hr₀_pos⟩
  have himg_open : IsOpen (φ '' Metric.ball u₀ r₀) :=
    φ.isOpen_image_of_subset_source Metric.isOpen_ball
      (fun u hu => hφ_src (Metric.ball_subset_ball hr₀_lt2.le hu))
  let W_raw : Set Mtilde := eT.source ∩ eT ⁻¹' (φ '' Metric.ball u₀ r₀)
  have hWraw_open : IsOpen W_raw :=
    (continuousOn_extChartAt (dbl.embed₁ x)).isOpen_inter_preimage
      (isOpen_extChartAt_source (dbl.embed₁ x)) himg_open
  have hcl_compl : IsClosed (dbl.embed₁ '' U_Mᶜ) :=
    (hUM_open.isClosed_compl.isCompact.image dbl.smooth₁.continuous).isClosed
  let W : Set Mtilde := W_raw ∩ (dbl.embed₁ '' U_Mᶜ)ᶜ
  have hW_open : IsOpen W := hWraw_open.inter hcl_compl.isOpen_compl
  have hx_W : dbl.embed₁ x ∈ W := by
    refine ⟨⟨mem_extChartAt_source (dbl.embed₁ x),
      ⟨u₀, Metric.mem_ball_self hr₀_pos, hφu₀⟩⟩, ?_⟩
    rintro ⟨y, hy, heq⟩
    exact hy (dbl.injective₁ heq ▸ hx_UM)
  let coord : Mtilde → EuclideanSpace ℝ (Fin n) := fun q => φ.symm (eT q)
  have hcoord_smooth : ContMDiffOn (interiorModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ coord W := by
    have hsymm_md : ContMDiffOn (interiorModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        φ.symm (φ '' Metric.ball u₀ r₀) :=
      contMDiffOn_iff_contDiffOn.mpr
        (hφ_symm.mono (Set.image_mono (Metric.ball_subset_ball hr₀_lt2.le)))
    have heT_md : ContMDiffOn (interiorModel n) (interiorModel n) ∞ eT W :=
      (contMDiffOn_extChartAt (I := interiorModel n) (x := dbl.embed₁ x)).mono
        fun q hq => by simpa [eT] using hq.1.1
    exact hsymm_md.comp heT_md fun q hq => hq.1.2
  have hcoord_mem : ∀ q ∈ W, coord q ∈ Metric.ball u₀ r₀ := by
    intro q hq
    rcases hq.1.2 with ⟨u, hu, heq⟩
    dsimp [coord]
    rw [← heq, φ.left_inv (hφ_src (Metric.ball_subset_ball hr₀_lt2.le hu))]
    exact hu
  refine ⟨⟨W, r₀, coord, hW_open, hx_W, hr₀_pos, hr₀_cond,
    fun u hu => (h4rA_sub ⟨Metric.ball_subset_ball h4r₀_le hu.1, hu.2⟩).1,
    hcoord_smooth, hcoord_mem, ?_⟩⟩
  intro y hy
  have hy_UM : y ∈ U_M := by
    by_contra hnot
    exact hy.2 ⟨y, hnot, rfl⟩
  have hy_half : eM y ∈ halfSpace n := by
    rw [← halfSpace_eq_range]; exact extChartAt_target_subset_range x (eM.map_source hy_UM.1)
  refine ⟨hy_UM.1, ⟨hy_UM.2, hy_half⟩, ?_⟩
  have hy_r2 : eM y ∈ Metric.ball u₀ r₂ := Metric.ball_subset_ball hr₀_lt2.le hy_UM.2
  have hy_rA : eM y ∈ Metric.ball u₀ rA := Metric.ball_subset_ball hr₂_le hy_r2
  have hφ_ey : φ (eM y) = eT (dbl.embed₁ y) := by
    rw [hφ_eq _ hy_r2, hψt_eq _ hy_rA hy_half]
    change eT (dbl.embed₁ (eM.symm (eM y))) = eT (dbl.embed₁ y)
    rw [eM.left_inv hy_UM.1]
  dsimp [coord]
  rw [← hφ_ey, φ.left_inv (hφ_src hy_r2)]; rfl

/-- Patching locally smooth functions along a smooth partition of unity on `Mtilde`. -/
private lemma smooth_patch_pou {n : ℕ} {ι : Type*}
    {Mtilde : Type} [TopologicalSpace Mtilde] [T2Space Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : ι → Set Mtilde) (hU : ∀ i, IsOpen (U i))
    (ρ : SmoothPartitionOfUnity ι (interiorModel n) Mtilde Set.univ)
    (hsub : ρ.IsSubordinate U)
    (g : ι → Mtilde → V)
    (hg : ∀ i, ContMDiffOn (interiorModel n) 𝓘(ℝ, V) ∞ (g i) (U i)) :
    ContMDiff (interiorModel n) 𝓘(ℝ, V) ∞ (fun q => ∑ᶠ i, ρ i q • g i q) := by
  have hterm : ∀ i, ContMDiff (interiorModel n) 𝓘(ℝ, V) ∞ (fun q => ρ i q • g i q) := by
    intro i q
    by_cases hq : q ∈ U i
    · exact (ρ i).contMDiff.contMDiffAt.smul
        ((hg i q hq).contMDiffAt ((hU i).mem_nhds hq))
    · have hnot : q ∉ tsupport (ρ i) := fun h => hq (hsub i h)
      have hev : (fun z => ρ i z • g i z) =ᶠ[nhds q] (fun _ : Mtilde => (0 : V)) := by
        filter_upwards [(isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hnot] with z hz
        have h0 : ρ i z = 0 := by
          by_contra hne; exact hz (subset_tsupport (ρ i) hne)
        simp [h0]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  intro q₀
  rcases ρ.locallyFinite q₀ with ⟨O, hO_nhds, hfin⟩
  let s : Finset ι := hfin.toFinset
  have hsum_cd : ContMDiff (interiorModel n) 𝓘(ℝ, V) ∞
      (fun q => ∑ i ∈ s, ρ i q • g i q) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (contMDiff_const : ContMDiff _ _ ∞ fun _ : Mtilde => (0 : V))
    | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      exact (hterm a).add ih
  have heq : (fun q => ∑ᶠ i, ρ i q • g i q) =ᶠ[nhds q₀]
      (fun q => ∑ i ∈ s, ρ i q • g i q) := by
    filter_upwards [hO_nhds] with q hq
    refine finsum_eq_sum_of_support_subset _ fun i hi => hfin.mem_toFinset.mpr ?_
    refine ⟨q, ?_, hq⟩
    intro h0; apply hi; simp [h0]
  exact hsum_cd.contMDiffAt.congr_of_eventuallyEq heq

private lemma pou_finsum_smul_const {n : ℕ} {ι : Type*}
    {Mtilde : Type} [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (ρ : SmoothPartitionOfUnity ι (interiorModel n) Mtilde Set.univ)
    (q : Mtilde) (v : V) :
    (∑ᶠ i, ρ i q • v) = v := by
  rcases ρ.locallyFinite q with ⟨O, hO, hfin⟩
  have hsupp : ∀ i, i ∉ hfin.toFinset → ρ i q = 0 := fun i hi => by
    by_contra hne
    exact hi (hfin.mem_toFinset.mpr ⟨q, hne, mem_of_mem_nhds hO⟩)
  rw [finsum_eq_sum_of_support_subset _ (fun i hi => by
      by_contra hnot; apply hi; simp [hsupp i hnot]),
    ← Finset.sum_smul,
    ← finsum_eq_sum_of_support_subset _ (fun i hi => by
      by_contra hnot; exact hi (hsupp i hnot)),
    ρ.sum_eq_one (Set.mem_univ q), one_smul]

/-- Global `C^∞` extension of any smooth vector-valued function from `M` to `Mtilde`. -/
private lemma global_smooth_extend {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {gM : RiemannianMetric (boundaryModel n) M}
    {Mtilde : Type} [TopologicalSpace Mtilde] [T2Space Mtilde]
    [SecondCountableTopology Mtilde] [CompactSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {gtilde : RiemannianMetric (interiorModel n) Mtilde}
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M → V} (hf : ContMDiff (boundaryModel n) 𝓘(ℝ, V) ∞ f) :
    ∃ ftilde : Mtilde → V,
      ContMDiff (interiorModel n) 𝓘(ℝ, V) ∞ ftilde ∧
      ∀ x : M, ftilde (dbl.embed₁ x) = f x := by
  have hsc : ∀ x : M, StraightChart dbl x := fun x => (exists_straightChart dbl x).some
  let U : Option M → Set Mtilde
    | none => (Set.range dbl.embed₁)ᶜ
    | some x => (hsc x).W
  have hU_open : ∀ o : Option M, IsOpen (U o)
    | none => (isCompact_range dbl.smooth₁.continuous).isClosed.isOpen_compl
    | some x => (hsc x).isOpen_W
  have hU_cov : ∀ q : Mtilde, q ∈ ⋃ o : Option M, U o := fun q => by
    by_cases hq : q ∈ Set.range dbl.embed₁
    · rcases hq with ⟨x, rfl⟩
      exact Set.mem_iUnion.mpr ⟨some x, (hsc x).mem_W⟩
    · exact Set.mem_iUnion.mpr ⟨none, hq⟩
  have hloc : ∀ x : M, ∃ gx : Mtilde → V,
      ContMDiffOn (interiorModel n) 𝓘(ℝ, V) ∞ gx (hsc x).W ∧
      ∀ y : M, dbl.embed₁ y ∈ (hsc x).W → gx (dbl.embed₁ y) = f y := by
    intro x
    let eM := extChartAt (boundaryModel n) x
    let u₀ := eM x
    let r₀ := (hsc x).r
    have hfloc : ContDiffOn ℝ ∞ (f ∘ eM.symm) (Metric.ball u₀ (2 * r₀) ∩ halfSpace n) := by
      have hsub : Metric.ball u₀ (2 * r₀) ∩ halfSpace n ⊆ eM.target := fun u hu =>
        (hsc x).ball_sub_target
          ⟨Metric.ball_subset_ball (by linarith [(hsc x).r_pos]) hu.1, hu.2⟩
      have hmd : ContMDiffOn (interiorModel n) 𝓘(ℝ, V) ∞ (f ∘ eM.symm)
          (Metric.ball u₀ (2 * r₀) ∩ halfSpace n) :=
        hf.comp_contMDiffOn ((contMDiffOn_extChartAt_symm x).mono hsub)
      exact contMDiffOn_iff_contDiffOn.mp hmd
    rcases local_extend_vec n u₀ (hsc x).r_pos (hsc x).center_cond hfloc with ⟨gl, hgl_cd, hgl_eq⟩
    refine ⟨gl ∘ (hsc x).coord,
      (contMDiffOn_iff_contDiffOn.mpr hgl_cd).comp (hsc x).smooth_coord (hsc x).coord_mem,
      fun y hy => ?_⟩
    rcases (hsc x).embed_mem y hy with ⟨hys, hym, hyc⟩
    dsimp
    rw [hyc, hgl_eq _ hym.1 hym.2, Function.comp_apply, eM.left_inv hys]
  choose gx hgx_cd hgx_eq using hloc
  let g : Option M → Mtilde → V
    | none => fun _ => 0
    | some x => gx x
  have hg_cd : ∀ o, ContMDiffOn (interiorModel n) 𝓘(ℝ, V) ∞ (g o) (U o)
    | none => contMDiffOn_const
    | some x => hgx_cd x
  rcases SmoothPartitionOfUnity.exists_isSubordinate (interiorModel n)
    isClosed_univ U hU_open (fun q _ => hU_cov q) with ⟨ρ, hsub⟩
  refine ⟨fun q => ∑ᶠ o, ρ o q • g o q, smooth_patch_pou U hU_open ρ hsub g hg_cd, fun y => ?_⟩
  have hterm_eq : ∀ o : Option M,
      ρ o (dbl.embed₁ y) • g o (dbl.embed₁ y) = ρ o (dbl.embed₁ y) • f y := by
    intro o
    by_cases h0 : ρ o (dbl.embed₁ y) = 0
    · simp [h0]
    · have hmem : dbl.embed₁ y ∈ U o := hsub o (subset_tsupport (ρ o) h0)
      cases o with
      | none => exact absurd ⟨y, rfl⟩ hmem
      | some x =>
        rw [show g (some x) (dbl.embed₁ y) = gx x (dbl.embed₁ y) from rfl, hgx_eq x y hmem]
  simp_rw [hterm_eq]
  exact pou_finsum_smul_const ρ (dbl.embed₁ y) (f y)

/-- Reflection of a function `f : M → V` across `∂M` to `Mtilde`. -/
private noncomputable def doubleReflect {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (boundaryModel n) ∞ M]
    {gM : RiemannianMetric (boundaryModel n) M}
    {Mtilde : Type} [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {gtilde : RiemannianMetric (interiorModel n) Mtilde}
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
    {V : Type*} (f : M → V) (q : Mtilde) : V := by
  classical
  exact if h₁ : q ∈ Set.range dbl.embed₁ then f h₁.choose
    else f (((dbl.cover ▸ Set.mem_univ q : q ∈ Set.range dbl.embed₁ ∪ Set.range dbl.embed₂)
      ).resolve_left h₁).choose

private lemma doubleReflect_embed₁ {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (boundaryModel n) ∞ M]
    {gM : RiemannianMetric (boundaryModel n) M}
    {Mtilde : Type} [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {gtilde : RiemannianMetric (interiorModel n) Mtilde}
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
    {V : Type*} (f : M → V) (x : M) :
    doubleReflect dbl f (dbl.embed₁ x) = f x := by
  classical
  have h₁ : dbl.embed₁ x ∈ Set.range dbl.embed₁ := ⟨x, rfl⟩
  simp only [doubleReflect, dif_pos h₁]
  exact congrArg f (dbl.injective₁ h₁.choose_spec)

private lemma doubleReflect_embed₂ {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (boundaryModel n) ∞ M]
    {gM : RiemannianMetric (boundaryModel n) M}
    {Mtilde : Type} [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {gtilde : RiemannianMetric (interiorModel n) Mtilde}
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
    {V : Type*} (f : M → V) (y : M) :
    doubleReflect dbl f (dbl.embed₂ y) = f y := by
  classical
  by_cases h₁ : dbl.embed₂ y ∈ Set.range dbl.embed₁
  · simp only [doubleReflect, dif_pos h₁]
    exact congrArg f (dbl.overlap h₁.choose y h₁.choose_spec).1
  · simp only [doubleReflect, dif_neg h₁]
    have h₂ : dbl.embed₂ y ∈ Set.range dbl.embed₂ :=
      (dbl.cover ▸ Set.mem_univ (dbl.embed₂ y) :
        dbl.embed₂ y ∈ Set.range dbl.embed₁ ∪ Set.range dbl.embed₂).resolve_left h₁
    exact congrArg f (dbl.injective₂ h₂.choose_spec)

private lemma doubleReflect_continuous {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {gM : RiemannianMetric (boundaryModel n) M}
    {Mtilde : Type} [TopologicalSpace Mtilde] [T2Space Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {gtilde : RiemannianMetric (interiorModel n) Mtilde}
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
    {V : Type*} [TopologicalSpace V] {f : M → V} (hf : Continuous f) :
    Continuous (doubleReflect dbl f) := by
  rw [continuous_iff_isClosed]
  intro C hC
  have hpre : doubleReflect dbl f ⁻¹' C =
      dbl.embed₁ '' (f ⁻¹' C) ∪ dbl.embed₂ '' (f ⁻¹' C) := by
    ext q
    constructor
    · intro hq
      have hcov : q ∈ Set.range dbl.embed₁ ∪ Set.range dbl.embed₂ :=
        dbl.cover ▸ Set.mem_univ q
      rcases hcov with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · left; exact ⟨x, by simpa [doubleReflect_embed₁] using hq, rfl⟩
      · right; exact ⟨y, by simpa [doubleReflect_embed₂] using hq, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · simpa [doubleReflect_embed₁] using hx
      · simpa [doubleReflect_embed₂] using hy
  rw [hpre]
  have hK : IsCompact (f ⁻¹' C) := (hC.preimage hf).isCompact
  exact (hK.image dbl.smooth₁.continuous).isClosed.union
    (hK.image dbl.smooth₂.continuous).isClosed

private lemma pos_coord_of_not_boundary {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    {y : M} (hy : ¬ (boundaryModel n).IsBoundaryPoint y) :
    0 < extChartAt (boundaryModel n) y y 0 := by
  let u := extChartAt (boundaryModel n) y y
  have hu_half : 0 ≤ u 0 := by
    have hm : u ∈ halfSpace n := by
      rw [← halfSpace_eq_range]
      exact extChartAt_target_subset_range y (mem_extChartAt_target y)
    exact hm
  refine lt_of_le_of_ne hu_half fun h0 => hy ?_
  rw [ModelWithCorners.isBoundaryPoint_iff]
  change u ∈ frontier (Set.range (boundaryModel n))
  rw [halfSpace_eq_range, frontier, Set.mem_sdiff]
  refine ⟨subset_closure hu_half, fun hint => ?_⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨ε, hε, hball⟩
  have hmem : u - (ε / 2) • stdVec n 0 ∈ Metric.ball u ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      stdVec_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hge : 0 ≤ (u - (ε / 2) • stdVec n 0) 0 := hball hmem
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, stdVec_apply, if_true, mul_one] at hge
  linarith

private lemma doubleReflect_smooth_compl {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (boundaryModel n) ∞ M]
    {gM : RiemannianMetric (boundaryModel n) M}
    {Mtilde : Type} [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {gtilde : RiemannianMetric (interiorModel n) Mtilde}
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → V} (hf : ContMDiff (boundaryModel n) 𝓘(ℝ, V) ∞ f) :
    ContMDiffOn (interiorModel n) 𝓘(ℝ, V) ∞ (doubleReflect dbl f)
      (Set.range dbl.embed₁)ᶜ := by
  intro q₀ hq₀
  have hcov : q₀ ∈ Set.range dbl.embed₁ ∪ Set.range dbl.embed₂ := dbl.cover ▸ Set.mem_univ q₀
  rcases hcov.resolve_left hq₀ with ⟨y, rfl⟩
  have hnot_bd : ¬ (boundaryModel n).IsBoundaryPoint y := fun hbd =>
    hq₀ ⟨y, dbl.agree_boundary y hbd⟩
  have hy0_pos : 0 < extChartAt (boundaryModel n) y y 0 := pos_coord_of_not_boundary hnot_bd
  let eM := extChartAt (boundaryModel n) y
  let eT := extChartAt (interiorModel n) (dbl.embed₂ y)
  let u₀ := eM y
  have hpre : eM.target ∩ eM.symm ⁻¹' (dbl.embed₂ ⁻¹' eT.source) ∈ nhds u₀ := by
    have hwithin : eM.target ∩ eM.symm ⁻¹' (dbl.embed₂ ⁻¹' eT.source) ∈
        nhdsWithin u₀ (Set.range (boundaryModel n)) := by
      refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin y) ?_
      have h1 : dbl.embed₂ ⁻¹' eT.source ∈ nhds (eM.symm u₀) := by
        rw [eM.left_inv (mem_extChartAt_source y)]
        exact dbl.smooth₂.continuous.continuousAt.preimage_mem_nhds
          (extChartAt_source_mem_nhds (dbl.embed₂ y))
      exact (continuousAt_extChartAt_symm y).continuousWithinAt.preimage_mem_nhdsWithin h1
    rw [halfSpace_eq_range, nhdsWithin_eq_nhds.mpr (halfSpace_nhds hy0_pos)] at hwithin
    exact hwithin
  rcases Metric.mem_nhds_iff.mp hpre with ⟨r₁, hr₁, hr₁_sub⟩
  let ψ₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := eT ∘ dbl.embed₂ ∘ eM.symm
  have hψ₂ : ContDiffOn ℝ ∞ ψ₂ (Metric.ball u₀ r₁) := by
    have h1 : ContMDiffOn (interiorModel n) (boundaryModel n) ∞ eM.symm (Metric.ball u₀ r₁) :=
      (contMDiffOn_extChartAt_symm y).mono fun u hu => (hr₁_sub hu).1
    have h2 : ContMDiffOn (interiorModel n) (interiorModel n) ∞ ψ₂ (Metric.ball u₀ r₁) :=
      (contMDiffOn_extChartAt (I := interiorModel n) (x := dbl.embed₂ y)).comp
        (dbl.smooth₂.comp_contMDiffOn h1) fun u hu => by simpa [eT] using (hr₁_sub hu).2
    exact contMDiffOn_iff_contDiffOn.mp h2
  have hfd_eq : ∀ v : EuclideanSpace ℝ (Fin n),
      (fderiv ℝ ψ₂ u₀ v : EuclideanSpace ℝ (Fin n)) =
        (mfderiv (boundaryModel n) (interiorModel n) dbl.embed₂ y v : EuclideanSpace ℝ (Fin n)) := by
    intro v
    have hmd : MDifferentiableAt (boundaryModel n) (interiorModel n) dbl.embed₂ y :=
      (dbl.smooth₂.contMDiffAt (x := y)).mdifferentiableAt (by simp)
    simp only [mfderiv, hmd, ↓reduceIte, halfSpace_eq_range,
      fderivWithin_of_mem_nhds (halfSpace_nhds hy0_pos)]
    rfl
  have hinj : Function.Injective (fderiv ℝ ψ₂ u₀) := fun v₁ v₂ h => by
    apply dbl.immersion₂ y
    have h12 : (mfderiv (boundaryModel n) (interiorModel n) dbl.embed₂ y v₁ :
        EuclideanSpace ℝ (Fin n)) =
      (mfderiv (boundaryModel n) (interiorModel n) dbl.embed₂ y v₂ :
        EuclideanSpace ℝ (Fin n)) := by
      rw [← hfd_eq v₁, ← hfd_eq v₂, h]
    exact h12
  rcases smooth_local_diffeo hr₁ hψ₂ hinj with ⟨r₂, φ, hr₂, hr₂_le, hφ_src, hφ_eq, hφ_symm⟩
  have hφu₀ : φ u₀ = eT (dbl.embed₂ y) := by
    rw [hφ_eq u₀ (Metric.mem_ball_self hr₂)]
    simp [ψ₂, u₀, eM.left_inv (mem_extChartAt_source y)]
  have himg_open : IsOpen (φ '' Metric.ball u₀ r₂) :=
    φ.isOpen_image_of_subset_source Metric.isOpen_ball hφ_src
  let O : Set Mtilde := eT.source ∩ eT ⁻¹' (φ '' Metric.ball u₀ r₂)
  have hO_nhds : O ∈ nhds (dbl.embed₂ y) :=
    ((continuousOn_extChartAt (dbl.embed₂ y)).isOpen_inter_preimage
      (isOpen_extChartAt_source (dbl.embed₂ y)) himg_open).mem_nhds
      ⟨mem_extChartAt_source (dbl.embed₂ y), ⟨u₀, Metric.mem_ball_self hr₂, hφu₀⟩⟩
  let loc : Mtilde → V := fun q => f (eM.symm (φ.symm (eT q)))
  have hloc_cd : ContMDiffAt (interiorModel n) 𝓘(ℝ, V) ∞ loc (dbl.embed₂ y) := by
    have h1 : ContMDiffAt (interiorModel n) (interiorModel n) ∞ eT (dbl.embed₂ y) :=
      contMDiffAt_extChartAt
    have h2 : ContMDiffAt (interiorModel n) (interiorModel n) ∞ φ.symm (eT (dbl.embed₂ y)) :=
      contMDiffAt_iff_contDiffAt.mpr
        ((hφ_symm _ ⟨u₀, Metric.mem_ball_self hr₂, hφu₀⟩).contDiffAt
          (himg_open.mem_nhds ⟨u₀, Metric.mem_ball_self hr₂, hφu₀⟩))
    have hsymm_eq : φ.symm (eT (dbl.embed₂ y)) = u₀ := by
      rw [← hφu₀, φ.left_inv (hφ_src (Metric.mem_ball_self hr₂))]
    have h3 : ContMDiffAt (interiorModel n) (boundaryModel n) ∞ eM.symm u₀ :=
      ((contMDiffOn_extChartAt_symm y).mono fun u hu => (hr₁_sub hu).1).contMDiffAt
        (Metric.ball_mem_nhds u₀ hr₁)
    have h3' : ContMDiffAt (interiorModel n) (boundaryModel n) ∞ eM.symm
        (φ.symm (eT (dbl.embed₂ y))) := by rwa [hsymm_eq]
    exact hf.contMDiffAt.comp (dbl.embed₂ y)
      (h3'.comp (dbl.embed₂ y) (h2.comp (dbl.embed₂ y) h1))
  have heq : doubleReflect dbl f =ᶠ[nhds (dbl.embed₂ y)] loc := by
    filter_upwards [hO_nhds] with q hq
    rcases hq.2 with ⟨u, hu, hφu⟩
    have hu1 : u ∈ Metric.ball u₀ r₁ := Metric.ball_subset_ball hr₂_le hu
    have hsu : φ.symm (eT q) = u := by rw [← hφu, φ.left_inv (hφ_src hu)]
    have hφ_val : eT (dbl.embed₂ (eM.symm u)) = eT q := by
      rw [← hφu, hφ_eq u hu]; rfl
    have hq_eq : dbl.embed₂ (eM.symm u) = q :=
      eT.injOn (hr₁_sub hu1).2 hq.1 hφ_val
    dsimp [loc]
    rw [hsu, ← hq_eq, doubleReflect_embed₂]
  exact (hloc_cd.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- Local coordinate tangent vector fields supported in `extChartAt (boundaryModel n) x`. -/
private lemma exists_local_coord_vectorField {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    (x : M) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball (extChartAt (boundaryModel n) x x) (4 * r) ∩ halfSpace n ⊆
      (extChartAt (boundaryModel n) x).target)
    (i : Fin n) :
    ∃ X : SmoothVectorField (boundaryModel n) M,
      ∀ y ∈ (extChartAt (boundaryModel n) x).source,
        extChartAt (boundaryModel n) x y ∈
          Metric.ball (extChartAt (boundaryModel n) x x) (2 * r) →
        mfderiv (boundaryModel n) (interiorModel n) (extChartAt (boundaryModel n) x) y (X y) =
          stdVec n i := by
  let eM := extChartAt (boundaryModel n) x
  let u₀ := eM x
  let β : ContDiffBump u₀ :=
    { rIn := 2 * r, rOut := 3 * r, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (boundaryModel n)) x
  have hbase : triv.baseSet = eM.source := by simp [triv, eM]
  let Xfun : ∀ y : M, TangentSpace (boundaryModel n) y := fun y => by
    classical
    exact if y ∈ eM.source then β (eM y) • triv.symm y (stdVec n i) else 0
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall u₀ (3 * r) ∩ halfSpace n
  have hK_sub : K ⊆ eM.target := fun u hu =>
    hsub ⟨Metric.closedBall_subset_ball (by linarith) hu.1, hu.2⟩
  have hK_img_closed : IsClosed (eM.symm '' K) := by
    have hKc : IsCompact K :=
      (isCompact_closedBall u₀ (3 * r)).inter_right
        (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous)
    exact (hKc.image_of_continuousOn
      ((continuousOn_extChartAt_symm x).mono hK_sub)).isClosed
  have hsmooth : ContMDiff (boundaryModel n) ((boundaryModel n).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun y : M => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (Xfun y)) := by
    intro y₀
    by_cases hy₀ : y₀ ∈ eM.source
    · have hy₀_c : y₀ ∈ (chartAt (EuclideanHalfSpace n) x).source := by simpa [eM] using hy₀
      have hβ_md : ContMDiffAt (boundaryModel n) 𝓘(ℝ, ℝ) ∞ (fun y => β (eM y)) y₀ :=
        (β.contDiff.contMDiff.contMDiffAt).comp y₀
          (contMDiffAt_extChartAt' (I := boundaryModel n) hy₀_c)
      have hmain : ContMDiffAt (boundaryModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
          (fun y => (β (eM y)) • stdVec n i) y₀ :=
        hβ_md.smul contMDiffAt_const
      let ty₀ := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (boundaryModel n)) y₀
      have hy₀_b : y₀ ∈ triv.baseSet := hbase ▸ hy₀
      have hy₀_tb : y₀ ∈ ty₀.baseSet := mem_baseSet_trivializationAt _ _ y₀
      have hcc_on : ContMDiffOn (boundaryModel n)
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∞
          (fun z => (triv.coordChangeL ℝ ty₀ z :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
          (triv.baseSet ∩ ty₀.baseSet) :=
        contMDiffOn_coordChangeL triv ty₀
      have hcc : ContMDiffAt (boundaryModel n)
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∞
          (fun z => (triv.coordChangeL ℝ ty₀ z :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) y₀ :=
        (hcc_on y₀ ⟨hy₀_b, hy₀_tb⟩).contMDiffAt
          ((triv.open_baseSet.inter ty₀.open_baseSet).mem_nhds ⟨hy₀_b, hy₀_tb⟩)
      rw [contMDiffAt_section y₀]
      have hev : (fun y => (ty₀ ⟨y, Xfun y⟩).2) =ᶠ[nhds y₀]
          (fun y => triv.coordChangeL ℝ ty₀ y (β (eM y) • stdVec n i)) := by
        filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy₀,
          ty₀.open_baseSet.mem_nhds hy₀_tb] with y hy hyt
        classical
        have hyb : y ∈ triv.baseSet := hbase ▸ hy
        have hX : Xfun y = β (eM y) • triv.symm y (stdVec n i) := if_pos hy
        rw [hX, (ty₀.linear ℝ hyt).map_smul, map_smul, triv.coordChangeL_apply ty₀ ⟨hyb, hyt⟩]
      exact (hcc.clm_apply hmain).congr_of_eventuallyEq hev
    · have hnotK : y₀ ∉ eM.symm '' K := by
        rintro ⟨u, hu, rfl⟩
        exact hy₀ (eM.map_target (hK_sub hu))
      have hzero_sec : ContMDiffAt (boundaryModel n) ((boundaryModel n).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
          (fun y : M => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y
            (0 : TangentSpace (boundaryModel n) y)) y₀ :=
        (contMDiffAt_section y₀).mpr (by
          let t₀ := trivializationAt (EuclideanSpace ℝ (Fin n))
            (TangentSpace (boundaryModel n)) y₀
          have hev0 : (fun y => (t₀ ⟨y, (0 : TangentSpace (boundaryModel n) y)⟩).2) =ᶠ[nhds y₀]
              (fun _ => (0 : EuclideanSpace ℝ (Fin n))) := by
            filter_upwards [t₀.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ y₀)]
              with y hy
            exact (t₀.linear ℝ hy).map_zero
          exact contMDiffAt_const.congr_of_eventuallyEq hev0)
      have hev : (fun y : M => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (Xfun y)) =ᶠ[nhds y₀]
          (fun y : M => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y 0) := by
        filter_upwards [hK_img_closed.isOpen_compl.mem_nhds hnotK] with y hy
        have hX0 : Xfun y = 0 := by
          classical
          dsimp [Xfun]
          split_ifs with hys
          · have hnot_ball : eM y ∉ Metric.closedBall u₀ (3 * r) := fun hcb => by
              have hhalf : eM y ∈ halfSpace n := by
                rw [← halfSpace_eq_range]
                exact extChartAt_target_subset_range x (eM.map_source hys)
              exact hy ⟨eM y, ⟨hcb, hhalf⟩, eM.left_inv hys⟩
            have hdist : β.rOut ≤ dist (eM y) u₀ := by
              have hgt : 3 * r < dist (eM y) u₀ := by
                simpa [Metric.mem_closedBall] using hnot_ball
              change 3 * r ≤ dist (eM y) u₀; linarith
            rw [β.zero_of_le_dist hdist, zero_smul]
          · rfl
        simp [hX0]
      exact hzero_sec.congr_of_eventuallyEq hev
  refine ⟨⟨Xfun, hsmooth⟩, fun y hys hyb => ?_⟩
  have hX : Xfun y = triv.symm y (stdVec n i) := by
    classical
    dsimp [Xfun]
    rw [if_pos hys, β.one_of_mem_closedBall (Metric.ball_subset_closedBall hyb), one_smul]
  change mfderiv (boundaryModel n) (interiorModel n) eM y (Xfun y) = stdVec n i
  rw [hX]
  have hy_base : y ∈ triv.baseSet := hbase ▸ hys
  have hys_c : y ∈ (chartAt (EuclideanHalfSpace n) x).source := by simpa [eM] using hys
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hmd : MDifferentiableAt (boundaryModel n) (interiorModel n) eM y :=
    (contMDiffAt_extChartAt' (I := boundaryModel n) (n := ∞) hys_c).mdifferentiableAt hinf
  have hmf : mfderiv (boundaryModel n) (interiorModel n) eM y (triv.symm y (stdVec n i)) =
      (triv ⟨y, triv.symm y (stdVec n i)⟩).2 := by
    simp only [mfderiv, hmd, ↓reduceIte, triv, TangentBundle.trivializationAt_apply,
      writtenInExtChartAt, eM, Function.comp_def]
    rfl
  rw [hmf, triv.apply_mk_symm hy_base]

/-- Smoothness of `q ↦ mfderiv f q (X q)` on an open subset of `Mtilde`. -/
private lemma smooth_mfderiv_apply_on {n : ℕ}
    {Mtilde : Type} [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Set Mtilde} (hW : IsOpen W)
    {f : Mtilde → V} (hf : ContMDiffOn (interiorModel n) 𝓘(ℝ, V) ∞ f W)
    (X : SmoothVectorField (interiorModel n) Mtilde) :
    ContMDiffOn (interiorModel n) 𝓘(ℝ, V) ∞
      (fun q => mfderiv (interiorModel n) 𝓘(ℝ, V) f q (X q)) W := by
  intro q₀ hq₀
  let eT := extChartAt (interiorModel n) q₀
  let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (interiorModel n)) q₀
  have hsec_cd : ContMDiffAt (interiorModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun q => (triv ⟨q, X q⟩).2) q₀ :=
    (contMDiffAt_section q₀).mp (X.contMDiff q₀)
  have hloc_open : IsOpen (eT.target ∩ eT.symm ⁻¹' W) :=
    (continuousOn_extChartAt_symm q₀).isOpen_inter_preimage (isOpen_extChartAt_target q₀) hW
  have hfloc : ContDiffOn ℝ ∞ (f ∘ eT.symm) (eT.target ∩ eT.symm ⁻¹' W) :=
    contMDiffOn_iff_contDiffOn.mp
      (hf.comp ((contMDiffOn_extChartAt_symm q₀).mono Set.inter_subset_left)
        fun _ hu => hu.2)
  have hfd_loc : ContDiffAt ℝ ∞ (fderiv ℝ (f ∘ eT.symm)) (eT q₀) :=
    ((hfloc.fderiv_of_isOpen hloc_open (by simp)).contDiffAt
      (hloc_open.mem_nhds ⟨mem_extChartAt_target q₀, by
        simpa [eT, eT.left_inv (mem_extChartAt_source q₀)] using hq₀⟩))
  have hfd_md : ContMDiffAt (interiorModel n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] V) ∞
      (fun q => fderiv ℝ (f ∘ eT.symm) (eT q)) q₀ :=
    (contMDiffAt_iff_contDiffAt.mpr hfd_loc).comp q₀
      (contMDiffAt_extChartAt (I := interiorModel n) (x := q₀))
  have happ : ContMDiffAt (interiorModel n) 𝓘(ℝ, V) ∞
      (fun q => fderiv ℝ (f ∘ eT.symm) (eT q) (triv ⟨q, X q⟩).2) q₀ :=
    hfd_md.clm_apply hsec_cd
  have heq : (fun q => mfderiv (interiorModel n) 𝓘(ℝ, V) f q (X q)) =ᶠ[nhds q₀]
      (fun q => fderiv ℝ (f ∘ eT.symm) (eT q) (triv ⟨q, X q⟩).2) := by
    filter_upwards [hW.mem_nhds hq₀,
      (isOpen_extChartAt_source (I := interiorModel n) q₀).mem_nhds
        (mem_extChartAt_source (I := interiorModel n) q₀)] with q hqW hqS
    have hfeq : f =ᶠ[nhds q] (f ∘ eT.symm) ∘ eT := by
      filter_upwards [(isOpen_extChartAt_source (I := interiorModel n) q₀).mem_nhds hqS] with z hz
      simp [Function.comp_apply, eT.left_inv hz]
    have hcomp1 : MDifferentiableAt (interiorModel n) 𝓘(ℝ, V) (f ∘ eT.symm) (eT q) :=
      ((contMDiffOn_iff_contDiffOn.mpr hfloc).contMDiffAt
        (hloc_open.mem_nhds ⟨eT.map_source hqS, by
          simpa [eT.left_inv hqS] using hqW⟩)).mdifferentiableAt (by simp)
    have hqS_c : q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) q₀).source := by simpa [eT] using hqS
    have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hcomp2 : MDifferentiableAt (interiorModel n) (interiorModel n) eT q :=
      (contMDiffAt_extChartAt' (I := interiorModel n) (n := ∞) hqS_c).mdifferentiableAt hinf
    have hmc := DFunLike.congr_fun (mfderiv_comp q hcomp1 hcomp2) (X q)
    have hfe : (show V from mfderiv (interiorModel n) 𝓘(ℝ, V) f q (X q)) =
        mfderiv (interiorModel n) 𝓘(ℝ, V) ((f ∘ eT.symm) ∘ eT) q (X q) :=
      DFunLike.congr_fun hfeq.mfderiv_eq (X q)
    change (show V from mfderiv (interiorModel n) 𝓘(ℝ, V) f q (X q)) = _
    rw [hfe, hmc, ContinuousLinearMap.comp_apply]
    have h1 : mfderiv (interiorModel n) 𝓘(ℝ, V) (f ∘ eT.symm) (eT q) =
        fderiv ℝ (f ∘ eT.symm) (eT q) := by
      rw [mfderiv_eq_fderiv]
    have h2 : mfderiv (interiorModel n) (interiorModel n) eT q (X q) = (triv ⟨q, X q⟩).2 := by
      classical
      have hm : mfderiv (interiorModel n) (interiorModel n) eT q =
          if MDifferentiableAt (interiorModel n) (interiorModel n) eT q then
            fderivWithin ℝ (writtenInExtChartAt (interiorModel n) (interiorModel n) q eT)
              (Set.range (interiorModel n)) (extChartAt (interiorModel n) q q) else 0 := rfl
      rw [hm, if_pos hcomp2]; rfl
    exact congrArg (fderiv ℝ (f ∘ eT.symm) (eT q)) h2 ▸ DFunLike.congr_fun h1 _
  exact (happ.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- Global smooth extension of a smooth `V`-valued 1-form from `M` to `Mtilde`. -/
private lemma global_extend_one_form {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {gM : RiemannianMetric (boundaryModel n) M}
    {Mtilde : Type} [TopologicalSpace Mtilde] [T2Space Mtilde]
    [SecondCountableTopology Mtilde] [CompactSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {gtilde : RiemannianMetric (interiorModel n) Mtilde}
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (eta : ∀ x : M, TangentSpace (boundaryModel n) x →ₗ[ℝ] V)
    (heta : ∀ X : SmoothVectorField (boundaryModel n) M,
      ContMDiff (boundaryModel n) 𝓘(ℝ, V) ∞ (fun x => eta x (X x))) :
    ∃ etatilde : ∀ q : Mtilde, TangentSpace (interiorModel n) q →ₗ[ℝ] V,
      (∀ Xtilde : SmoothVectorField (interiorModel n) Mtilde,
        ContMDiff (interiorModel n) 𝓘(ℝ, V) ∞ (fun q => etatilde q (Xtilde q))) ∧
      (∀ (x : M) (v : TangentSpace (boundaryModel n) x),
        etatilde (dbl.embed₁ x) (mfderiv (boundaryModel n) (interiorModel n) dbl.embed₁ x v) =
          eta x v) := by
  have hsc : ∀ x : M, StraightChart dbl x := fun x => (exists_straightChart dbl x).some
  have hloc : ∀ x : M, ∃ etax : ∀ q : Mtilde, TangentSpace (interiorModel n) q →ₗ[ℝ] V,
      (∀ Xtilde : SmoothVectorField (interiorModel n) Mtilde,
        ContMDiffOn (interiorModel n) 𝓘(ℝ, V) ∞ (fun q => etax q (Xtilde q)) (hsc x).W) ∧
      (∀ (y : M), dbl.embed₁ y ∈ (hsc x).W → ∀ v : TangentSpace (boundaryModel n) y,
        etax (dbl.embed₁ y) (mfderiv (boundaryModel n) (interiorModel n) dbl.embed₁ y v) =
          eta y v) := by
    intro x
    let eM := extChartAt (boundaryModel n) x
    let u₀ := eM x
    let r₀ := (hsc x).r
    choose Xi hXi using fun i : Fin n =>
      exists_local_coord_vectorField x (hsc x).r_pos (hsc x).ball_sub_target i
    have hci : ∀ i : Fin n, ∃ ci : EuclideanSpace ℝ (Fin n) → V,
        ContDiffOn ℝ ∞ ci (Metric.ball u₀ r₀) ∧
        ∀ u ∈ Metric.ball u₀ r₀, 0 ≤ u 0 → ci u = eta (eM.symm u) (Xi i (eM.symm u)) := by
      intro i
      have hsub : Metric.ball u₀ (2 * r₀) ∩ halfSpace n ⊆ eM.target := fun u hu =>
        (hsc x).ball_sub_target
          ⟨Metric.ball_subset_ball (by linarith [(hsc x).r_pos]) hu.1, hu.2⟩
      have hcd : ContDiffOn ℝ ∞ ((fun y => eta y (Xi i y)) ∘ eM.symm)
          (Metric.ball u₀ (2 * r₀) ∩ halfSpace n) :=
        contMDiffOn_iff_contDiffOn.mp
          ((heta (Xi i)).comp_contMDiffOn ((contMDiffOn_extChartAt_symm x).mono hsub))
      exact local_extend_vec n u₀ (hsc x).r_pos (hsc x).center_cond hcd
    choose ci hci_cd hci_eq using hci
    let dcoord : ∀ q : Mtilde, TangentSpace (interiorModel n) q →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      fun q => mfderiv (interiorModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (hsc x).coord q
    let etax : ∀ q : Mtilde, TangentSpace (interiorModel n) q →ₗ[ℝ] V := fun q =>
      { toFun := fun w => ∑ i : Fin n, (dcoord q w i) • ci i ((hsc x).coord q)
        map_add' := fun w₁ w₂ => by
          simp [map_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun a w => by
          simp [map_smul, mul_smul, Finset.smul_sum] }
    refine ⟨etax, fun Xtilde => ?_, fun y hy v => ?_⟩
    · have hmf_cd : ContMDiffOn (interiorModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
          (fun q => dcoord q (Xtilde q)) (hsc x).W :=
        smooth_mfderiv_apply_on (hsc x).isOpen_W (hsc x).smooth_coord Xtilde
      have heach : ∀ i : Fin n, ContMDiffOn (interiorModel n) 𝓘(ℝ, V) ∞
          (fun q => (dcoord q (Xtilde q) i) • ci i ((hsc x).coord q)) (hsc x).W := fun i => by
        have hproj : ContMDiffOn (interiorModel n) 𝓘(ℝ, ℝ) ∞
            (fun q => dcoord q (Xtilde q) i) (hsc x).W :=
          (EuclideanSpace.proj i).contDiff.contMDiff.comp_contMDiffOn hmf_cd
        have hci_w : ContMDiffOn (interiorModel n) 𝓘(ℝ, V) ∞
            (ci i ∘ (hsc x).coord) (hsc x).W :=
          (contMDiffOn_iff_contDiffOn.mpr (hci_cd i)).comp
            (hsc x).smooth_coord (hsc x).coord_mem
        exact hproj.smul hci_w
      have hsum : ∀ s : Finset (Fin n), ContMDiffOn (interiorModel n) 𝓘(ℝ, V) ∞
          (fun q => ∑ i ∈ s, (dcoord q (Xtilde q) i) • ci i ((hsc x).coord q)) (hsc x).W := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using (contMDiffOn_const : ContMDiffOn _ _ ∞ (fun _ => (0 : V)) _)
        | insert a s has ih =>
          simp_rw [Finset.sum_insert has]
          exact (heach a).add ih
      exact hsum Finset.univ
    · rcases (hsc x).embed_mem y hy with ⟨hys, hym, hyc⟩
      have hcomp_eq : (hsc x).coord ∘ dbl.embed₁ =ᶠ[nhds y] eM := by
        filter_upwards [dbl.smooth₁.continuous.continuousAt.preimage_mem_nhds
          ((hsc x).isOpen_W.mem_nhds hy)] with z hz
        exact ((hsc x).embed_mem z hz).2.2
      have hmd1 : MDifferentiableAt (interiorModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (hsc x).coord (dbl.embed₁ y) :=
        (((hsc x).smooth_coord _ hy).contMDiffAt
          ((hsc x).isOpen_W.mem_nhds hy)).mdifferentiableAt (by simp)
      have hmd2 : MDifferentiableAt (boundaryModel n) (interiorModel n) dbl.embed₁ y :=
        (dbl.smooth₁.contMDiffAt (x := y)).mdifferentiableAt (by simp)
      let deM : TangentSpace (boundaryModel n) y →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        mfderiv (boundaryModel n) (interiorModel n) eM y
      have hchain : dcoord (dbl.embed₁ y)
            (mfderiv (boundaryModel n) (interiorModel n) dbl.embed₁ y v) = deM v := by
        have hc := mfderiv_comp y hmd1 hmd2
        rw [hcomp_eq.mfderiv_eq] at hc
        exact (DFunLike.congr_fun hc v).symm
      change ∑ i : Fin n, (dcoord (dbl.embed₁ y) _ i) • ci i ((hsc x).coord (dbl.embed₁ y)) =
        eta y v
      simp_rw [hchain, hyc]
      have hci_y : ∀ i : Fin n, ci i (eM y) = eta y (Xi i y) := fun i => by
        rw [hci_eq i _ hym.1 hym.2, eM.left_inv hys]
      have hlin : ∑ i : Fin n, (deM v i) • ci i (eM y) =
          eta y (∑ i : Fin n, (deM v i) • Xi i y) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hci_y i, (eta y).map_smul]
      rw [hlin]
      congr 1
      have heM_2r : eM y ∈ Metric.ball u₀ (2 * r₀) :=
        Metric.ball_subset_ball (by linarith [(hsc x).r_pos]) hym.1
      have hL_eq : deM (∑ i : Fin n, (deM v i) • Xi i y) = deM v := by
        rw [map_sum]
        ext j
        have hXi' : ∀ k : Fin n, deM (Xi k y) = stdVec n k := fun k => hXi k y hys heM_2r
        simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, PiLp.smul_apply, smul_eq_mul,
          hXi', stdVec_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single j (fun k _ hkj => if_neg (Ne.symm hkj))
          (fun hnot => absurd (Finset.mem_univ j) hnot), if_pos rfl]
      have hys_c : y ∈ (chartAt (EuclideanHalfSpace n) x).source := by simpa [eM] using hys
      have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
      have hmd_eM : MDifferentiableAt (boundaryModel n) (interiorModel n) eM y :=
        (contMDiffAt_extChartAt' (I := boundaryModel n) (n := ∞) hys_c).mdifferentiableAt hinf
      let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (boundaryModel n)) x
      have hy_b : y ∈ triv.baseSet := by simpa [triv, eM] using hys
      have htriv_eq : ∀ w : TangentSpace (boundaryModel n) y, deM w = (triv ⟨y, w⟩).2 := fun w => by
        classical
        have hm : deM = if MDifferentiableAt (boundaryModel n) (interiorModel n) eM y then
            fderivWithin ℝ (writtenInExtChartAt (boundaryModel n) (interiorModel n) y eM)
              (Set.range (boundaryModel n)) (extChartAt (boundaryModel n) y y) else 0 := rfl
        rw [hm, if_pos hmd_eM]; rfl
      have hL2 : (triv ⟨y, ∑ i : Fin n, (deM v i) • Xi i y⟩).2 = (triv ⟨y, v⟩).2 := by
        rw [← htriv_eq, ← htriv_eq]; exact hL_eq
      have hsymm_eq := congrArg (triv.symm y) hL2
      rw [triv.symm_apply_apply_mk hy_b, triv.symm_apply_apply_mk hy_b] at hsymm_eq
      exact hsymm_eq
  choose etax hetax_cd hetax_eq using hloc
  let U : Option M → Set Mtilde
    | none => (Set.range dbl.embed₁)ᶜ
    | some x => (hsc x).W
  have hU_open : ∀ o : Option M, IsOpen (U o)
    | none => (isCompact_range dbl.smooth₁.continuous).isClosed.isOpen_compl
    | some x => (hsc x).isOpen_W
  have hU_cov : ∀ q : Mtilde, q ∈ ⋃ o : Option M, U o := fun q => by
    by_cases hq : q ∈ Set.range dbl.embed₁
    · rcases hq with ⟨x, rfl⟩; exact Set.mem_iUnion.mpr ⟨some x, (hsc x).mem_W⟩
    · exact Set.mem_iUnion.mpr ⟨none, hq⟩
  let etao : Option M → ∀ q : Mtilde, TangentSpace (interiorModel n) q →ₗ[ℝ] V
    | none => fun _ => 0
    | some x => etax x
  rcases SmoothPartitionOfUnity.exists_isSubordinate (interiorModel n)
    isClosed_univ U hU_open (fun q _ => hU_cov q) with ⟨ρ, hsub⟩
  let etatilde : ∀ q : Mtilde, TangentSpace (interiorModel n) q →ₗ[ℝ] V := fun q =>
    { toFun := fun w => ∑ᶠ o, ρ o q • etao o q w
      map_add' := fun w₁ w₂ => by
        rcases ρ.locallyFinite q with ⟨O, hO, hfin⟩
        have hs : ∀ w, (∑ᶠ o, ρ o q • etao o q w) =
            ∑ o ∈ hfin.toFinset, ρ o q • etao o q w := fun w =>
          finsum_eq_sum_of_support_subset _ fun o ho => by
            by_contra hnot; apply ho
            have h0 : ρ o q = 0 := by
              by_contra hne; exact hnot (hfin.mem_toFinset.mpr ⟨q, hne, mem_of_mem_nhds hO⟩)
            simp [h0]
        rw [hs, hs, hs, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [map_add, smul_add]
      map_smul' := fun a w => by
        rcases ρ.locallyFinite q with ⟨O, hO, hfin⟩
        have hs : ∀ w', (∑ᶠ o, ρ o q • etao o q w') =
            ∑ o ∈ hfin.toFinset, ρ o q • etao o q w' := fun w' =>
          finsum_eq_sum_of_support_subset _ fun o ho => by
            by_contra hnot; apply ho
            have h0 : ρ o q = 0 := by
              by_contra hne; exact hnot (hfin.mem_toFinset.mpr ⟨q, hne, mem_of_mem_nhds hO⟩)
            simp [h0]
        simp only [RingHom.id_apply, hs, Finset.smul_sum]
        exact Finset.sum_congr rfl fun o _ => by rw [map_smul, smul_comm] }
  refine ⟨etatilde, fun Xtilde => ?_, fun y v => ?_⟩
  · refine smooth_patch_pou U hU_open ρ hsub (fun o q => etao o q (Xtilde q)) fun o => ?_
    cases o with
    | none => exact contMDiffOn_const
    | some x => exact hetax_cd x Xtilde
  · change (∑ᶠ o, ρ o (dbl.embed₁ y) • etao o (dbl.embed₁ y) _) = eta y v
    have hterm : ∀ o : Option M,
        ρ o (dbl.embed₁ y) • etao o (dbl.embed₁ y)
          (mfderiv (boundaryModel n) (interiorModel n) dbl.embed₁ y v) =
        ρ o (dbl.embed₁ y) • eta y v := fun o => by
      by_cases h0 : ρ o (dbl.embed₁ y) = 0
      · simp [h0]
      · have hmem : dbl.embed₁ y ∈ U o := hsub o (subset_tsupport (ρ o) h0)
        cases o with
        | none => exact absurd ⟨y, rfl⟩ hmem
        | some x =>
          change ρ (some x) (dbl.embed₁ y) • etax x (dbl.embed₁ y) _ = _
          rw [hetax_eq x y hmem v]
    simp_rw [hterm]
    exact pou_finsum_smul_const ρ (dbl.embed₁ y) (eta y v)

/-! ### Section 3: Hermitian Parseval frame and smooth orthogonal projection on the double -/

private abbrev CN (N : ℕ) : Type := EuclideanSpace ℂ (Fin N)

private lemma cn_inner_apply {N : ℕ} (u v : CN N) :
    @inner ℂ (CN N) _ u v = ∑ k : Fin N, starRingEnd ℂ (u k) * v k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

private noncomputable def rankOneCLM {p q : ℕ} (l : Fin q) (k : Fin p) : CN p →L[ℂ] CN q :=
  ContinuousLinearMap.smulRight (EuclideanSpace.proj k : CN p →L[ℂ] ℂ)
    (EuclideanSpace.single l (1 : ℂ) : CN q)

private lemma rankOneCLM_apply {p q : ℕ} (l : Fin q) (k : Fin p) (w : CN p) (j : Fin q) :
    rankOneCLM l k w j = if j = l then w k else 0 := by
  simp [rankOneCLM, EuclideanSpace.single, PiLp.single_apply]

private noncomputable def adjointRLM (p q : ℕ) : (CN p →L[ℂ] CN q) →L[ℝ] (CN q →L[ℂ] CN p) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun A B => map_add ContinuousLinearMap.adjoint A B
      map_smul' := fun a A => by
        change ContinuousLinearMap.adjoint ((a : ℂ) • A) =
          (a : ℂ) • ContinuousLinearMap.adjoint A
        rw [LinearIsometryEquiv.map_smulₛₗ]
        simp }
    1 (fun A => by
      rw [one_mul]
      exact ((ContinuousLinearMap.adjoint :
        (CN p →L[ℂ] CN q) ≃ₗᵢ⋆[ℂ] (CN q →L[ℂ] CN p)).norm_map A).le)

private lemma adjointRLM_apply {p q : ℕ} (A : CN p →L[ℂ] CN q) :
    adjointRLM p q A = ContinuousLinearMap.adjoint A := rfl

private noncomputable def binomHalf (k : ℕ) : ℝ :=
  (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k

private lemma binomHalf_zero : binomHalf 0 = 1 := by simp [binomHalf]

private lemma binomHalf_nonneg (k : ℕ) : 0 ≤ binomHalf k := by
  unfold binomHalf; positivity

private lemma binomHalf_rec (k : ℕ) :
    ((k : ℝ) + 1) * binomHalf (k + 1) = ((k : ℝ) + 1 / 2) * binomHalf k := by
  have hnat : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
      2 * (2 * k + 1) * Nat.choose (2 * k) k := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at h1
    rw [show 2 * k - k = k by omega] at h2
    have h2k : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ, ← mul_assoc]
    rw [Nat.factorial_succ, h2k, ← h2] at h1
    have hkf : 0 < k.factorial := Nat.factorial_pos k
    have hpos : 0 < (k + 1) * k.factorial * k.factorial := by positivity
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    linarith
  have hreal : ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by exact_mod_cast hnat
  unfold binomHalf
  rw [pow_succ, ← mul_div_assoc, hreal]
  field_simp; ring

private lemma binomHalf_le_one (k : ℕ) : binomHalf k ≤ 1 := by
  induction k with
  | zero => simp [binomHalf]
  | succ k ih =>
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : ((k : ℝ) + 1) * binomHalf (k + 1) ≤ ((k : ℝ) + 1) * 1 := by
      rw [binomHalf_rec k]
      calc ((k : ℝ) + 1 / 2) * binomHalf k
          ≤ ((k : ℝ) + 1 / 2) * 1 := mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ ((k : ℝ) + 1) * 1 := by linarith
    exact le_of_mul_le_mul_left hle hpos

private lemma binomHalf_cauchy (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), binomHalf i * binomHalf (m - i) = 1 := by
  induction m with
  | zero => simp [binomHalf]
  | succ m ih =>
    let c := ∑ i ∈ Finset.range (m + 2), binomHalf i * binomHalf (m + 1 - i)
    change c = 1
    have hrefl1 : ∑ i ∈ Finset.range (m + 2),
        (i : ℝ) * (binomHalf i * binomHalf (m + 1 - i)) =
        ∑ i ∈ Finset.range (m + 2),
          ((m + 1 - i : ℕ) : ℝ) * (binomHalf i * binomHalf (m + 1 - i)) := by
      conv_lhs => rw [← Finset.sum_range_reflect
        (fun i => (i : ℝ) * (binomHalf i * binomHalf (m + 1 - i))) (m + 2)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show m + 2 - 1 - i = m + 1 - i by omega,
        show m + 1 - (m + 1 - i) = i by omega]
      ring
    have h2c : ((m : ℝ) + 1) * c =
        2 * ∑ i ∈ Finset.range (m + 2), (i : ℝ) * (binomHalf i * binomHalf (m + 1 - i)) := by
      have hadd : 2 * ∑ i ∈ Finset.range (m + 2),
          (i : ℝ) * (binomHalf i * binomHalf (m + 1 - i)) =
          ∑ i ∈ Finset.range (m + 2),
            (((i : ℝ) + ((m + 1 - i : ℕ) : ℝ)) * (binomHalf i * binomHalf (m + 1 - i))) := by
        conv_lhs => rw [two_mul]; arg 2; rw [hrefl1]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hadd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcast : (i : ℝ) + ((m + 1 - i : ℕ) : ℝ) = (m : ℝ) + 1 := by
        rw [Nat.cast_sub him]; push_cast; ring
      rw [hcast]
    have hshift : ∑ i ∈ Finset.range (m + 2),
        (i : ℝ) * (binomHalf i * binomHalf (m + 1 - i)) =
        ∑ j ∈ Finset.range (m + 1),
          ((j : ℝ) + 1 / 2) * (binomHalf j * binomHalf (m - j)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_add, Nat.cast_one, show m + 1 - (j + 1) = m - j by omega,
        ← mul_assoc, binomHalf_rec j, mul_assoc]
    have hrefl2 : ∑ j ∈ Finset.range (m + 1),
        ((j : ℝ) + 1 / 2) * (binomHalf j * binomHalf (m - j)) =
        ∑ j ∈ Finset.range (m + 1),
          (((m - j : ℕ) : ℝ) + 1 / 2) * (binomHalf j * binomHalf (m - j)) := by
      conv_lhs => rw [← Finset.sum_range_reflect
        (fun j => ((j : ℝ) + 1 / 2) * (binomHalf j * binomHalf (m - j))) (m + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
      ring
    have h2rhs : 2 * ∑ j ∈ Finset.range (m + 1),
        ((j : ℝ) + 1 / 2) * (binomHalf j * binomHalf (m - j)) =
        ((m : ℝ) + 1) * ∑ j ∈ Finset.range (m + 1), binomHalf j * binomHalf (m - j) := by
      conv_lhs => rw [two_mul]; arg 2; rw [hrefl2]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← add_mul, Nat.cast_sub hjm]; ring
    rw [hshift, h2rhs, ih, mul_one] at h2c
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact mul_left_cancel₀ hpos.ne' (h2c.trans (mul_one _).symm)

private lemma norm_pow_le_max {A : Type*} [NormedRing A] (B : A) (k : ℕ) :
    ‖B ^ k‖ ≤ max ‖(1 : A)‖ 1 * ‖B‖ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc ‖B ^ k * B‖ ≤ ‖B ^ k‖ * ‖B‖ := norm_mul_le _ _
      _ ≤ (max ‖(1 : A)‖ 1 * ‖B‖ ^ k) * ‖B‖ :=
          mul_le_mul_of_nonneg_right ih (norm_nonneg B)
      _ = max ‖(1 : A)‖ 1 * (‖B‖ ^ k * ‖B‖) := by ring

private lemma summable_powerSeries {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1) {B : A} (hB : ‖B‖ < 1) :
    Summable (fun k : ℕ => ‖c k • B ^ k‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg B) hB).mul_left (max ‖(1 : A)‖ 1))
  rw [norm_smul, Real.norm_eq_abs]
  calc |c k| * ‖B ^ k‖ ≤ 1 * (max ‖(1 : A)‖ 1 * ‖B‖ ^ k) :=
        mul_le_mul (hc k) (norm_pow_le_max B k) (norm_nonneg _) zero_le_one
    _ = max ‖(1 : A)‖ 1 * ‖B‖ ^ k := one_mul _

private lemma analyticOnNhd_powerSeries_gen {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) :
    AnalyticOnNhd ℂ (fun B : A => ∑' k : ℕ, c k • B ^ k)
      (Metric.eball 0 (ENNReal.ofReal (3 / 4))) := by
  let C : ℝ := max 1 ‖(1 : A)‖
  have hC0 : 0 ≤ C := le_max_of_le_left zero_le_one
  have hbd : ∀ (k : ℕ) (v : Fin k → A), ‖c k • (List.ofFn v).prod‖ ≤ C * ∏ i, ‖v i‖ := by
    intro k v
    have hM := (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k A).le_opNorm v
    have hM1 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ k A‖ ≤ C :=
      ContinuousMultilinearMap.norm_mkPiAlgebraFin_le
    rw [norm_smul]
    exact (mul_le_mul (hc k) hM (norm_nonneg _) zero_le_one).trans
      ((one_mul _).le.trans
        (mul_le_mul_of_nonneg_right hM1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
  let p : FormalMultilinearSeries ℂ A A := fun k =>
    MultilinearMap.mkContinuous
      (c k • (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k A).toMultilinearMap) C (hbd k)
  have h1 : (1 : ENNReal) ≤ p.radius :=
    p.le_radius_of_bound C fun k => by
      rw [NNReal.coe_one, one_pow, mul_one]
      exact ContinuousMultilinearMap.opNorm_le_bound hC0 (hbd k)
  have h34_pos : (0 : ℝ) < 3 / 4 := by norm_num
  have hfp : HasFPowerSeriesOnBall (fun B : A => ∑' k : ℕ, c k • B ^ k) p 0
      (ENNReal.ofReal (3 / 4)) :=
    { r_le := (ENNReal.ofReal_le_one.mpr (by norm_num)).trans h1
      r_pos := ENNReal.ofReal_pos.mpr h34_pos
      hasSum := fun {y} hy => by
        rw [zero_add]
        have hy_norm : ‖y‖ < 3 / 4 := by
          rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
          exact (ENNReal.ofReal_lt_ofReal_iff h34_pos).mp hy
        have hsum : Summable (fun k : ℕ => c k • y ^ k) :=
          Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun k => by
              have hp := hbd k (fun _ => y)
              simpa [List.ofFn_const, List.prod_replicate] using hp)
            ((summable_geometric_of_lt_one (norm_nonneg y) (by linarith)).mul_left C))
        exact hsum.hasSum.congr_fun fun k => by
          change c k • (List.ofFn fun _ : Fin k => y).prod = c k • y ^ k
          rw [List.ofFn_const, List.prod_replicate] }
  exact hfp.analyticOnNhd

private lemma contDiffOn_powerSeries {N : ℕ} (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ 1) :
    ContDiffOn ℝ ∞ (fun B : CN N →L[ℂ] CN N => ∑' k : ℕ, c k • B ^ k)
      (Metric.ball 0 (3 / 4)) := by
  have hcC : ∀ k, ‖(c k : ℂ)‖ ≤ 1 := fun k => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hc k
  have han : AnalyticOnNhd ℂ
      (fun B : CN N →L[ℂ] CN N => ∑' k : ℕ, (c k : ℂ) • B ^ k)
      (Metric.ball 0 (3 / 4)) :=
    (analyticOnNhd_powerSeries_gen (fun k => (c k : ℂ)) hcC).mono fun y hy => by
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hy
  exact (han.contDiffOn Metric.isOpen_ball.uniqueDiffOn).restrict_scalars ℝ

private noncomputable def geomInv {N : ℕ} (B : CN N →L[ℂ] CN N) : CN N →L[ℂ] CN N :=
  ∑' k : ℕ, B ^ k

private lemma geomInv_contDiffOn (N : ℕ) :
    ContDiffOn ℝ ∞ (geomInv (N := N)) (Metric.ball 0 (3 / 4)) := by
  refine (contDiffOn_powerSeries (N := N) (fun _ => (1 : ℝ)) (fun _ => by simp)).congr fun B _ => ?_
  unfold geomInv
  exact tsum_congr fun k => (one_smul ℝ (B ^ k)).symm

private lemma geomInv_mul_one_sub {N : ℕ} {B : CN N →L[ℂ] CN N} (hB : ‖B‖ < 1) :
    geomInv B * (1 - B) = 1 ∧ (1 - B) * geomInv B = 1 := by
  have hsum : Summable (fun k : ℕ => B ^ k) := by
    simpa using (summable_powerSeries (c := fun _ => (1 : ℝ)) (fun _ => by simp) hB).of_norm
  have hpow0 : Filter.Tendsto (fun m : ℕ => B ^ m) Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => norm_pow_le_max B m) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg B) hB).const_mul
      (max ‖(1 : CN N →L[ℂ] CN N)‖ 1)
  have hpartial : Filter.Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, B ^ k)
      Filter.atTop (nhds (geomInv B)) := hsum.hasSum.tendsto_sum_nat
  have htelR : ∀ m : ℕ, (∑ k ∈ Finset.range m, B ^ k) * (1 - B) = 1 - B ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]; abel
  have htelL : ∀ m : ℕ, (1 - B) * (∑ k ∈ Finset.range m, B ^ k) = 1 - B ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
  have hlim1 : Filter.Tendsto (fun m : ℕ => (1 : CN N →L[ℂ] CN N) - B ^ m)
      Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.sub hpow0
  exact ⟨tendsto_nhds_unique ((hpartial.mul_const (1 - B)).congr htelR) hlim1,
    tendsto_nhds_unique ((hpartial.const_mul (1 - B)).congr htelL) hlim1⟩

private noncomputable def invSqrtOneSub {N : ℕ} (B : CN N →L[ℂ] CN N) : CN N →L[ℂ] CN N :=
  ∑' k : ℕ, binomHalf k • B ^ k

private lemma hb_abs (k : ℕ) : |binomHalf k| ≤ 1 := by
  rw [abs_of_nonneg (binomHalf_nonneg k)]; exact binomHalf_le_one k

private lemma invSqrtOneSub_contDiffOn (N : ℕ) :
    ContDiffOn ℝ ∞ (invSqrtOneSub (N := N)) (Metric.ball 0 (3 / 4)) :=
  contDiffOn_powerSeries binomHalf hb_abs

private lemma invSqrtOneSub_zero (N : ℕ) :
    invSqrtOneSub (0 : CN N →L[ℂ] CN N) = 1 := by
  unfold invSqrtOneSub
  rw [tsum_eq_single 0 fun k hk => by
    rw [zero_pow hk]; exact smul_zero (A := CN N →L[ℂ] CN N) (binomHalf k)]
  simp [binomHalf_zero]

private lemma invSqrtOneSub_props {N : ℕ} {B T : CN N →L[ℂ] CN N}
    (hB : ‖B‖ < 1 / 2) (hsa : ContinuousLinearMap.adjoint B = B) (hcomm : T * B = B * T) :
    ContinuousLinearMap.adjoint (invSqrtOneSub B) = invSqrtOneSub B ∧
    T * invSqrtOneSub B = invSqrtOneSub B * T ∧
    invSqrtOneSub B * invSqrtOneSub B * (1 - B) = 1 ∧
    ‖invSqrtOneSub B - 1‖ ≤ 2 * ‖B‖ := by
  have hB1 : ‖B‖ < 1 := by linarith
  have hsum_n : Summable (fun k : ℕ => ‖binomHalf k • B ^ k‖) :=
    summable_powerSeries hb_abs hB1
  have hsum : Summable (fun k : ℕ => binomHalf k • B ^ k) := hsum_n.of_norm
  have hpow_sa : ∀ k : ℕ, ContinuousLinearMap.adjoint (B ^ k) = B ^ k := by
    intro k
    induction k with
    | zero => exact ContinuousLinearMap.adjoint_id
    | succ k ih =>
      rw [pow_succ, show B ^ k * B = (B ^ k).comp B from rfl,
        ContinuousLinearMap.adjoint_comp, hsa, ih]
      exact (pow_succ' B k).symm
  have hpow_comm : ∀ k : ℕ, T * B ^ k = B ^ k * T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc, ← pow_succ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change adjointRLM N N (∑' k : ℕ, binomHalf k • B ^ k) = _
    rw [(adjointRLM N N).map_tsum hsum]
    exact tsum_congr fun k => by rw [(adjointRLM N N).map_smul, adjointRLM_apply, hpow_sa]
  · have hmul_smulR : ∀ (a : ℝ) (X Y : CN N →L[ℂ] CN N), X * (a • Y) = a • (X * Y) :=
      fun a X Y => ContinuousLinearMap.ext fun v => map_smul X (a : ℂ) (Y v)
    have hsmul_mulR : ∀ (a : ℝ) (X Y : CN N →L[ℂ] CN N), (a • X) * Y = a • (X * Y) :=
      fun _ _ _ => rfl
    let hL : (CN N →L[ℂ] CN N) →L[ℝ] (CN N →L[ℂ] CN N) :=
      LinearMap.mkContinuous
        { toFun := fun X => T * X
          map_add' := fun X Y => mul_add T X Y
          map_smul' := fun a X => hmul_smulR a T X }
        ‖T‖ (fun X => norm_mul_le T X)
    let hR : (CN N →L[ℂ] CN N) →L[ℝ] (CN N →L[ℂ] CN N) :=
      LinearMap.mkContinuous
        { toFun := fun X => X * T
          map_add' := fun X Y => add_mul X Y T
          map_smul' := fun a X => hsmul_mulR a X T }
        ‖T‖ (fun X => (norm_mul_le X T).trans (mul_comm ‖X‖ ‖T‖).le)
    change hL (∑' k : ℕ, binomHalf k • B ^ k) = hR (∑' k : ℕ, binomHalf k • B ^ k)
    rw [hL.map_tsum hsum, hR.map_tsum hsum]
    exact tsum_congr fun k => by
      change T * (binomHalf k • B ^ k) = (binomHalf k • B ^ k) * T
      rw [hmul_smulR, hsmul_mulR, hpow_comm k]
  · have hmul_smulR : ∀ (a : ℝ) (X Y : CN N →L[ℂ] CN N), X * (a • Y) = a • (X * Y) :=
      fun a X Y => ContinuousLinearMap.ext fun v => map_smul X (a : ℂ) (Y v)
    have hsmul_mulR : ∀ (a : ℝ) (X Y : CN N →L[ℂ] CN N), (a • X) * Y = a • (X * Y) :=
      fun _ _ _ => rfl
    have hsq : invSqrtOneSub B * invSqrtOneSub B = geomInv B := by
      unfold invSqrtOneSub geomInv
      rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_n hsum_n]
      refine tsum_congr fun m => ?_
      have hterm : ∑ i ∈ Finset.range (m + 1),
          (binomHalf i • B ^ i) * (binomHalf (m - i) • B ^ (m - i)) =
          (∑ i ∈ Finset.range (m + 1), binomHalf i * binomHalf (m - i)) • B ^ m := by
        rw [Finset.sum_smul (s := Finset.range (m + 1))
          (f := fun i => binomHalf i * binomHalf (m - i)) (x := B ^ m)]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hsmul_mulR, hmul_smulR, smul_smul, ← pow_add, Nat.add_sub_of_le him]
      rw [hterm, binomHalf_cauchy, one_smul]
    rw [hsq]
    exact (geomInv_mul_one_sub hB1).1
  · have hnorm1 : ∀ k : ℕ, 1 ≤ k → ‖B ^ k‖ ≤ ‖B‖ ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp
        | succ m =>
          rw [pow_succ, pow_succ]
          exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (ih (by omega)) (norm_nonneg B))
    have hsub1 : invSqrtOneSub B - 1 = ∑' k : ℕ, binomHalf (k + 1) • B ^ (k + 1) := by
      have hsp := hsum.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, binomHalf_zero, pow_zero, one_smul] at hsp
      change (∑' k : ℕ, binomHalf k • B ^ k) - 1 = _
      rw [← hsp, add_sub_cancel_left]
    rw [hsub1]
    have hmaj : Summable (fun k : ℕ => ‖B‖ ^ (k + 1)) := by
      simp_rw [pow_succ']
      exact (summable_geometric_of_lt_one (norm_nonneg B) hB1).mul_left ‖B‖
    have hsum_n1 : Summable (fun k : ℕ => ‖binomHalf (k + 1) • B ^ (k + 1)‖) :=
      (summable_nat_add_iff (f := fun k => ‖binomHalf k • B ^ k‖) 1).mpr hsum_n
    have hle_term : ∀ k : ℕ, ‖binomHalf (k + 1) • B ^ (k + 1)‖ ≤ ‖B‖ ^ (k + 1) := fun k => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hb_abs _) (hnorm1 _ (by omega)) (norm_nonneg _) zero_le_one).trans
        (one_mul _).le
    calc ‖∑' k : ℕ, binomHalf (k + 1) • B ^ (k + 1)‖
        ≤ ∑' k : ℕ, ‖binomHalf (k + 1) • B ^ (k + 1)‖ := norm_tsum_le_tsum_norm hsum_n1
      _ ≤ ∑' k : ℕ, ‖B‖ ^ (k + 1) := hsum_n1.tsum_le_tsum hle_term hmaj
      _ = ‖B‖ * (1 - ‖B‖)⁻¹ := by
          simp_rw [pow_succ']
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg B) hB1]
      _ ≤ 2 * ‖B‖ := by
          rw [mul_comm 2]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
          have hden : (0 : ℝ) < 1 - ‖B‖ := by linarith
          exact (inv_le_iff_one_le_mul₀ hden).mpr (by linarith)

private lemma proj_finrank_eq_of_close {N : ℕ} {P₁ P₂ : CN N →L[ℂ] CN N}
    (h₁ : P₁ * P₁ = P₁) (h₂ : P₂ * P₂ = P₂) (hclose : ‖P₁ - P₂‖ < 1) :
    Module.finrank ℂ (LinearMap.range P₁.toLinearMap) =
      Module.finrank ℂ (LinearMap.range P₂.toLinearMap) := by
  have hle : ∀ (A B : CN N →L[ℂ] CN N), A * A = A → B * B = B → ‖A - B‖ < 1 →
      Module.finrank ℂ (LinearMap.range A.toLinearMap) ≤
        Module.finrank ℂ (LinearMap.range B.toLinearMap) := by
    intro A B hA _ hAB
    let f : LinearMap.range A.toLinearMap →ₗ[ℂ] LinearMap.range B.toLinearMap :=
      { toFun := fun u => ⟨B u.1, ⟨u.1, rfl⟩⟩
        map_add' := fun u v => Subtype.ext (map_add B u.1 v.1)
        map_smul' := fun c u => Subtype.ext (map_smul B c u.1) }
    have hinj : Function.Injective f := by
      intro u v huv
      have hdiff : B (u.1 - v.1) = 0 := by
        have : B u.1 = B v.1 := congrArg Subtype.val huv
        rw [map_sub, sub_eq_zero]; exact this
      have hfix : A (u.1 - v.1) = u.1 - v.1 := by
        rcases (u - v).2 with ⟨w, hw⟩
        change A (u - v).1 = (u - v).1
        rw [← hw]; exact DFunLike.congr_fun hA w
      have hn : ‖u.1 - v.1‖ ≤ ‖A - B‖ * ‖u.1 - v.1‖ := by
        calc ‖u.1 - v.1‖ = ‖(A - B) (u.1 - v.1)‖ := by
              simp [hfix, hdiff]
          _ ≤ ‖A - B‖ * ‖u.1 - v.1‖ := ContinuousLinearMap.le_opNorm _ _
      have h0 : ‖u.1 - v.1‖ = 0 := by
        by_contra hne
        have hp : 0 < ‖u.1 - v.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        nlinarith
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h0))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  exact le_antisymm (hle P₁ P₂ h₁ h₂ hclose)
    (hle P₂ P₁ h₂ h₁ (by rwa [norm_sub_rev]))

private lemma herm_add_left {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
    {M : Type} [TopologicalSpace M] [ChartedSpace HB M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    (h : HermitianMetric I F E) (x : M) (u₁ u₂ v : E x) :
    h.inner x (u₁ + u₂) v = h.inner x u₁ v + h.inner x u₂ v := by
  rw [← h.conj_symm, h.add_right, map_add, h.conj_symm, h.conj_symm]

private lemma herm_smul_left {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
    {M : Type} [TopologicalSpace M] [ChartedSpace HB M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    (h : HermitianMetric I F E) (x : M) (c : ℂ) (u v : E x) :
    h.inner x (c • u) v = starRingEnd ℂ c * h.inner x u v := by
  rw [← h.conj_symm, h.smul_right, map_mul, h.conj_symm]

private lemma herm_zero_right {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
    {M : Type} [TopologicalSpace M] [ChartedSpace HB M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    (h : HermitianMetric I F E) (x : M) (u : E x) : h.inner x u 0 = 0 := by
  simpa using h.smul_right x 0 u 0

private lemma herm_zero_left {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
    {M : Type} [TopologicalSpace M] [ChartedSpace HB M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    (h : HermitianMetric I F E) (x : M) (v : E x) : h.inner x 0 v = 0 := by
  simpa using herm_smul_left h x 0 0 v

private lemma herm_sum_right {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
    {M : Type} [TopologicalSpace M] [ChartedSpace HB M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    {ι : Type*} (h : HermitianMetric I F E) (x : M) (u : E x) (s : Finset ι) (f : ι → E x) :
    h.inner x u (∑ i ∈ s, f i) = ∑ i ∈ s, h.inner x u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [herm_zero_right]
  | insert a s has ih => rw [Finset.sum_insert has, h.add_right, ih, Finset.sum_insert has]

private lemma herm_sum_left {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
    {M : Type} [TopologicalSpace M] [ChartedSpace HB M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    {ι : Type*} (h : HermitianMetric I F E) (x : M) (s : Finset ι) (f : ι → E x) (v : E x) :
    h.inner x (∑ i ∈ s, f i) v = ∑ i ∈ s, h.inner x (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [herm_zero_left]
  | insert a s has ih => rw [Finset.sum_insert has, herm_add_left, ih, Finset.sum_insert has]

private lemma herm_self_eq_re {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
    {M : Type} [TopologicalSpace M] [ChartedSpace HB M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    (h : HermitianMetric I F E) (x : M) (u : E x) :
    h.inner x u u = ((h.inner x u u).re : ℂ) := by
  have hc := h.conj_symm x u u
  apply Complex.ext
  · simp
  · have him : -(h.inner x u u).im = (h.inner x u u).im := by
      simpa using congrArg Complex.im hc
    simp; linarith

private noncomputable def zeroSec {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] (I : ModelWithCorners ℝ EB HB)
    {M : Type} [TopologicalSpace M] [ChartedSpace HB M] [IsManifold I ∞ M]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E I] :
    ContMDiffSection I F ∞ E :=
  ⟨fun _ => 0, fun x₀ => (contMDiffAt_section x₀).mpr (by
    let t₀ := trivializationAt F E x₀
    have hev : (fun x => (t₀ ⟨x, (0 : E x)⟩).2) =ᶠ[nhds x₀] (fun _ => (0 : F)) := by
      filter_upwards [t₀.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀)] with x hx
      exact (t₀.linear ℝ hx).map_zero
    exact contMDiffAt_const.congr_of_eventuallyEq hev)⟩

private lemma csmul_bilinear (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    IsBoundedBilinearMap ℝ (fun p : ℂ × F => p.1 • p.2) :=
  { add_left := add_smul
    smul_left := fun r c v => by
      change ((r : ℂ) * c) • v = (r : ℂ) • (c • v); rw [mul_smul]
    add_right := smul_add
    smul_right := fun r c v => by
      change c • ((r : ℂ) • v) = (r : ℂ) • (c • v); rw [smul_smul, smul_smul, mul_comm]
    bound := ⟨1, zero_lt_one, fun c v => by rw [one_mul, norm_smul]⟩ }

private noncomputable def smulSec {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
    {M : Type} [TopologicalSpace M] [ChartedSpace HB M] [IsManifold I ∞ M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ∞ F E I]
    {f : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (s : ContMDiffSection I F ∞ E) : ContMDiffSection I F ∞ E :=
  ⟨fun x => f x • s x, fun x₀ => (contMDiffAt_section x₀).mpr (by
    let t₀ := trivializationAt F E x₀
    have hs : ContMDiffAt I 𝓘(ℝ, F) ∞ (fun x => (t₀ ⟨x, s x⟩).2) x₀ :=
      (contMDiffAt_section x₀).mp (s.contMDiff x₀)
    have hsm : ContMDiffAt I 𝓘(ℝ, F) ∞ (fun x => f x • (t₀ ⟨x, s x⟩).2) x₀ :=
      (csmul_bilinear F).contDiff.contMDiff.contMDiffAt.comp x₀ (hf.contMDiffAt.prodMk_space hs)
    have hev : (fun x => (t₀ ⟨x, f x • s x⟩).2) =ᶠ[nhds x₀]
        (fun x => f x • (t₀ ⟨x, s x⟩).2) := by
      filter_upwards [t₀.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀)] with x hx
      exact (t₀.linear ℂ hx).map_smul (f x) (s x)
    exact hsm.congr_of_eventuallyEq hev)⟩

private noncomputable def cutoffSec {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ∞ F E (boundaryModel n)]
    {U : Set M} (hU : IsOpen U) {ψ : M → ℂ}
    (hψ : ContMDiff (boundaryModel n) 𝓘(ℝ, ℂ) ∞ ψ)
    (hsupp : tsupport ψ ⊆ U)
    (s : ∀ x : M, E x)
    (hs : ContMDiffOn (boundaryModel n) ((boundaryModel n).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (s x)) U) :
    ContMDiffSection (boundaryModel n) F ∞ E :=
  ⟨fun x => ψ x • s x, fun x₀ => by
    by_cases hx₀ : x₀ ∈ U
    · let t₀ := trivializationAt F E x₀
      have hs0 := (contMDiffAt_section x₀).mp ((hs x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀))
      rw [contMDiffAt_section x₀]
      have hev : (fun x => (t₀ ⟨x, ψ x • s x⟩).2) =ᶠ[nhds x₀]
          (fun x => ψ x • (t₀ ⟨x, s x⟩).2) := by
        filter_upwards [t₀.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀)] with x hx
        exact (t₀.linear ℂ hx).map_smul _ _
      exact ((csmul_bilinear F).contDiff.contMDiff.contMDiffAt.comp x₀
        (hψ.contMDiffAt.prodMk_space hs0)).congr_of_eventuallyEq hev
    · have hnot : x₀ ∉ tsupport ψ := fun h => hx₀ (hsupp h)
      have hev : (fun x => TotalSpace.mk' F x (ψ x • s x)) =ᶠ[nhds x₀]
          (fun x => TotalSpace.mk' F x (0 : E x)) := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with x hx
        have h0 : ψ x = 0 := by by_contra hne; exact hx (subset_tsupport ψ hne)
        simp [h0]
      exact ((zeroSec (boundaryModel n) F E).contMDiff x₀).congr_of_eventuallyEq hev⟩

private lemma exists_smooth_cutoff_at {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {U : Set M} (hU : IsOpen U) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ χ : M → ℝ,
      ContMDiff (boundaryModel n) 𝓘(ℝ, ℝ) ∞ χ ∧
      tsupport χ ⊆ U ∧
      χ =ᶠ[nhds x₀] (fun _ => (1 : ℝ)) := by
  let V : Bool → Set M := fun b => if b then U else ({x₀} : Set M)ᶜ
  have hV : ∀ b, IsOpen (V b)
    | true => hU
    | false => isClosed_singleton.isOpen_compl
  have hcov : ∀ x ∈ (Set.univ : Set M), x ∈ ⋃ b, V b := fun x _ => by
    by_cases hx : x = x₀
    · subst hx; exact Set.mem_iUnion.mpr ⟨true, hx₀⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  rcases SmoothPartitionOfUnity.exists_isSubordinate (boundaryModel n)
    isClosed_univ V hV hcov with ⟨ρ, hsub⟩
  refine ⟨ρ true, (ρ true).contMDiff, hsub true, ?_⟩
  have hnot : x₀ ∉ tsupport (ρ false) := fun h => (hsub false h) rfl
  filter_upwards [(isClosed_tsupport (ρ false)).isOpen_compl.mem_nhds hnot] with x hx
  have hf0 : ρ false x = 0 := by by_contra hne; exact hx (subset_tsupport (ρ false) hne)
  have hsum := ρ.sum_eq_one (Set.mem_univ x)
  rw [finsum_eq_sum_of_fintype] at hsum
  have hsum' : ρ true x + ρ false x = 1 := by simpa [Bool.univ_eq, add_comm] using hsum
  linarith

private lemma herm_smoothOn {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ∞ F E (boundaryModel n)]
    (h : HermitianMetric (boundaryModel n) F E)
    {U : Set M} (hU : IsOpen U) (s t : ∀ x : M, E x)
    (hs : ContMDiffOn (boundaryModel n) ((boundaryModel n).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (s x)) U)
    (ht : ContMDiffOn (boundaryModel n) ((boundaryModel n).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (t x)) U) :
    ContMDiffOn (boundaryModel n) 𝓘(ℝ, ℂ) ∞ (fun x => h.inner x (s x) (t x)) U := by
  intro x₀ hx₀
  rcases exists_smooth_cutoff_at (n := n) hU hx₀ with ⟨χ, hχ_cd, hχ_supp, hχ_one⟩
  let χC : M → ℂ := fun x => (χ x : ℂ)
  have hχC_cd : ContMDiff (boundaryModel n) 𝓘(ℝ, ℂ) ∞ χC :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hχ_cd
  have hχC_supp : tsupport χC ⊆ U :=
    (closure_mono fun x (hx : χC x ≠ 0) (h0 : χ x = 0) =>
      hx (by simp [χC, h0])).trans hχ_supp
  let s' := cutoffSec hU hχC_cd hχC_supp s hs
  let t' := cutoffSec hU hχC_cd hχC_supp t ht
  have hev : (fun x => h.inner x (s x) (t x)) =ᶠ[nhds x₀]
      (fun x => h.inner x (s' x) (t' x)) := by
    filter_upwards [hχ_one] with x (hx : χ x = 1)
    simp [s', t', cutoffSec, χC, hx]
  exact ((h.smooth s' t').contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt

private lemma localSec_add {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ∞ F E (boundaryModel n)]
    {U : Set M} (hU : IsOpen U) {s t : ∀ x : M, E x}
    (hs : ContMDiffOn (boundaryModel n) ((boundaryModel n).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (s x)) U)
    (ht : ContMDiffOn (boundaryModel n) ((boundaryModel n).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (t x)) U) :
    ContMDiffOn (boundaryModel n) ((boundaryModel n).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (s x + t x)) U := by
  intro x₀ hx₀
  let t₀ := trivializationAt F E x₀
  have hs0 := (contMDiffAt_section x₀).mp ((hs x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀))
  have ht0 := (contMDiffAt_section x₀).mp ((ht x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀))
  refine ((contMDiffAt_section x₀).mpr ((hs0.add ht0).congr_of_eventuallyEq ?_)).contMDiffWithinAt
  filter_upwards [t₀.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀)] with x hx
  exact (t₀.linear ℂ hx).map_add _ _

private lemma localSec_smul {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ∞ F E (boundaryModel n)]
    {U : Set M} (hU : IsOpen U) {f : M → ℂ}
    (hf : ContMDiffOn (boundaryModel n) 𝓘(ℝ, ℂ) ∞ f U)
    {s : ∀ x : M, E x}
    (hs : ContMDiffOn (boundaryModel n) ((boundaryModel n).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (s x)) U) :
    ContMDiffOn (boundaryModel n) ((boundaryModel n).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (f x • s x)) U := by
  intro x₀ hx₀
  let t₀ := trivializationAt F E x₀
  have hf0 := (hf x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀)
  have hs0 := (contMDiffAt_section x₀).mp ((hs x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀))
  have hsm := (csmul_bilinear F).contDiff.contMDiff.contMDiffAt.comp x₀ (hf0.prodMk_space hs0)
  refine ((contMDiffAt_section x₀).mpr (hsm.congr_of_eventuallyEq ?_)).contMDiffWithinAt
  filter_upwards [t₀.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀)] with x hx
  exact (t₀.linear ℂ hx).map_smul _ _

private lemma contDiffAt_sqrt_pos {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ Real.sqrt t := by
  have heq : Real.sqrt =ᶠ[nhds t] (fun s => Real.exp ((1 / 2 : ℝ) * Real.log s)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs, mul_comm]
  exact (Real.contDiff_exp.contDiffAt.comp t
    (contDiffAt_const.mul (Real.contDiffAt_log.mpr ht.ne'))).congr_of_eventuallyEq heq

private lemma exists_local_orthonormal_frame {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ∞ F E (boundaryModel n)]
    (h : HermitianMetric (boundaryModel n) F E) (x₀ : M) :
    ∃ e : Fin (Module.finrank ℂ F) → ∀ x : M, E x,
      (∀ i, ContMDiffOn (boundaryModel n) ((boundaryModel n).prod 𝓘(ℝ, F)) ∞
        (fun x => TotalSpace.mk' F x (e i x)) (trivializationAt F E x₀).baseSet) ∧
      (∀ x ∈ (trivializationAt F E x₀).baseSet, ∀ u : E x,
        u = ∑ i, h.inner x (e i x) u • e i x) := by
  let r := Module.finrank ℂ F
  let triv := trivializationAt F E x₀
  let U := triv.baseSet
  have hU : IsOpen U := triv.open_baseSet
  let bF : Module.Basis (Fin r) ℂ F := Module.finBasis ℂ F
  let v : Fin r → ∀ x : M, E x := fun i x => triv.symm x (bF i)
  have hv_cd : ∀ i : Fin r, ContMDiffOn (boundaryModel n) ((boundaryModel n).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (v i x)) U := by
    intro i y hy
    let ty := trivializationAt F E y
    have hyt : y ∈ ty.baseSet := mem_baseSet_trivializationAt F E y
    have hcc_on : ContMDiffOn (boundaryModel n) 𝓘(ℝ, F →L[ℝ] F) ∞
        (fun z => (triv.coordChangeL ℝ ty z : F →L[ℝ] F)) (U ∩ ty.baseSet) :=
      contMDiffOn_coordChangeL triv ty
    have hcc := (hcc_on y ⟨hy, hyt⟩).contMDiffAt
      ((hU.inter ty.open_baseSet).mem_nhds ⟨hy, hyt⟩)
    refine ((contMDiffAt_section y).mpr
      ((hcc.clm_apply (contMDiffAt_const (c := bF i))).congr_of_eventuallyEq ?_)).contMDiffWithinAt
    filter_upwards [(hU.inter ty.open_baseSet).mem_nhds ⟨hy, hyt⟩] with z hz
    exact (triv.coordChangeL_apply (R := ℝ) ty hz (bF i)).symm
  have hspan_fin : ∀ {k : ℕ} {x : M} (f : Fin k → E x) (y : E x),
      y ∈ Submodule.span ℂ (Set.range f) → ∃ c : Fin k → ℂ, ∑ j, c j • f j = y := by
    intro k x f y hy
    refine Submodule.span_induction ?_ ⟨0, by simp⟩
      (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
        ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib, h₁, h₂]⟩)
      (fun a _ _ ⟨c, hc⟩ => ⟨a • c, by simp [mul_smul, ← Finset.smul_sum, hc]⟩) hy
    rintro _ ⟨j, rfl⟩
    exact ⟨fun l => if l = j then 1 else 0, by simp⟩
  have hv_li : ∀ x ∈ U, LinearIndependent ℂ (fun i : Fin r => v i x) := by
    intro x hx
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have happ : (triv ⟨x, ∑ i : Fin r, c i • v i x⟩).2 = 0 := by
      rw [hc]; exact (triv.linear ℂ hx).map_zero
    have hlin : (triv ⟨x, ∑ i : Fin r, c i • v i x⟩).2 = ∑ i : Fin r, c i • bF i := by
      let L : E x →ₗ[ℂ] F :=
        { toFun := fun u => (triv ⟨x, u⟩).2
          map_add' := (triv.linear ℂ hx).map_add
          map_smul' := (triv.linear ℂ hx).map_smul }
      change L (∑ i : Fin r, c i • triv.symm x (bF i)) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul]; change c i • (triv ⟨x, triv.symm x (bF i)⟩).2 = _
        rw [triv.apply_mk_symm hx]
    rw [hlin] at happ
    exact Fintype.linearIndependent_iff.mp bF.linearIndependent c happ
  have hGS : ∀ k : ℕ, (hk : k ≤ r) →
      ∃ e : Fin k → ∀ x : M, E x,
        (∀ i : Fin k, ContMDiffOn (boundaryModel n) ((boundaryModel n).prod 𝓘(ℝ, F)) ∞
          (fun x => TotalSpace.mk' F x (e i x)) U) ∧
        (∀ x ∈ U, ∀ i j : Fin k, h.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
        (∀ x ∈ U, ∀ i : Fin k,
          e i x ∈ Submodule.span ℂ (Set.range fun j : Fin k => v ⟨j.1, by omega⟩ x)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun _ _ i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨e, he_cd, he_orth, he_span⟩
      let vk : ∀ x : M, E x := v ⟨k, hk⟩
      let w : ∀ x : M, E x := fun x =>
        vk x + ∑ j : Fin k, (-h.inner x (e j x) (vk x)) • e j x
      have hw_cd : ContMDiffOn (boundaryModel n) ((boundaryModel n).prod 𝓘(ℝ, F)) ∞
          (fun x => TotalSpace.mk' F x (w x)) U := by
        have hsum_cd : ∀ S : Finset (Fin k),
            ContMDiffOn (boundaryModel n) ((boundaryModel n).prod 𝓘(ℝ, F)) ∞
              (fun x => TotalSpace.mk' F x
                (∑ j ∈ S, (-h.inner x (e j x) (vk x)) • e j x)) U := by
          intro S
          induction S using Finset.induction_on with
          | empty => exact (zeroSec (boundaryModel n) F E).contMDiff.contMDiffOn
          | insert a S has ihs =>
            simp_rw [Finset.sum_insert has]
            exact localSec_add hU
              (localSec_smul hU (herm_smoothOn h hU (e a) vk (he_cd a) (hv_cd _)).neg (he_cd a))
              ihs
        exact localSec_add hU (hv_cd ⟨k, hk⟩) (hsum_cd Finset.univ)
      have hw_orth : ∀ x ∈ U, ∀ i : Fin k, h.inner x (e i x) (w x) = 0 := by
        intro x hx i
        dsimp only [w]
        rw [h.add_right, herm_sum_right]
        have hsum_eq : ∑ j : Fin k, h.inner x (e i x) (-(h.inner x (e j x) (vk x)) • e j x) =
            -h.inner x (e i x) (vk x) := by
          simp_rw [h.smul_right, he_orth x hx i]
          simp
        rw [hsum_eq, add_neg_cancel]
      have hw_ne : ∀ x ∈ U, w x ≠ 0 := by
        intro x hx hw0
        have hmem_span : vk x ∈ Submodule.span ℂ
            (Set.range fun j : Fin k => v ⟨j.1, by omega⟩ x) := by
          have hveq : vk x = ∑ j : Fin k, h.inner x (e j x) (vk x) • e j x := by
            have h0 : vk x - ∑ j : Fin k, h.inner x (e j x) (vk x) • e j x = 0 := by
              simpa [w, sub_eq_add_neg, Finset.sum_neg_distrib, neg_smul] using hw0
            exact sub_eq_zero.mp h0
          rw [hveq]
          exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he_span x hx j)
        rcases hspan_fin _ _ hmem_span with ⟨c, hc⟩
        let d : Fin r → ℂ := fun l =>
          if hl : l.1 < k then c ⟨l.1, hl⟩ else if l.1 = k then -1 else 0
        have hd_sum : ∑ l : Fin r, d l • v l x = 0 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin r => l.1 < k)]
          have h1 : (∑ l ∈ Finset.univ.filter (fun l : Fin r => l.1 < k), d l • v l x) =
              ∑ j : Fin k, c j • v ⟨j.1, by omega⟩ x :=
            Finset.sum_bij (fun l hl => ⟨l.1, (Finset.mem_filter.mp hl).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              (fun l hl => by simp [d, (Finset.mem_filter.mp hl).2])
          have h2 : (∑ l ∈ Finset.univ.filter (fun l : Fin r => ¬ l.1 < k), d l • v l x) =
              -vk x := by
            rw [Finset.sum_eq_single ⟨k, hk⟩
              (fun l hl hne => by
                have hge : ¬ l.1 < k := (Finset.mem_filter.mp hl).2
                have hnek : l.1 ≠ k := fun he => hne (Fin.ext he)
                simp [d, hge, hnek])
              (fun hnot => by simp at hnot)]
            simp [d, vk]
          rw [h1, h2, hc, add_neg_cancel]
        have hdk := Fintype.linearIndependent_iff.mp (hv_li x hx) d hd_sum ⟨k, hk⟩
        simp [d] at hdk
      let nrm : M → ℝ := fun x => (h.inner x (w x) (w x)).re
      have hnrm_pos : ∀ x ∈ U, 0 < nrm x := fun x hx => h.pos_re x (w x) (hw_ne x hx)
      have hnrm_cd : ContMDiffOn (boundaryModel n) 𝓘(ℝ, ℝ) ∞ nrm U :=
        Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn (herm_smoothOn h hU w w hw_cd hw_cd)
      let invs : M → ℂ := fun x => ((Real.sqrt (nrm x))⁻¹ : ℝ)
      have hinvs_cd : ContMDiffOn (boundaryModel n) 𝓘(ℝ, ℂ) ∞ invs U := by
        intro x hx
        have hsq : ContMDiffAt (boundaryModel n) 𝓘(ℝ, ℝ) ∞ (fun z => Real.sqrt (nrm z)) x :=
          (contDiffAt_sqrt_pos (hnrm_pos x hx)).contMDiffAt.comp x
            ((hnrm_cd x hx).contMDiffAt (hU.mem_nhds hx))
        have hinv := hsq.inv₀ (Real.sqrt_pos.mpr (hnrm_pos x hx)).ne'
        exact (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x hinv).contMDiffWithinAt
      let ek : ∀ x : M, E x := fun x => invs x • w x
      have hek_cd := localSec_smul hU hinvs_cd hw_cd
      let e' : Fin (k + 1) → ∀ x : M, E x := fun i =>
        if hi : i.1 < k then e ⟨i.1, hi⟩ else ek
      refine ⟨e', fun i => ?_, fun x hx i j => ?_, fun x hx i => ?_⟩
      · dsimp [e']; split_ifs with hi
        · exact he_cd ⟨i.1, hi⟩
        · exact hek_cd
      · dsimp [e']
        by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · simp only [dif_pos hi, dif_pos hj, he_orth x hx]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (⟨i.1, hi⟩ : Fin k) ≠ ⟨j.1, hj⟩ := fun he =>
              hij (Fin.ext (by simpa using congrArg Fin.val he))
            exact if_neg hne ▸ (if_neg hij).symm
        · have hne : i ≠ j := fun he => hj (he ▸ hi)
          simp [dif_pos hi, dif_neg hj, hne, ek, h.smul_right, hw_orth x hx ⟨i.1, hi⟩]
        · have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
          simp only [dif_neg hi, dif_pos hj, if_neg hne, ek, herm_smul_left]
          rw [← h.conj_symm, hw_orth x hx ⟨j.1, hj⟩, map_zero, mul_zero]
        · have hij : i = j := Fin.ext (by omega)
          simp only [dif_neg hi, dif_neg hj, if_pos hij, ek, herm_smul_left, h.smul_right, invs]
          rw [Complex.conj_ofReal, herm_self_eq_re h x (w x)]
          have hp : 0 < nrm x := hnrm_pos x hx
          have hsq : (Real.sqrt (nrm x))⁻¹ * ((Real.sqrt (nrm x))⁻¹ * nrm x) = 1 := by
            have hs : 0 < Real.sqrt (nrm x) := Real.sqrt_pos.mpr hp
            field_simp [hs.ne']; rw [Real.sq_sqrt hp.le]
          exact_mod_cast hsq
      · let S' := Submodule.span ℂ (Set.range fun j : Fin (k + 1) => v ⟨j.1, by omega⟩ x)
        have hmono : Submodule.span ℂ (Set.range fun j : Fin k => v ⟨j.1, by omega⟩ x) ≤ S' :=
          Submodule.span_mono fun u hu => by
            rcases hu with ⟨j, rfl⟩; exact ⟨⟨j.1, by omega⟩, rfl⟩
        dsimp [e']; split_ifs with hi
        · exact hmono (he_span x hx ⟨i.1, hi⟩)
        · exact Submodule.smul_mem S' _ (Submodule.add_mem S'
            (Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩)
            (Submodule.sum_mem S' fun j _ => Submodule.smul_mem S' _ (hmono (he_span x hx j))))
  rcases hGS r le_rfl with ⟨e, he_cd, he_orth, _⟩
  refine ⟨e, he_cd, fun x hx u => ?_⟩
  have he_li : LinearIndependent ℂ (fun i : Fin r => e i x) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : h.inner x (e i x) (∑ j : Fin r, c j • e j x) = 0 := by
      rw [hc, herm_zero_right]
    simp [herm_sum_right, h.smul_right, he_orth x hx i] at h0
    exact h0
  let leq : E x ≃ₗ[ℂ] F :=
    { toFun := fun w => (triv ⟨x, w⟩).2
      map_add' := (triv.linear ℂ hx).map_add
      map_smul' := (triv.linear ℂ hx).map_smul
      invFun := fun z => triv.symm x z
      left_inv := fun w => triv.symm_apply_apply_mk hx w
      right_inv := fun z => congrArg Prod.snd (triv.apply_mk_symm hx z) }
  have : FiniteDimensional ℂ (E x) := Module.Finite.equiv leq.symm
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hfr0 : Module.finrank ℂ F = 0 := hr0
    have hsubF : Subsingleton F := Module.finrank_zero_iff.mp hfr0
    have hsubE : Subsingleton (E x) := leq.injective.subsingleton
    exact Subsingleton.elim _ _
  have : NeZero r := ⟨hr_pos.ne'⟩
  have hfr : Fintype.card (Fin r) = Module.finrank ℂ (E x) := by
    rw [leq.finrank_eq, Fintype.card_fin]
  let be : Module.Basis (Fin r) ℂ (E x) := basisOfLinearIndependentOfCardEqFinrank he_li hfr
  have hsp : u ∈ Submodule.span ℂ (Set.range fun i : Fin r => e i x) := by
    have htop : Submodule.span ℂ (Set.range be) = ⊤ := be.span_eq
    have hcoe : (be : Fin r → E x) = (fun i => e i x) := by
      ext i; exact coe_basisOfLinearIndependentOfCardEqFinrank he_li hfr ▸ rfl
    rw [← hcoe, htop]; trivial
  rcases hspan_fin _ _ hsp with ⟨c, rfl⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp [herm_sum_right, h.smul_right, he_orth x hx i]

private lemma exists_parseval_frame {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [Nonempty M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ∞ F E (boundaryModel n)]
    (h : HermitianMetric (boundaryModel n) F E) :
    ∃ (N : ℕ) (s : Fin N → ContMDiffSection (boundaryModel n) F ∞ E),
      ∀ (x : M) (u : E x), u = ∑ k : Fin N, h.inner x (s k x) u • s k x := by
  classical
  let r := Module.finrank ℂ F
  let U : M → Set M := fun x₀ => (trivializationAt F E x₀).baseSet
  have hU : ∀ x₀, IsOpen (U x₀) := fun x₀ => (trivializationAt F E x₀).open_baseSet
  choose ef hef_cd hef_pars using fun x₀ : M => exists_local_orthonormal_frame h x₀
  rcases SmoothPartitionOfUnity.exists_isSubordinate (boundaryModel n) isClosed_univ U hU
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt F E x⟩) with ⟨ρ, hsub⟩
  have hloc_open : ∀ y : M, ∃ O : Set M, IsOpen O ∧ y ∈ O ∧
      {x₀ : M | (Function.support (ρ x₀) ∩ O).Nonempty}.Finite := by
    intro y
    rcases ρ.locallyFinite y with ⟨O₀, hO₀, hfin⟩
    rcases mem_nhds_iff.mp hO₀ with ⟨O, hOO₀, hO_open, hyO⟩
    exact ⟨O, hO_open, hyO, hfin.subset fun x₀ ⟨z, hz1, hz2⟩ => ⟨z, hz1, hOO₀ hz2⟩⟩
  choose Oy hOy_open hyOy hOy_fin using hloc_open
  rcases isCompact_univ.elim_finite_subcover Oy hOy_open
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hyOy y⟩) with ⟨B, hBcov⟩
  let A : Finset M := B.biUnion fun y => (hOy_fin y).toFinset
  have hρ_zero : ∀ x₀ ∉ A, ∀ x : M, ρ x₀ x = 0 := by
    intro x₀ hx₀ x
    by_contra hne
    rcases Set.mem_iUnion₂.mp (hBcov (Set.mem_univ x)) with ⟨y, hyB, hxO⟩
    exact hx₀ (Finset.mem_biUnion.mpr ⟨y, hyB, (hOy_fin y).mem_toFinset.mpr ⟨x, hne, hxO⟩⟩)
  have hsumA : ∀ x : M, ∑ x₀ ∈ A, ρ x₀ x = 1 := fun x => by
    have h1 := ρ.sum_eq_one (Set.mem_univ x)
    rwa [finsum_eq_sum_of_support_subset _ fun x₀ hx₀ => by
      by_contra hnot; exact hx₀ (hρ_zero x₀ hnot x)] at h1
  let m := A.card
  let idxA : Fin m ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let σ : M → ℝ := fun x => ∑ a : Fin m, (ρ (idxA a).1 x) ^ 2
  have hσ_pos : ∀ x : M, 0 < σ x := by
    intro x
    have h1 : ∑ a : Fin m, ρ (idxA a).1 x = 1 := by
      rw [← hsumA x, ← Finset.sum_coe_sort A (fun x₀ => ρ x₀ x)]
      exact Fintype.sum_equiv idxA (fun a : Fin m => ρ (idxA a).1 x)
        (fun b : A => ρ b.1 x) fun _ => rfl
    obtain ⟨a, _, ha⟩ : ∃ a ∈ (Finset.univ : Finset (Fin m)), 0 < ρ (idxA a).1 x := by
      by_contra hall
      have hle : ∑ a : Fin m, ρ (idxA a).1 x ≤ 0 :=
        Finset.sum_nonpos (s := Finset.univ) fun a ha => le_of_not_gt fun hp => hall ⟨a, ha, hp⟩
      linarith
    have hsingle : (ρ (idxA a).1 x) ^ 2 ≤ ∑ b : Fin m, (ρ (idxA b).1 x) ^ 2 :=
      Finset.single_le_sum (f := fun b : Fin m => (ρ (idxA b).1 x) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    exact lt_of_lt_of_le (sq_pos_of_pos ha) hsingle
  have hσ_cd : ContMDiff (boundaryModel n) 𝓘(ℝ, ℝ) ∞ σ := by
    have hsum : ∀ S : Finset (Fin m), ContMDiff (boundaryModel n) 𝓘(ℝ, ℝ) ∞
        (fun x => ∑ a ∈ S, (ρ (idxA a).1 x) ^ 2) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact contMDiff_const
      | insert a S has ih =>
        have hrw : (fun x => ∑ b ∈ insert a S, (ρ (idxA b).1 x) ^ 2) =
            (fun x => ρ (idxA a).1 x * ρ (idxA a).1 x + ∑ b ∈ S, (ρ (idxA b).1 x) ^ 2) := by
          ext x; rw [Finset.sum_insert has, sq]
        rw [hrw]
        exact ((ρ (idxA a).1).contMDiff.mul (ρ (idxA a).1).contMDiff).add ih
    exact hsum Finset.univ
  let ψ : Fin m → M → ℂ := fun a x => ((ρ (idxA a).1 x * (Real.sqrt (σ x))⁻¹ : ℝ) : ℂ)
  have hψ_cd : ∀ a : Fin m, ContMDiff (boundaryModel n) 𝓘(ℝ, ℂ) ∞ (ψ a) := by
    intro a x
    have hsq : ContMDiffAt (boundaryModel n) 𝓘(ℝ, ℝ) ∞ (fun z => Real.sqrt (σ z)) x :=
      (contDiffAt_sqrt_pos (hσ_pos x)).contMDiffAt.comp x hσ_cd.contMDiffAt
    have hreal := (ρ (idxA a).1).contMDiff.contMDiffAt.mul
      (hsq.inv₀ (Real.sqrt_pos.mpr (hσ_pos x)).ne')
    exact Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x hreal
  have hψ_supp : ∀ a : Fin m, tsupport (ψ a) ⊆ U (idxA a).1 := fun a =>
    (closure_mono fun x (hx : ψ a x ≠ 0) (h0 : ρ (idxA a).1 x = 0) =>
      hx (by simp [ψ, h0])).trans (hsub (idxA a).1)
  have hψ_sq : ∀ x : M, ∑ a : Fin m, (ρ (idxA a).1 x * (Real.sqrt (σ x))⁻¹) ^ 2 = 1 := by
    intro x
    have hsp : ∑ a : Fin m, (ρ (idxA a).1 x * (Real.sqrt (σ x))⁻¹) ^ 2 =
        σ x * ((Real.sqrt (σ x))⁻¹) ^ 2 := by
      dsimp [σ]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsp, inv_pow, Real.sq_sqrt (hσ_pos x).le, mul_inv_cancel₀ (hσ_pos x).ne']
  let N := m * r
  let eqv : Fin N ≃ Fin m × Fin r := finProdFinEquiv.symm
  let s : Fin N → ContMDiffSection (boundaryModel n) F ∞ E := fun k =>
    cutoffSec (hU (idxA (eqv k).1).1) (hψ_cd (eqv k).1) (hψ_supp (eqv k).1)
      (ef (idxA (eqv k).1).1 (eqv k).2) (hef_cd (idxA (eqv k).1).1 (eqv k).2)
  refine ⟨N, s, fun x u => ?_⟩
  have hbij : ∑ k : Fin N, h.inner x (s k x) u • s k x =
      ∑ a : Fin m, ∑ i : Fin r,
        h.inner x (ψ a x • ef (idxA a).1 i x) u • (ψ a x • ef (idxA a).1 i x) := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv eqv _ _ fun _ => rfl
  rw [hbij]
  have hterm : ∀ a : Fin m,
      (∑ i : Fin r, h.inner x (ψ a x • ef (idxA a).1 i x) u • (ψ a x • ef (idxA a).1 i x)) =
      (((ρ (idxA a).1 x * (Real.sqrt (σ x))⁻¹) ^ 2 : ℝ) : ℂ) • u := by
    intro a
    set t : ℝ := ρ (idxA a).1 x * (Real.sqrt (σ x))⁻¹
    have hψt : ψ a x = (t : ℂ) := rfl
    by_cases ht0 : t = 0
    · simp [hψt, ht0, herm_zero_left]
    · have hρ_ne : ρ (idxA a).1 x ≠ 0 := fun h0 => ht0 (by simp [t, h0])
      have hxU : x ∈ U (idxA a).1 := hsub (idxA a).1 (subset_tsupport _ hρ_ne)
      have hpull : (∑ i : Fin r,
          h.inner x (ψ a x • ef (idxA a).1 i x) u • (ψ a x • ef (idxA a).1 i x)) =
          ((t ^ 2 : ℝ) : ℂ) • ∑ i : Fin r,
            h.inner x (ef (idxA a).1 i x) u • ef (idxA a).1 i x := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hψt, herm_smul_left, Complex.conj_ofReal, smul_smul, smul_smul]
        congr 1; push_cast; ring
      rw [hpull, ← hef_pars (idxA a).1 x hxU u]
  simp_rw [hterm, ← Finset.sum_smul]
  have h1 : (∑ a : Fin m, (((ρ (idxA a).1 x * (Real.sqrt (σ x))⁻¹) ^ 2 : ℝ) : ℂ)) = 1 := by
    exact_mod_cast hψ_sq x
  rw [h1, one_smul]

private lemma half_two_smul_clm {N : ℕ} (L : CN N →L[ℂ] CN N) :
    (1 / 2 : ℝ) • (2 : ℝ) • L = L := by
  ext v k
  change (1 / 2 : ℝ) • (2 : ℝ) • (L v k) = L v k
  rw [smul_smul]; norm_num

private lemma half_add_self_clm {N : ℕ} (L : CN N →L[ℂ] CN N) :
    (1 / 2 : ℝ) • (L + L) = L := by
  ext v k
  change (1 / 2 : ℝ) • (L v k + L v k) = L v k
  rw [← two_smul ℝ (L v k), smul_smul]; norm_num

private lemma retract_close_projection {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (boundaryModel n) ∞ M] {gM : RiemannianMetric (boundaryModel n) M}
    {Mtilde : Type} [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {gtilde : RiemannianMetric (interiorModel n) Mtilde}
    {N r : ℕ} (P₀ Q : Mtilde → (CN N →L[ℂ] CN N))
    (hP₀_all : ∀ q, ContinuousLinearMap.adjoint (P₀ q) = P₀ q ∧
      P₀ q * P₀ q = P₀ q ∧ Module.finrank ℂ (LinearMap.range (P₀ q).toLinearMap) = r)
    (hQ_cd : ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ Q)
    (hQ_sa : ∀ q, ContinuousLinearMap.adjoint (Q q) = Q q)
    (hQ_close : ∀ q, ‖Q q - P₀ q‖ < 1 / 16)
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
    (P : M → (CN N →L[ℂ] CN N))
    (hQ_eq : ∀ x, Q (dbl.embed₁ x) = P x)
    (hP₀_eq : ∀ x, P₀ (dbl.embed₁ x) = P x) :
    ∃ Ptilde : Mtilde → (CN N →L[ℂ] CN N),
      ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ Ptilde ∧
      (∀ q, ContinuousLinearMap.adjoint (Ptilde q) = Ptilde q) ∧
      (∀ q, Ptilde q * Ptilde q = Ptilde q) ∧
      (∀ q, Module.finrank ℂ (LinearMap.range (Ptilde q).toLinearMap) = r) ∧
      (∀ x, Ptilde (dbl.embed₁ x) = P x) := by
  let T : Mtilde → (CN N →L[ℂ] CN N) := fun q => (2 : ℝ) • Q q - 1
  let T₀ : Mtilde → (CN N →L[ℂ] CN N) := fun q => (2 : ℝ) • P₀ q - 1
  let R : Mtilde → (CN N →L[ℂ] CN N) := fun q => 1 - T q * T q
  have hT₀_inv : ∀ q, T₀ q * T₀ q = 1 := fun q => by
    refine ContinuousLinearMap.ext fun v => ?_
    have hidem : P₀ q (P₀ q v) = P₀ q v := DFunLike.congr_fun (hP₀_all q).2.1 v
    have h2v : ∀ w : CN N, (T₀ q) w = (2 : ℂ) • P₀ q w - w := fun _ => rfl
    change T₀ q (T₀ q v) = v
    rw [h2v, h2v, map_sub, map_smul, hidem, smul_sub, smul_smul]
    norm_num
    rw [show (4 : ℂ) • P₀ q v - (2 : ℂ) • P₀ q v = (2 : ℂ) • P₀ q v by
      rw [← sub_smul]; norm_num]
    abel
  have hT₀_norm : ∀ q, ‖T₀ q‖ ≤ 1 := fun q => by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    have hT₀_sa : ContinuousLinearMap.adjoint (T₀ q) = T₀ q := by
      change adjointRLM N N (T₀ q) = T₀ q
      rw [show T₀ q = (2 : ℝ) • P₀ q - 1 from rfl, (adjointRLM N N).map_sub,
        (adjointRLM N N).map_smul, adjointRLM_apply, (hP₀_all q).1]
      exact congrArg ((2 : ℝ) • P₀ q - ·) ContinuousLinearMap.adjoint_id
    have h1 : @inner ℂ (CN N) _ (T₀ q v) (T₀ q v) = @inner ℂ (CN N) _ v v := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hT₀_sa]
      change @inner ℂ (CN N) _ v ((T₀ q * T₀ q) v) = _
      rw [hT₀_inv q]; rfl
    have hsq : ‖T₀ q v‖ ^ 2 = ‖v‖ ^ 2 := by
      have hre := congrArg Complex.re h1
      simp only [inner_self_eq_norm_sq_to_K] at hre
      norm_cast at hre
    rw [one_mul]; exact le_of_sq_le_sq hsq.le (norm_nonneg v)
  have hT_diff : ∀ q, ‖T q - T₀ q‖ < 1 / 8 := fun q => by
    have heq : T q - T₀ q = (2 : ℝ) • (Q q - P₀ q) := by dsimp [T, T₀]; rw [smul_sub]; abel
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [heq, norm_smul, Real.norm_eq_abs, h2]; linarith [hQ_close q]
  have hT_norm : ∀ q, ‖T q‖ ≤ 9 / 8 := fun q => by
    calc ‖T q‖ = ‖T₀ q + (T q - T₀ q)‖ := by abel_nf
      _ ≤ ‖T₀ q‖ + ‖T q - T₀ q‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 8 := add_le_add (hT₀_norm q) (hT_diff q).le
      _ = 9 / 8 := by norm_num
  have hR_17 : ∀ q, ‖R q‖ ≤ 17 / 64 := fun q => by
    have hdecomp : R q = T₀ q * (T₀ q - T q) + (T₀ q - T q) * T q := by
      rw [mul_sub (T₀ q) (T₀ q) (T q), sub_mul (T₀ q) (T q) (T q),
        sub_add_sub_cancel, hT₀_inv q]
    rw [hdecomp]
    have hd : ‖T₀ q - T q‖ ≤ 1 / 8 := by rw [norm_sub_rev]; exact (hT_diff q).le
    calc ‖T₀ q * (T₀ q - T q) + (T₀ q - T q) * T q‖
        ≤ ‖T₀ q‖ * ‖T₀ q - T q‖ + ‖T₀ q - T q‖ * ‖T q‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * (1 / 8) + (1 / 8) * (9 / 8) :=
          add_le_add (mul_le_mul (hT₀_norm q) hd (norm_nonneg _) zero_le_one)
            (mul_le_mul hd (hT_norm q) (norm_nonneg _) (by norm_num))
      _ = 17 / 64 := by norm_num
  have hR_norm : ∀ q, ‖R q‖ < 1 / 2 := fun q => lt_of_le_of_lt (hR_17 q) (by norm_num)
  have hT_cd : ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ T :=
    ((contMDiff_const (I := interiorModel n) (I' := 𝓘(ℝ, ℝ)) (c := (2 : ℝ))).smul hQ_cd).sub
      contMDiff_const
  have hmul_bil : IsBoundedBilinearMap ℝ
      (fun p : (CN N →L[ℂ] CN N) × (CN N →L[ℂ] CN N) => p.1 * p.2) :=
    { add_left := add_mul
      smul_left := fun _ _ _ => rfl
      add_right := mul_add
      smul_right := fun a X Y => ContinuousLinearMap.ext fun v => map_smul X (a : ℂ) (Y v)
      bound := ⟨1, zero_lt_one, fun X Y => by rw [one_mul]; exact norm_mul_le X Y⟩ }
  have hmul_cd : ContDiff ℝ ∞
      (fun p : (CN N →L[ℂ] CN N) × (CN N →L[ℂ] CN N) => p.1 * p.2) := hmul_bil.contDiff
  have hR_cd : ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ R :=
    contMDiff_const.sub (hmul_cd.contMDiff.comp (hT_cd.prodMk_space hT_cd))
  let S : Mtilde → (CN N →L[ℂ] CN N) := fun q => invSqrtOneSub (R q)
  have hS_cd : ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ S := fun q => by
    have hmem : R q ∈ Metric.ball (0 : CN N →L[ℂ] CN N) (3 / 4) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hR_norm q]
    exact (((invSqrtOneSub_contDiffOn N).contDiffAt
      (Metric.isOpen_ball.mem_nhds hmem)).contMDiffAt).comp q hR_cd.contMDiffAt
  let Ptilde : Mtilde → (CN N →L[ℂ] CN N) := fun q => (1 / 2 : ℝ) • (1 + T q * S q)
  have hPt_cd : ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ Ptilde :=
    (contMDiff_const (I := interiorModel n) (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).smul
      (contMDiff_const.add (hmul_cd.contMDiff.comp (hT_cd.prodMk_space hS_cd)))
  have hT_sa : ∀ q, ContinuousLinearMap.adjoint (T q) = T q := fun q => by
    change adjointRLM N N (T q) = T q
    rw [show T q = (2 : ℝ) • Q q - 1 from rfl, (adjointRLM N N).map_sub,
      (adjointRLM N N).map_smul (2 : ℝ) (Q q), show adjointRLM N N (Q q) = Q q from hQ_sa q]
    exact congrArg ((2 : ℝ) • Q q - ·) ContinuousLinearMap.adjoint_id
  have hR_sa : ∀ q, ContinuousLinearMap.adjoint (R q) = R q := fun q => by
    have h1 : ContinuousLinearMap.adjoint (1 : CN N →L[ℂ] CN N) = 1 :=
      ContinuousLinearMap.adjoint_id
    have h2 : ContinuousLinearMap.adjoint (T q * T q) = T q * T q := by
      change ContinuousLinearMap.adjoint ((T q).comp (T q)) = T q * T q
      rw [ContinuousLinearMap.adjoint_comp, hT_sa q]; rfl
    rw [show R q = 1 - T q * T q from rfl, map_sub, h1, h2]
  have hTR_comm : ∀ q, T q * R q = R q * T q := fun q => by
    change T q * (1 - T q * T q) = (1 - T q * T q) * T q
    rw [mul_sub (T q) 1 (T q * T q), sub_mul 1 (T q * T q) (T q), mul_one, one_mul,
      mul_assoc (T q) (T q) (T q)]
  have hPt_idem : ∀ q, Ptilde q * Ptilde q = Ptilde q := fun q => by
    rcases invSqrtOneSub_props (hR_norm q) (hR_sa q) (hTR_comm q) with ⟨_, hTS, hS2, _⟩
    have hUsq : (T q * S q) * (T q * S q) = 1 := by
      have h1 : (T q * S q) * (T q * S q) = S q * S q * (T q * T q) := by
        calc (T q * S q) * (T q * S q) = (S q * T q) * (S q * T q) := by rw [hTS]
          _ = S q * (T q * S q) * T q := by simp only [mul_assoc]
          _ = S q * (S q * T q) * T q := by rw [hTS]
          _ = S q * S q * (T q * T q) := by simp only [mul_assoc]
      rw [h1, show T q * T q = 1 - R q by dsimp [R]; abel, hS2]
    let U : CN N →L[ℂ] CN N := T q * S q
    have hsm : ((1 / 2 : ℝ) • (1 + U)) * ((1 / 2 : ℝ) • (1 + U)) =
        ((1 / 4 : ℝ)) • ((1 + U) * (1 + U)) :=
      ContinuousLinearMap.ext fun v => by
        let c : ℝ := 1 / 2
        have h1 : (((c • (1 + U)) * (c • (1 + U))) v) = c • ((1 + U) ((c : ℂ) • ((1 + U) v))) :=
          rfl
        have h2 : (1 + U) ((c : ℂ) • ((1 + U) v)) = c • ((1 + U) ((1 + U) v)) :=
          map_smul (1 + U) (c : ℂ) ((1 + U) v)
        change ((c • (1 + U)) * (c • (1 + U))) v = (1 / 4 : ℝ) • ((1 + U) ((1 + U) v))
        rw [h1, h2, smul_smul]; dsimp only [c]; norm_num
    have hexp : (1 + U) * (1 + U) = (2 : ℝ) • (1 + U) := by
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, show U * U = 1 from hUsq,
        two_smul ℝ (1 + U)]; abel
    change ((1 / 2 : ℝ) • (1 + U)) * ((1 / 2 : ℝ) • (1 + U)) = (1 / 2 : ℝ) • (1 + U)
    rw [hsm, hexp, smul_smul]; norm_num
  refine ⟨Ptilde, hPt_cd, fun q => ?_, hPt_idem, fun q => ?_, fun x => ?_⟩
  · rcases invSqrtOneSub_props (hR_norm q) (hR_sa q) (hTR_comm q) with ⟨hS_sa, hTS, _, _⟩
    have hTS_sa : ContinuousLinearMap.adjoint (T q * S q) = T q * S q := by
      change ContinuousLinearMap.adjoint ((T q).comp (S q)) = T q * S q
      rw [ContinuousLinearMap.adjoint_comp, hS_sa, hT_sa]; exact hTS.symm
    change adjointRLM N N ((1 / 2 : ℝ) • (1 + T q * S q)) = (1 / 2 : ℝ) • (1 + T q * S q)
    rw [(adjointRLM N N).map_smul, (adjointRLM N N).map_add,
      show adjointRLM N N 1 = 1 from ContinuousLinearMap.adjoint_id,
      show adjointRLM N N (T q * S q) = T q * S q from hTS_sa]
  · rcases invSqrtOneSub_props (hR_norm q) (hR_sa q) (hTR_comm q) with ⟨_, _, _, hS_near⟩
    have hclose : ‖Ptilde q - P₀ q‖ < 1 := by
      have hP0_half : P₀ q = (1 / 2 : ℝ) • (1 + T₀ q) := by
        rw [show 1 + T₀ q = (2 : ℝ) • P₀ q by dsimp [T₀]; abel, smul_smul]
        norm_num
      have hdiff : Ptilde q - P₀ q =
          (1 / 2 : ℝ) • (T q * (S q - 1) + (T q - T₀ q)) := by
        have hsub : (1 / 2 : ℝ) • (1 + T q * S q) - (1 / 2 : ℝ) • (1 + T₀ q) =
            (1 / 2 : ℝ) • ((1 + T q * S q) - (1 + T₀ q)) := (smul_sub _ _ _).symm
        change (1 / 2 : ℝ) • (1 + T q * S q) - P₀ q = _
        conv_lhs => arg 2; rw [hP0_half]
        rw [hsub]; congr 1
        rw [mul_sub (T q), mul_one]; abel
      have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [hdiff, norm_smul, Real.norm_eq_abs, hhalf]
      have hSn : ‖S q - 1‖ ≤ 17 / 32 := hS_near.trans (by linarith [hR_17 q])
      have h1 : ‖T q * (S q - 1) + (T q - T₀ q)‖ ≤ (9 / 8) * (17 / 32) + 1 / 8 :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans
            (mul_le_mul (hT_norm q) hSn (norm_nonneg _) (by norm_num)))
          (hT_diff q).le)
      linarith
    rw [proj_finrank_eq_of_close (hPt_idem q) (hP₀_all q).2.1 hclose, (hP₀_all q).2.2]
  · have hP0x : P₀ (dbl.embed₁ x) = P x := hP₀_eq x
    have hTx : T (dbl.embed₁ x) = T₀ (dbl.embed₁ x) := by
      change (2 : ℝ) • Q (dbl.embed₁ x) - 1 = (2 : ℝ) • P₀ (dbl.embed₁ x) - 1
      rw [hQ_eq x, hP0x]
    have hRx : R (dbl.embed₁ x) = 0 := by
      change 1 - T (dbl.embed₁ x) * T (dbl.embed₁ x) = 0
      rw [hTx, hT₀_inv, sub_self]
    change (1 / 2 : ℝ) • (1 + T (dbl.embed₁ x) * invSqrtOneSub (R (dbl.embed₁ x))) = P x
    rw [hRx, invSqrtOneSub_zero, mul_one, hTx,
      show T₀ (dbl.embed₁ x) = (2 : ℝ) • P x - 1 by change (2 : ℝ) • P₀ _ - 1 = _; rw [hP0x],
      add_sub_cancel (1 : CN N →L[ℂ] CN N) ((2 : ℝ) • P x)]
    exact half_two_smul_clm (P x)

private lemma extend_smooth_projection {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {gM : RiemannianMetric (boundaryModel n) M}
    {Mtilde : Type} [TopologicalSpace Mtilde] [T2Space Mtilde]
    [SecondCountableTopology Mtilde] [CompactSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {gtilde : RiemannianMetric (interiorModel n) Mtilde}
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
    {N r : ℕ} (P : M → (CN N →L[ℂ] CN N))
    (hP_cd : ContMDiff (boundaryModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ P)
    (hP_sa : ∀ x, ContinuousLinearMap.adjoint (P x) = P x)
    (hP_idem : ∀ x, P x * P x = P x)
    (hP_rank : ∀ x, Module.finrank ℂ (LinearMap.range (P x).toLinearMap) = r) :
    ∃ Ptilde : Mtilde → (CN N →L[ℂ] CN N),
      ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ Ptilde ∧
      (∀ q, ContinuousLinearMap.adjoint (Ptilde q) = Ptilde q) ∧
      (∀ q, Ptilde q * Ptilde q = Ptilde q) ∧
      (∀ q, Module.finrank ℂ (LinearMap.range (Ptilde q).toLinearMap) = r) ∧
      (∀ x, Ptilde (dbl.embed₁ x) = P x) := by
  let P₀ : Mtilde → (CN N →L[ℂ] CN N) := doubleReflect dbl P
  have hP₀_cont : Continuous P₀ := doubleReflect_continuous dbl hP_cd.continuous
  have hP₀_cd : ContMDiffOn (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ P₀
      (Set.range dbl.embed₁)ᶜ := doubleReflect_smooth_compl dbl hP_cd
  have hP₀_all : ∀ q : Mtilde,
      ContinuousLinearMap.adjoint (P₀ q) = P₀ q ∧
      P₀ q * P₀ q = P₀ q ∧
      Module.finrank ℂ (LinearMap.range (P₀ q).toLinearMap) = r := by
    intro q
    have hcov : q ∈ Set.range dbl.embed₁ ∪ Set.range dbl.embed₂ := dbl.cover ▸ Set.mem_univ q
    rcases hcov with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have he : P₀ (dbl.embed₁ x) = P x := doubleReflect_embed₁ dbl P x
      rw [he]; exact ⟨hP_sa x, hP_idem x, hP_rank x⟩
    · have he : P₀ (dbl.embed₂ y) = P y := doubleReflect_embed₂ dbl P y
      rw [he]; exact ⟨hP_sa y, hP_idem y, hP_rank y⟩
  rcases global_smooth_extend dbl hP_cd with ⟨H₀, hH₀_cd, hH₀_eq⟩
  let H : Mtilde → (CN N →L[ℂ] CN N) := fun q =>
    (1 / 2 : ℝ) • (H₀ q + adjointRLM N N (H₀ q))
  have hH_cd : ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ H :=
    (contMDiff_const (I := interiorModel n) (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).smul
      (hH₀_cd.add ((adjointRLM N N).contDiff.contMDiff.comp hH₀_cd))
  have hH_sa : ∀ q, ContinuousLinearMap.adjoint (H q) = H q := fun q => by
    change adjointRLM N N (H q) = H q
    simp [H, map_smul, map_add, adjointRLM_apply, ContinuousLinearMap.adjoint_adjoint, add_comm]
  have hH_eq : ∀ x, H (dbl.embed₁ x) = P x := fun x => by
    simp only [H, hH₀_eq x, adjointRLM_apply, hP_sa x]
    rw [← two_smul ℝ (P x), smul_smul]; norm_num
  let U : Bool → Set Mtilde
    | true => {q : Mtilde | ‖H q - P₀ q‖ < (1 / 16 : ℝ)}
    | false => (Set.range dbl.embed₁)ᶜ
  have hU_open : ∀ b, IsOpen (U b)
    | true => isOpen_lt (hH_cd.continuous.sub hP₀_cont).norm continuous_const
    | false => (isCompact_range dbl.smooth₁.continuous).isClosed.isOpen_compl
  have hU_cov : ∀ q ∈ (Set.univ : Set Mtilde), q ∈ ⋃ b, U b := fun q _ => by
    by_cases hq : q ∈ Set.range dbl.embed₁
    · rcases hq with ⟨x, rfl⟩
      refine Set.mem_iUnion.mpr ⟨true, ?_⟩
      change ‖H (dbl.embed₁ x) - P₀ (dbl.embed₁ x)‖ < 1 / 16
      have hP0x : P₀ (dbl.embed₁ x) = P x := doubleReflect_embed₁ dbl P x
      rw [hH_eq x, hP0x, sub_self, norm_zero]; norm_num
    · exact Set.mem_iUnion.mpr ⟨false, hq⟩
  rcases SmoothPartitionOfUnity.exists_isSubordinate (interiorModel n)
    isClosed_univ U hU_open hU_cov with ⟨χ, hsub⟩
  let gB : Bool → Mtilde → (CN N →L[ℂ] CN N)
    | true => H
    | false => P₀
  let Q : Mtilde → (CN N →L[ℂ] CN N) := fun q => ∑ᶠ b, χ b q • gB b q
  have hQ_cd : ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ Q :=
    smooth_patch_pou U hU_open χ hsub gB fun b => by
      cases b with
      | true => exact hH_cd.contMDiffOn
      | false => exact hP₀_cd
  have hQ_val : ∀ q, Q q = χ true q • H q + χ false q • P₀ q := fun q => by
    dsimp [Q]; rw [finsum_eq_sum_of_fintype]; simp [gB, add_comm]
  have hχ_sum : ∀ q, χ true q + χ false q = 1 := fun q => by
    have h1 := χ.sum_eq_one (Set.mem_univ q)
    rw [finsum_eq_sum_of_fintype] at h1; simpa [Bool.univ_eq, add_comm] using h1
  have hQ_sa : ∀ q, ContinuousLinearMap.adjoint (Q q) = Q q := fun q => by
    change adjointRLM N N (Q q) = Q q
    rw [hQ_val, (adjointRLM N N).map_add,
      (adjointRLM N N).map_smul (χ true q) (H q),
      (adjointRLM N N).map_smul (χ false q) (P₀ q),
      show adjointRLM N N (H q) = H q from hH_sa q,
      show adjointRLM N N (P₀ q) = P₀ q from (hP₀_all q).1]
  have hQ_eq : ∀ x, Q (dbl.embed₁ x) = P x := fun x => by
    have hf0 : χ false (dbl.embed₁ x) = 0 := by
      by_contra hne; exact (hsub false (subset_tsupport _ hne)) ⟨x, rfl⟩
    have ht1 : χ true (dbl.embed₁ x) = 1 := by linarith [hχ_sum (dbl.embed₁ x)]
    rw [hQ_val, hf0, ht1, one_smul ℝ (H (dbl.embed₁ x)), zero_smul ℝ (P₀ (dbl.embed₁ x)),
      add_zero, hH_eq]
  have hQ_close : ∀ q, ‖Q q - P₀ q‖ < 1 / 16 := by
    intro q
    have hdiff : Q q - P₀ q = χ true q • (H q - P₀ q) := by
      rw [hQ_val, show χ false q = 1 - χ true q by linarith [hχ_sum q],
        sub_smul (1 : ℝ) (χ true q) (P₀ q), one_smul ℝ (P₀ q), smul_sub]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ.nonneg true q)]
    by_cases h0 : χ true q = 0
    · rw [h0, zero_mul]; norm_num
    · have hmem : ‖H q - P₀ q‖ < 1 / 16 := hsub true (subset_tsupport _ h0)
      have hle1 : χ true q ≤ 1 := χ.le_one true q
      have hpos : 0 < χ true q := lt_of_le_of_ne (χ.nonneg true q) (Ne.symm h0)
      calc χ true q * ‖H q - P₀ q‖ < χ true q * (1 / 16) := mul_lt_mul_of_pos_left hmem hpos
        _ ≤ 1 * (1 / 16) := mul_le_mul_of_nonneg_right hle1 (by norm_num)
        _ = 1 / 16 := one_mul _
  exact retract_close_projection P₀ Q hP₀_all hQ_cd hQ_sa hQ_close dbl P hQ_eq
    (fun x => doubleReflect_embed₁ dbl P x)

/-! ### Section 4: Smooth complex vector bundle from a smooth orthogonal projection -/

private noncomputable def restrictScalarsCLM (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] :
    (E₁ →L[ℂ] E₂) →L[ℝ] (E₁ →L[ℝ] E₂) :=
  LinearMap.mkContinuous
    { toFun := fun L => L.restrictScalars ℝ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun L => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) L.le_opNorm)

private lemma vbc_real_and_smooth {n : ℕ} {ι : Type*}
    {Mtilde : Type} [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Z : VectorBundleCore ℂ Mtilde F ι)
    (hsmooth : ∀ i j : ι, ContMDiffOn (interiorModel n) 𝓘(ℝ, F →L[ℂ] F) ∞
      (Z.coordChange i j) (Z.baseSet i ∩ Z.baseSet j)) :
    VectorBundle ℝ F Z.Fiber := by
  have hlinR : ∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F Z.Fiber → Mtilde))
      [MemTrivializationAtlas e], e.IsLinear ℝ := by
    intro e he
    rcases he.out with ⟨i, rfl⟩
    refine ⟨fun q hq => ?_⟩
    have hC := (Z.localTriv i).linear ℂ hq
    exact { map_add := hC.map_add, map_smul := fun a v => hC.map_smul (a : ℂ) v }
  have hcc_smooth : ∀ i j : ι, ContMDiffOn (interiorModel n) 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun q => (Z.coordChange i j q).restrictScalars ℝ) (Z.baseSet i ∩ Z.baseSet j) :=
    fun i j => (restrictScalarsCLM F F).contDiff.contMDiff.comp_contMDiffOn (hsmooth i j)
  have vbR : VectorBundle ℝ F Z.Fiber :=
    { trivialization_linear' := fun e he => @hlinR e he
      continuousOn_coordChange' := fun e e' he he' => by
        rcases he.out with ⟨i, rfl⟩
        rcases he'.out with ⟨j, rfl⟩
        have : (Z.localTriv i).IsLinear ℝ := @hlinR _ ⟨⟨i, rfl⟩⟩
        have : (Z.localTriv j).IsLinear ℝ := @hlinR _ ⟨⟨j, rfl⟩⟩
        refine (hcc_smooth i j).continuousOn.congr fun q hq => ?_
        ext v
        change ((Z.localTriv i).coordChangeL ℝ (Z.localTriv j) q) v = Z.coordChange i j q v
        rw [Trivialization.coordChangeL_apply' (Z.localTriv i) (Z.localTriv j) hq v,
          ← Z.localTriv_coordChange_eq i j hq v,
          Trivialization.coordChangeL_apply' (Z.localTriv i) (Z.localTriv j) hq v] }
  exact vbR

private lemma vbc_smooth {n : ℕ} {ι : Type}
    {Mtilde : Type} [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Z : VectorBundleCore ℂ Mtilde F ι)
    [VectorBundle ℝ F Z.Fiber]
    (hsmooth : ∀ i j : ι, ContMDiffOn (interiorModel n) 𝓘(ℝ, F →L[ℂ] F) ∞
      (Z.coordChange i j) (Z.baseSet i ∩ Z.baseSet j)) :
    ContMDiffVectorBundle ∞ F Z.Fiber (interiorModel n) := by
  refine ⟨fun e e' he he' => ?_⟩
  rcases he.out with ⟨i, rfl⟩
  rcases he'.out with ⟨j, rfl⟩
  have : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
  have : MemTrivializationAtlas (Z.localTriv j) := ⟨⟨j, rfl⟩⟩
  have : (Z.localTriv i).IsLinear ℝ :=
    VectorBundle.trivialization_linear' (R := ℝ) (Z.localTriv i)
  have : (Z.localTriv j).IsLinear ℝ :=
    VectorBundle.trivialization_linear' (R := ℝ) (Z.localTriv j)
  refine ((restrictScalarsCLM F F).contDiff.contMDiff.comp_contMDiffOn (hsmooth i j)).congr
    fun q hq => ?_
  ext v
  change ((Z.localTriv i).coordChangeL ℝ (Z.localTriv j) q) v = Z.coordChange i j q v
  rw [Trivialization.coordChangeL_apply' (Z.localTriv i) (Z.localTriv j) hq v,
    ← Z.localTriv_coordChange_eq i j hq v,
    Trivialization.coordChangeL_apply' (Z.localTriv i) (Z.localTriv j) hq v]

private lemma projection_local_frames {n : ℕ}
    {Mtilde : Type} [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {N r : ℕ} (Ptilde : Mtilde → (CN N →L[ℂ] CN N))
    (hPt_cd : ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ Ptilde)
    (hPt_idem : ∀ q, Ptilde q * Ptilde q = Ptilde q)
    (hPt_rank : ∀ q, Module.finrank ℂ (LinearMap.range (Ptilde q).toLinearMap) = r) :
    ∃ (A : Mtilde → Mtilde → (CN r →L[ℂ] CN N))
      (Linv : Mtilde → Mtilde → (CN N →L[ℂ] CN r)),
      (∀ q₀, IsOpen {q : Mtilde | ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ)}) ∧
      (∀ q₀ : Mtilde, ‖Ptilde q₀ - Ptilde q₀‖ < (1 / 8 : ℝ)) ∧
      (∀ q₀, ContMDiff (interiorModel n) 𝓘(ℝ, CN r →L[ℂ] CN N) ∞ (A q₀)) ∧
      (∀ q₀, ContMDiffOn (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN r) ∞ (Linv q₀)
        {q | ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ)}) ∧
      (∀ q₀ q v, Ptilde q (A q₀ q v) = A q₀ q v) ∧
      (∀ q₀ q, ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ) → ∀ v : CN r, Linv q₀ q (A q₀ q v) = v) ∧
      (∀ q₀ q, ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ) →
        ∀ w : CN N, Ptilde q w = w → A q₀ q (Linv q₀ q w) = w) := by
  let Bset : Mtilde → Set Mtilde := fun q₀ => {q | ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ)}
  have hBopen : ∀ q₀, IsOpen (Bset q₀) := fun q₀ =>
    isOpen_lt (hPt_cd.continuous.sub continuous_const).norm continuous_const
  have hBmem : ∀ q₀ : Mtilde, ‖Ptilde q₀ - Ptilde q₀‖ < (1 / 8 : ℝ) := fun q₀ => by
    rw [sub_self, norm_zero]; norm_num
  have hob : ∀ q₀ : Mtilde,
      OrthonormalBasis (Fin r) ℂ (LinearMap.range (Ptilde q₀).toLinearMap) := fun q₀ =>
    (stdOrthonormalBasis ℂ (LinearMap.range (Ptilde q₀).toLinearMap)).reindex
      (Fintype.equivOfCardEq (by simp [hPt_rank q₀]))
  let Araw : Mtilde → (CN r →L[ℂ] CN N) := fun q₀ =>
    ∑ i : Fin r, ContinuousLinearMap.smulRight (EuclideanSpace.proj i : CN r →L[ℂ] ℂ)
      ((hob q₀ i : LinearMap.range (Ptilde q₀).toLinearMap).1)
  have hAraw_inner : ∀ q₀ (v₁ v₂ : CN r),
      @inner ℂ (CN N) _ (Araw q₀ v₁) (Araw q₀ v₂) = @inner ℂ (CN r) _ v₁ v₂ := by
    intro q₀ v₁ v₂
    have happ : ∀ v : CN r, Araw q₀ v = ∑ i : Fin r, v i • (hob q₀ i).1 := fun v => by
      simp [Araw]
    rw [happ, happ]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    have horth : ∀ i j : Fin r,
        @inner ℂ (CN N) _ (hob q₀ i).1 (hob q₀ j).1 = if i = j then 1 else 0 := fun i j =>
      orthonormal_iff_ite.mp (hob q₀).orthonormal i j
    simp_rw [horth]
    rw [cn_inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hAraw_norm : ∀ q₀, ‖Araw q₀‖ ≤ 1 := fun q₀ =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      have hsq : ‖Araw q₀ v‖ ^ 2 = ‖v‖ ^ 2 := by
        have hre := congrArg Complex.re (hAraw_inner q₀ v v)
        simp only [inner_self_eq_norm_sq_to_K] at hre
        norm_cast at hre
      rw [one_mul]; exact le_of_sq_le_sq hsq.le (norm_nonneg v)
  have hAraw_adj_self : ∀ q₀, (ContinuousLinearMap.adjoint (Araw q₀)).comp (Araw q₀) =
      ContinuousLinearMap.id ℂ (CN r) := fun q₀ => by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      hAraw_inner, ContinuousLinearMap.id_apply]
  have hAraw_range : ∀ q₀ v, Ptilde q₀ (Araw q₀ v) = Araw q₀ v := fun q₀ v => by
    have happ : Araw q₀ v = ∑ i : Fin r, v i • (hob q₀ i).1 := by simp [Araw]
    rw [happ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; rcases (hob q₀ i).2 with ⟨w, hw⟩
    congr 1; rw [← hw]; exact DFunLike.congr_fun (hPt_idem q₀) w
  let A : Mtilde → Mtilde → (CN r →L[ℂ] CN N) := fun q₀ q => (Ptilde q).comp (Araw q₀)
  have hcomp_bil : ∀ (a b c : ℕ), IsBoundedBilinearMap ℝ
      (fun p : (CN b →L[ℂ] CN c) × (CN a →L[ℂ] CN b) => p.1.comp p.2) :=
    fun a b c =>
      { add_left := fun _ _ _ => rfl
        smul_left := fun _ _ _ => rfl
        add_right := fun L M₁ M₂ => by ext v; simp
        smul_right := fun t L M =>
          ContinuousLinearMap.ext fun v => by
            change L ((t : ℂ) • M v) = (t : ℂ) • L (M v); exact map_smul L (t : ℂ) (M v)
        bound := ⟨1, zero_lt_one, fun L M => by
          rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le L M⟩ }
  have hA_cd : ∀ q₀, ContMDiff (interiorModel n) 𝓘(ℝ, CN r →L[ℂ] CN N) ∞ (A q₀) := fun q₀ =>
    (hcomp_bil r N N).contDiff.contMDiff.comp (hPt_cd.prodMk_space contMDiff_const)
  let G : Mtilde → Mtilde → (CN r →L[ℂ] CN r) := fun q₀ q =>
    (adjointRLM r N (A q₀ q)).comp (A q₀ q)
  have hG_cd : ∀ q₀, ContMDiff (interiorModel n) 𝓘(ℝ, CN r →L[ℂ] CN r) ∞ (G q₀) := fun q₀ =>
    (hcomp_bil r N r).contDiff.contMDiff.comp
      (((adjointRLM r N).contDiff.contMDiff.comp (hA_cd q₀)).prodMk_space (hA_cd q₀))
  have hG_close : ∀ q₀ q, ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ) →
      ‖(1 : CN r →L[ℂ] CN r) - G q₀ q‖ < 1 / 2 := by
    intro q₀ q hPq
    have hAdiff : ‖Araw q₀ - A q₀ q‖ ≤ 1 / 8 := by
      have heq : Araw q₀ - A q₀ q = -(Ptilde q - Ptilde q₀).comp (Araw q₀) := by
        ext v; simp [A, hAraw_range]
      rw [heq, norm_neg]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hPq.le (hAraw_norm q₀) (norm_nonneg _) (by norm_num)).trans (by norm_num))
    have hAnorm : ‖A q₀ q‖ ≤ 9 / 8 := by
      calc ‖A q₀ q‖ = ‖Araw q₀ - (Araw q₀ - A q₀ q)‖ := by abel_nf
        _ ≤ ‖Araw q₀‖ + ‖Araw q₀ - A q₀ q‖ := norm_sub_le _ _
        _ ≤ 1 + 1 / 8 := add_le_add (hAraw_norm q₀) hAdiff
        _ = 9 / 8 := by norm_num
    have hdecomp : (1 : CN r →L[ℂ] CN r) - G q₀ q =
        (ContinuousLinearMap.adjoint (Araw q₀)).comp (Araw q₀ - A q₀ q) +
        (ContinuousLinearMap.adjoint (Araw q₀ - A q₀ q)).comp (A q₀ q) := by
      change ContinuousLinearMap.id ℂ (CN r) -
        (ContinuousLinearMap.adjoint (A q₀ q)).comp (A q₀ q) = _
      rw [← hAraw_adj_self q₀, map_sub, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.sub_comp]; abel
    rw [hdecomp]
    have hadj1 : ‖ContinuousLinearMap.adjoint (Araw q₀)‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact hAraw_norm q₀
    have hadj2 : ‖ContinuousLinearMap.adjoint (Araw q₀ - A q₀ q)‖ ≤ 1 / 8 := by
      rw [LinearIsometryEquiv.norm_map]; exact hAdiff
    calc ‖(ContinuousLinearMap.adjoint (Araw q₀)).comp (Araw q₀ - A q₀ q) +
          (ContinuousLinearMap.adjoint (Araw q₀ - A q₀ q)).comp (A q₀ q)‖
        ≤ ‖ContinuousLinearMap.adjoint (Araw q₀)‖ * ‖Araw q₀ - A q₀ q‖ +
          ‖ContinuousLinearMap.adjoint (Araw q₀ - A q₀ q)‖ * ‖A q₀ q‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _))
      _ ≤ 1 * (1 / 8) + (1 / 8) * (9 / 8) :=
          add_le_add (mul_le_mul hadj1 hAdiff (norm_nonneg _) zero_le_one)
            (mul_le_mul hadj2 hAnorm (norm_nonneg _) (by norm_num))
      _ < 1 / 2 := by norm_num
  let Linv : Mtilde → Mtilde → (CN N →L[ℂ] CN r) := fun q₀ q =>
    (geomInv (1 - G q₀ q)).comp (adjointRLM r N (A q₀ q))
  have hLinv_cd : ∀ q₀, ContMDiffOn (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN r) ∞
      (Linv q₀) (Bset q₀) := by
    intro q₀ q hq
    have hmem : (1 : CN r →L[ℂ] CN r) - G q₀ q ∈ Metric.ball 0 (3 / 4) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hG_close q₀ q hq]
    have hgi : ContMDiffAt (interiorModel n) 𝓘(ℝ, CN r →L[ℂ] CN r) ∞
        (fun z => geomInv (1 - G q₀ z)) q :=
      (((geomInv_contDiffOn r).contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).contMDiffAt).comp q
        (contMDiff_const.sub (hG_cd q₀)).contMDiffAt
    have hadj := ((adjointRLM r N).contDiff.contMDiff.comp (hA_cd q₀)).contMDiffAt (x := q)
    exact ((hcomp_bil N r r).contDiff.contMDiff.contMDiffAt.comp q
      (hgi.prodMk_space hadj)).contMDiffWithinAt
  have hleft : ∀ q₀ q, ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ) →
      ∀ v : CN r, Linv q₀ q (A q₀ q v) = v := by
    intro q₀ q hq v
    have hinv := (geomInv_mul_one_sub (show ‖(1 : CN r →L[ℂ] CN r) - G q₀ q‖ < 1 by
      linarith [hG_close q₀ q hq])).1
    rw [sub_sub_cancel] at hinv
    exact DFunLike.congr_fun hinv v
  refine ⟨A, Linv, hBopen, hBmem, hA_cd, hLinv_cd,
    fun q₀ q v => DFunLike.congr_fun (hPt_idem q) (Araw q₀ v), hleft,
    fun q₀ q hq w hw => ?_⟩
  let f : CN r →ₗ[ℂ] LinearMap.range (Ptilde q).toLinearMap :=
    { toFun := fun v => ⟨A q₀ q v, ⟨Araw q₀ v, rfl⟩⟩
      map_add' := fun u v => Subtype.ext (map_add (A q₀ q) u v)
      map_smul' := fun c u => Subtype.ext (map_smul (A q₀ q) c u) }
  have hinj : Function.Injective f := fun u v huv => by
    have he : A q₀ q u = A q₀ q v := congrArg Subtype.val huv
    rw [← hleft q₀ q hq u, ← hleft q₀ q hq v, he]
  have hfr : Module.finrank ℂ (CN r) =
      Module.finrank ℂ (LinearMap.range (Ptilde q).toLinearMap) := by
    simp [hPt_rank q]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj
  rcases hsurj ⟨w, ⟨w, hw⟩⟩ with ⟨v, hv⟩
  have hAv : A q₀ q v = w := congrArg Subtype.val hv
  rw [← hAv, hleft q₀ q hq v]

/-! ### Section 5: Compatible connection extension and proof of main theorem -/

private lemma inner_cn_bilinear (N : ℕ) :
    IsBoundedBilinearMap ℝ (fun p : CN N × CN N => @inner ℂ (CN N) _ p.1 p.2) :=
  { add_left := fun a b c => inner_add_left a b c
    smul_left := fun r a b => by
      change @inner ℂ (CN N) _ ((r : ℂ) • a) b = (r : ℂ) * @inner ℂ (CN N) _ a b
      rw [inner_smul_left]; simp
    add_right := fun a b c => inner_add_right a b c
    smul_right := fun r a b => by
      change @inner ℂ (CN N) _ a ((r : ℂ) • b) = (r : ℂ) * @inner ℂ (CN N) _ a b
      rw [inner_smul_right]
    bound := ⟨1, zero_lt_one, fun a b => by rw [one_mul]; exact norm_inner_le_norm a b⟩ }

private lemma mfderiv_bilinear_apply {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
    {M : Type} [TopologicalSpace M] [ChartedSpace HB M]
    {V₁ V₂ W : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {B : V₁ × V₂ → W} (hB : IsBoundedBilinearMap ℝ B)
    {g₁ : M → V₁} {g₂ : M → V₂} {x : M}
    (h₁ : ContMDiffAt I 𝓘(ℝ, V₁) ∞ g₁ x) (h₂ : ContMDiffAt I 𝓘(ℝ, V₂) ∞ g₂ x)
    (v : TangentSpace I x) :
    (show W from mfderiv I 𝓘(ℝ, W) (fun y => B (g₁ y, g₂ y)) x v) =
      B (mfderiv I 𝓘(ℝ, V₁) g₁ x v, g₂ x) + B (g₁ x, mfderiv I 𝓘(ℝ, V₂) g₂ x v) := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hpair : MDifferentiableAt I 𝓘(ℝ, V₁ × V₂) (fun y => (g₁ y, g₂ y)) x :=
    (h₁.prodMk_space h₂).mdifferentiableAt hinf
  have hfd := hB.hasFDerivAt (g₁ x, g₂ x)
  have hcomp := mfderiv_comp x hfd.differentiableAt.mdifferentiableAt hpair
  have hmf_B : mfderiv 𝓘(ℝ, V₁ × V₂) 𝓘(ℝ, W) B (g₁ x, g₂ x) = hB.deriv (g₁ x, g₂ x) := by
    rw [mfderiv_eq_fderiv]; exact hfd.fderiv
  let p₁ : V₁ × V₂ →L[ℝ] V₁ := ContinuousLinearMap.fst ℝ V₁ V₂
  let p₂ : V₁ × V₂ →L[ℝ] V₂ := ContinuousLinearMap.snd ℝ V₁ V₂
  have hfst : (mfderiv I 𝓘(ℝ, V₁ × V₂) (fun y => (g₁ y, g₂ y)) x v).1 =
      mfderiv I 𝓘(ℝ, V₁) g₁ x v := by
    have hc := mfderiv_comp x p₁.hasFDerivAt.differentiableAt.mdifferentiableAt hpair
    have he : mfderiv 𝓘(ℝ, V₁ × V₂) 𝓘(ℝ, V₁) p₁ (g₁ x, g₂ x) = p₁ := by
      rw [mfderiv_eq_fderiv]; exact p₁.hasFDerivAt.fderiv
    rw [he] at hc; exact (DFunLike.congr_fun hc v).symm
  have hsnd : (mfderiv I 𝓘(ℝ, V₁ × V₂) (fun y => (g₁ y, g₂ y)) x v).2 =
      mfderiv I 𝓘(ℝ, V₂) g₂ x v := by
    have hc := mfderiv_comp x p₂.hasFDerivAt.differentiableAt.mdifferentiableAt hpair
    have he : mfderiv 𝓘(ℝ, V₁ × V₂) 𝓘(ℝ, V₂) p₂ (g₁ x, g₂ x) = p₂ := by
      rw [mfderiv_eq_fderiv]; exact p₂.hasFDerivAt.fderiv
    rw [he] at hc; exact (DFunLike.congr_fun hc v).symm
  have hmp : mfderiv I 𝓘(ℝ, V₁ × V₂) (fun y => (g₁ y, g₂ y)) x v =
      (mfderiv I 𝓘(ℝ, V₁) g₁ x v, mfderiv I 𝓘(ℝ, V₂) g₂ x v) := Prod.ext hfst hsnd
  have happ := DFunLike.congr_fun hcomp v
  change (show W from mfderiv I 𝓘(ℝ, W) (fun y => B (g₁ y, g₂ y)) x v) = _ at happ
  rw [happ, ContinuousLinearMap.comp_apply, hmf_B, hmp]
  change B (g₁ x, mfderiv I 𝓘(ℝ, V₂) g₂ x v) + B (mfderiv I 𝓘(ℝ, V₁) g₁ x v, g₂ x) = _
  exact add_comm _ _

private lemma proj_dP_proj_zero {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
    {M : Type} [TopologicalSpace M] [ChartedSpace HB M]
    {N : ℕ} {P : M → (CN N →L[ℂ] CN N)} {x : M}
    (hP : ContMDiffAt I 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ P x)
    (hidem : ∀ y, P y * P y = P y) (v : TangentSpace I x) :
    P x * (show CN N →L[ℂ] CN N from mfderiv I 𝓘(ℝ, CN N →L[ℂ] CN N) P x v) * P x = 0 := by
  let dP : CN N →L[ℂ] CN N := mfderiv I 𝓘(ℝ, CN N →L[ℂ] CN N) P x v
  have hbil : IsBoundedBilinearMap ℝ
      (fun p : (CN N →L[ℂ] CN N) × (CN N →L[ℂ] CN N) => p.1 * p.2) :=
    isBoundedBilinearMap_mul
  have hd := mfderiv_bilinear_apply hbil hP hP v
  have hfn : (fun y => P y * P y) = P := funext hidem
  rw [hfn] at hd
  change dP = dP * P x + P x * dP at hd
  have hmul : P x * dP * P x = P x * dP * P x + P x * dP * P x := by
    conv_lhs => arg 1; arg 2; rw [hd]
    rw [mul_add, add_mul]
    have h1 : P x * (dP * P x) * P x = P x * dP * P x := by
      simp only [mul_assoc, hidem x]
    have h2 : P x * (P x * dP) * P x = P x * dP * P x := by
      simp only [← mul_assoc, hidem x]
    rw [h1, h2]
  exact add_eq_left.mp hmul.symm

private lemma oneForm_of_tensorial {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : SmoothVectorField (boundaryModel n) M → M → V)
    (hadd : ∀ X Y x, B (X + Y) x = B X x + B Y x)
    (hsmul : ∀ (f : M → ℝ) (X fX : SmoothVectorField (boundaryModel n) M) (x : M),
      ContMDiff (boundaryModel n) 𝓘(ℝ, ℝ) ∞ f → (∀ y, fX y = f y • X y) →
      B fX x = f x • B X x) :
    ∃ eta : ∀ x : M, TangentSpace (boundaryModel n) x →ₗ[ℝ] V,
      ∀ X : SmoothVectorField (boundaryModel n) M, ∀ x : M, eta x (X x) = B X x := by
  have hsmulVF : ∀ (f : M → ℝ), ContMDiff (boundaryModel n) 𝓘(ℝ, ℝ) ∞ f →
      ∀ X : SmoothVectorField (boundaryModel n) M,
        ∃ fX : SmoothVectorField (boundaryModel n) M, ∀ y, fX y = f y • X y := by
    intro f hf X
    refine ⟨⟨fun y => f y • X y, fun y₀ => (contMDiffAt_section y₀).mpr ?_⟩, fun _ => rfl⟩
    let t₀ := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (boundaryModel n)) y₀
    have hX0 := (contMDiffAt_section y₀).mp (X.contMDiff y₀)
    have hev : (fun y => (t₀ ⟨y, f y • X y⟩).2) =ᶠ[nhds y₀]
        (fun y => f y • (t₀ ⟨y, X y⟩).2) := by
      filter_upwards [t₀.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ y₀)] with y hy
      exact (t₀.linear ℝ hy).map_smul _ _
    exact (hf.contMDiffAt.smul hX0).congr_of_eventuallyEq hev
  have hball : ∀ x : M, ∃ r > 0,
      Metric.ball (extChartAt (boundaryModel n) x x) (4 * r) ∩ halfSpace n ⊆
        (extChartAt (boundaryModel n) x).target := by
    intro x
    have hmem : (extChartAt (boundaryModel n) x).target ∈
        nhdsWithin (extChartAt (boundaryModel n) x x) (halfSpace n) := by
      rw [← halfSpace_eq_range]; exact extChartAt_target_mem_nhdsWithin x
    rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨δ, hδ, hsub⟩
    refine ⟨δ / 4, by linarith, fun u hu => hsub ⟨?_, hu.2⟩⟩
    have hrw : 4 * (δ / 4) = δ := by ring
    exact hrw ▸ hu.1
  choose rx hrx hrx_sub using hball
  choose Xi hXi using fun (x : M) (i : Fin n) =>
    exists_local_coord_vectorField x (hrx x) (hrx_sub x) i
  have hB_sum : ∀ {ι : Type} (S : Finset ι) (G : ι → SmoothVectorField (boundaryModel n) M)
      (x : M), B (∑ i ∈ S, G i) x = ∑ i ∈ S, B (G i) x := by
    intro ι S G x
    classical
    induction S using Finset.induction_on with
    | empty => simpa using hsmul (fun _ => 0) 0 0 x contMDiff_const (fun _ => by simp)
    | insert a S has ih => rw [Finset.sum_insert has, hadd, ih, Finset.sum_insert has]
  let deM : ∀ x : M, TangentSpace (boundaryModel n) x →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun x => mfderiv (boundaryModel n) (interiorModel n) (extChartAt (boundaryModel n) x) x
  let eta : ∀ x : M, TangentSpace (boundaryModel n) x →ₗ[ℝ] V := fun x =>
    { toFun := fun v => ∑ i : Fin n, (deM x v i) • B (Xi x i) x
      map_add' := fun v₁ v₂ => by simp [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [map_smul, mul_smul, Finset.smul_sum] }
  refine ⟨eta, fun X x => ?_⟩
  let eM := extChartAt (boundaryModel n) x
  let U : Set M := eM.source ∩ eM ⁻¹' Metric.ball (eM x) (2 * rx x)
  have hU : IsOpen U := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) Metric.isOpen_ball
  have hxU : x ∈ U := ⟨mem_extChartAt_source x, Metric.mem_ball_self (by linarith [hrx x])⟩
  rcases exists_smooth_cutoff_at (n := n) hU hxU with ⟨χ, hχ_cd, hχ_supp, hχ_one⟩
  let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (boundaryModel n)) x
  have hbase : triv.baseSet = eM.source := by simp [triv, eM]
  let fi : Fin n → M → ℝ := fun i y => χ y * (triv ⟨y, X y⟩).2 i
  have hfi_cd : ∀ i : Fin n, ContMDiff (boundaryModel n) 𝓘(ℝ, ℝ) ∞ (fi i) := by
    intro i y₀
    by_cases hy₀ : y₀ ∈ U
    · have hyb : y₀ ∈ triv.baseSet := hbase ▸ hy₀.1
      let ty₀ := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (boundaryModel n)) y₀
      have hyt : y₀ ∈ ty₀.baseSet := mem_baseSet_trivializationAt _ _ y₀
      have hX0 := (contMDiffAt_section y₀).mp (X.contMDiff y₀)
      have hcc_on : ContMDiffOn (boundaryModel n)
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∞
          (fun z => (ty₀.coordChangeL ℝ triv z :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
          (ty₀.baseSet ∩ triv.baseSet) := contMDiffOn_coordChangeL ty₀ triv
      have hcc := (hcc_on y₀ ⟨hyt, hyb⟩).contMDiffAt
        ((ty₀.open_baseSet.inter triv.open_baseSet).mem_nhds ⟨hyt, hyb⟩)
      have htr : ContMDiffAt (boundaryModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
          (fun y => (triv ⟨y, X y⟩).2) y₀ := by
        refine (hcc.clm_apply hX0).congr_of_eventuallyEq ?_
        filter_upwards [(ty₀.open_baseSet.inter triv.open_baseSet).mem_nhds ⟨hyt, hyb⟩] with y hy
        have hcc_eq := ty₀.coordChangeL_apply (R := ℝ) triv hy (ty₀ ⟨y, X y⟩).2
        rw [ty₀.symm_apply_apply_mk hy.1] at hcc_eq
        exact hcc_eq.symm
      exact hχ_cd.contMDiffAt.mul
        ((EuclideanSpace.proj i).contDiff.contMDiff.contMDiffAt.comp y₀ htr)
    · have hnot : y₀ ∉ tsupport χ := fun h => hy₀ (hχ_supp h)
      have hev : fi i =ᶠ[nhds y₀] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
        have h0 : χ y = 0 := by by_contra hne; exact hy (subset_tsupport χ hne)
        simp [fi, h0]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  choose Yi hYi using fun i : Fin n => hsmulVF (fi i) (hfi_cd i) (Xi x i)
  let Zf : SmoothVectorField (boundaryModel n) M := ∑ i : Fin n, Yi i
  have hZ_eq : ∀ y : M, Zf y = χ y • X y := by
    intro y
    have hs : ∀ S : Finset (Fin n),
        (∑ i ∈ S, Yi i : SmoothVectorField (boundaryModel n) M) y =
          ∑ i ∈ S, fi i y • Xi x i y := by
      intro S
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a S has ih =>
        rw [Finset.sum_insert has, ContMDiffSection.coe_add, Pi.add_apply, hYi a y, ih,
          Finset.sum_insert has]
    change (∑ i : Fin n, Yi i : SmoothVectorField (boundaryModel n) M) y = _
    rw [hs Finset.univ]
    by_cases hχ0 : χ y = 0
    · simp [fi, hχ0]
    · have hyU : y ∈ U := hχ_supp (subset_tsupport χ hχ0)
      have hyb : y ∈ triv.baseSet := hbase ▸ hyU.1
      have hys_c : y ∈ (chartAt (EuclideanHalfSpace n) x).source := by simpa [eM] using hyU.1
      have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
      have hmd : MDifferentiableAt (boundaryModel n) (interiorModel n) eM y :=
        (contMDiffAt_extChartAt' (I := boundaryModel n) (n := ∞) hys_c).mdifferentiableAt hinf
      let deMy : TangentSpace (boundaryModel n) y →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        mfderiv (boundaryModel n) (interiorModel n) eM y
      have htriv_mf : ∀ w : TangentSpace (boundaryModel n) y, (triv ⟨y, w⟩).2 = deMy w := fun w => by
        simp only [deMy, mfderiv, hmd, ↓reduceIte, triv, TangentBundle.trivializationAt_apply,
          writtenInExtChartAt, eM, Function.comp_def]; rfl
      have hL : (triv ⟨y, ∑ i : Fin n, fi i y • Xi x i y⟩).2 = (triv ⟨y, χ y • X y⟩).2 := by
        rw [htriv_mf, map_sum, (triv.linear ℝ hyb).map_smul]
        ext j
        have hXi' : ∀ k : Fin n, deMy (Xi x k y) = stdVec n k := fun k => hXi x k y hyU.1 hyU.2
        simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, PiLp.smul_apply, smul_eq_mul,
          hXi', stdVec_apply, mul_ite, mul_one, mul_zero, fi]
        rw [Finset.sum_eq_single j (fun k _ hkj => if_neg (Ne.symm hkj))
          (fun hnot => absurd (Finset.mem_univ j) hnot), if_pos rfl]
      have hsy := congrArg (triv.symm y) hL
      rwa [triv.symm_apply_apply_mk hyb, triv.symm_apply_apply_mk hyb] at hsy
  have hχx : χ x = 1 := hχ_one.self_of_nhds
  have hBZ1 : B Zf x = B X x := by
    have h1 := hsmul χ X Zf x hχ_cd hZ_eq
    rwa [hχx, one_smul] at h1
  have hBZ2 : B Zf x = eta x (X x) := by
    rw [show Zf = ∑ i ∈ (Finset.univ : Finset (Fin n)), Yi i from rfl,
      hB_sum Finset.univ Yi x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsmul (fi i) (Xi x i) (Yi i) x (hfi_cd i) (hYi i)]
    congr 1
    dsimp [fi]; rw [hχx, one_mul]
    have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hmd : MDifferentiableAt (boundaryModel n) (interiorModel n) eM x :=
      (contMDiffAt_extChartAt (I := boundaryModel n) (n := ∞)).mdifferentiableAt hinf
    classical
    have hm : deM x = if MDifferentiableAt (boundaryModel n) (interiorModel n) eM x then
        fderivWithin ℝ (writtenInExtChartAt (boundaryModel n) (interiorModel n) x eM)
          (Set.range (boundaryModel n)) (extChartAt (boundaryModel n) x x) else 0 := rfl
    rw [hm, if_pos hmd]; rfl
  rw [← hBZ2, hBZ1]

private lemma extends_trivial_case (n : ℕ) [NeZero n]
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (boundaryModel n) ∞ M]
    (gM : RiemannianMetric (boundaryModel n) M)
    (Mtilde : Type) [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    (gtilde : RiemannianMetric (interiorModel n) Mtilde)
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ∞ F E (boundaryModel n)]
    (h : HermitianMetric (boundaryModel n) F E)
    (nabla : CompatibleConnection (boundaryModel n) F E h)
    (hcase : IsEmpty M ∨ Subsingleton F) :
    ExtendsToDouble n M gM Mtilde gtilde dbl F E h nabla := by
  let Z : VectorBundleCore ℂ Mtilde F Unit :=
    { baseSet := fun _ => Set.univ
      isOpen_baseSet := fun _ => isOpen_univ
      indexAt := fun _ => ()
      mem_baseSet_at := fun _ => Set.mem_univ _
      coordChange := fun _ _ _ => ContinuousLinearMap.id ℂ F
      coordChange_self := fun _ _ _ _ => rfl
      continuousOn_coordChange := fun _ _ => continuousOn_const
      coordChange_comp := fun _ _ _ _ _ _ => rfl }
  have vbR : VectorBundle ℝ F Z.Fiber :=
    vbc_real_and_smooth (n := n) Z (fun _ _ => contMDiffOn_const)
  have smB : ContMDiffVectorBundle ∞ F Z.Fiber (interiorModel n) :=
    vbc_smooth (n := n) Z (fun _ _ => contMDiffOn_const)
  have hsubQ : ∀ q : Mtilde, Subsingleton (Z.Fiber q) := fun q => by
    rcases hcase with hemp | hsub
    · exfalso
      have hcov : q ∈ Set.range dbl.embed₁ ∪ Set.range dbl.embed₂ := dbl.cover ▸ Set.mem_univ q
      rcases hcov with ⟨x, _⟩ | ⟨y, _⟩
      · exact hemp.false x
      · exact hemp.false y
    · exact hsub
  have hsubE : ∀ x : M, Subsingleton (E x) := fun x => by
    rcases hcase with hemp | hsub
    · exact (hemp.false x).elim
    · let t := trivializationAt F E x
      have hx := mem_baseSet_trivializationAt F E x
      exact ⟨fun u v => by
        have he : (t ⟨x, u⟩).2 = (t ⟨x, v⟩).2 := Subsingleton.elim _ _
        have hs := congrArg (t.symm x) he
        rwa [t.symm_apply_apply_mk hx, t.symm_apply_apply_mk hx] at hs⟩
  let htilde : HermitianMetric (interiorModel n) F Z.Fiber :=
    { inner := fun _ _ _ => 0
      add_right := fun _ _ _ _ => by simp
      smul_right := fun _ _ _ _ => by simp
      conj_symm := fun _ _ _ => by simp
      pos_re := fun q u hu => (hu (@Subsingleton.elim _ (hsubQ q) u 0)).elim
      smooth := fun _ _ => contMDiff_const }
  let nablatilde : CompatibleConnection (interiorModel n) F Z.Fiber htilde :=
    { covDeriv := fun _ _ => zeroSec (interiorModel n) F Z.Fiber
      add_vec := fun _ _ _ q => @Subsingleton.elim _ (hsubQ q) _ _
      smul_vec := fun _ _ _ _ q _ _ => @Subsingleton.elim _ (hsubQ q) _ _
      add_sec := fun _ _ _ q => @Subsingleton.elim _ (hsubQ q) _ _
      smul_const := fun _ _ _ _ q _ => @Subsingleton.elim _ (hsubQ q) _ _
      leibniz := fun _ _ _ _ q _ _ => @Subsingleton.elim _ (hsubQ q) _ _
      metric_compat := fun _ _ _ _ => by
        dsimp only [htilde]; rw [mfderiv_const, zero_apply]; exact (add_zero 0).symm }
  let iso : ∀ x : M, E x ≃ₗ[ℂ] Z.Fiber (dbl.embed₁ x) := fun x =>
    { toFun := fun _ => 0
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      invFun := fun _ => 0
      left_inv := fun u => @Subsingleton.elim _ (hsubE x) 0 u
      right_inv := fun v => @Subsingleton.elim _ (hsubQ _) 0 v }
  refine ⟨Z.Fiber, inferInstance, inferInstance, Z.toTopologicalSpace,
    inferInstance, Z.fiberBundle, vbR, Z.vectorBundle, smB, htilde, nablatilde, iso,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (zeroSec (interiorModel n) F Z.Fiber).contMDiff.comp
      (dbl.smooth₁.comp (contMDiff_proj E))
  · intro _; exact (zeroSec (boundaryModel n) F E).contMDiff
  · intro _
    exact ⟨zeroSec (interiorModel n) F Z.Fiber, fun _ => @Subsingleton.elim _ (hsubQ _) _ _⟩
  · intro x u v
    have hu : u = 0 := @Subsingleton.elim _ (hsubE x) u 0
    subst hu; simp [htilde, herm_zero_left]
  · intro _ _ _ _ _ _ _; exact @Subsingleton.elim _ (hsubQ _) _ _

private noncomputable def mkProjVBC {Mtilde F : Type} [TopologicalSpace Mtilde]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {N r : ℕ}
    (Ptilde : Mtilde → (CN N →L[ℂ] CN N))
    (A : Mtilde → Mtilde → (CN r →L[ℂ] CN N))
    (Linv : Mtilde → Mtilde → (CN N →L[ℂ] CN r))
    (eF : F ≃L[ℂ] CN r)
    (hBopen : ∀ q₀, IsOpen {q | ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ)})
    (hBmem : ∀ q₀, ‖Ptilde q₀ - Ptilde q₀‖ < (1 / 8 : ℝ))
    (hA_range : ∀ q₀ q v, Ptilde q (A q₀ q v) = A q₀ q v)
    (hLinv_left : ∀ q₀ q, ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ) →
      ∀ v : CN r, Linv q₀ q (A q₀ q v) = v)
    (hLinv_right : ∀ q₀ q, ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ) →
      ∀ w : CN N, Ptilde q w = w → A q₀ q (Linv q₀ q w) = w)
    (hcont : ∀ q₁ q₂, ContinuousOn
      (fun q => (eF.symm : CN r →L[ℂ] F).comp
        ((Linv q₂ q).comp ((A q₁ q).comp (eF : F →L[ℂ] CN r))))
      ({q | ‖Ptilde q - Ptilde q₁‖ < (1 / 8 : ℝ)} ∩
        {q | ‖Ptilde q - Ptilde q₂‖ < (1 / 8 : ℝ)})) :
    VectorBundleCore ℂ Mtilde F Mtilde where
  baseSet q₀ := {q | ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ)}
  isOpen_baseSet := hBopen
  indexAt := id
  mem_baseSet_at := hBmem
  coordChange q₁ q₂ q :=
    (eF.symm : CN r →L[ℂ] F).comp ((Linv q₂ q).comp ((A q₁ q).comp (eF : F →L[ℂ] CN r)))
  coordChange_self q₁ q hq v := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [hLinv_left q₁ q hq (eF v), eF.symm_apply_apply]
  continuousOn_coordChange := hcont
  coordChange_comp q₁ q₂ q₃ q hq v := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      eF.apply_symm_apply]
    rw [hLinv_right q₂ q hq.1.2 _ (hA_range q₁ q (eF v))]

private lemma extend_skew_tensorial_form {n N : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {gM : RiemannianMetric (boundaryModel n) M}
    {Mtilde : Type} [TopologicalSpace Mtilde] [T2Space Mtilde]
    [SecondCountableTopology Mtilde] [CompactSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde] [IsManifold (interiorModel n) ∞ Mtilde]
    {gtilde : RiemannianMetric (interiorModel n) Mtilde}
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
    (Bop : SmoothVectorField (boundaryModel n) M → M → (CN N →L[ℂ] CN N))
    (hBop_cd : ∀ X, ContMDiff (boundaryModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ (Bop X))
    (hBop_add : ∀ X Y x, Bop (X + Y) x = Bop X x + Bop Y x)
    (hBop_smul : ∀ (f : M → ℝ) (X fX : SmoothVectorField (boundaryModel n) M) (x : M),
      ContMDiff (boundaryModel n) 𝓘(ℝ, ℝ) ∞ f → (∀ y, fX y = f y • X y) →
      Bop fX x = f x • Bop X x)
    (hBop_skew : ∀ X x, ContinuousLinearMap.adjoint (Bop X x) = -Bop X x) :
    ∃ Btilde : ∀ q : Mtilde, TangentSpace (interiorModel n) q →ₗ[ℝ] (CN N →L[ℂ] CN N),
      (∀ Xtilde : SmoothVectorField (interiorModel n) Mtilde,
        ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ (fun q => Btilde q (Xtilde q))) ∧
      (∀ q v, ContinuousLinearMap.adjoint (Btilde q v) = -Btilde q v) ∧
      (∀ (X : SmoothVectorField (boundaryModel n) M) (x : M),
        Btilde (dbl.embed₁ x)
          (mfderiv (boundaryModel n) (interiorModel n) dbl.embed₁ x (X x)) = Bop X x) := by
  rcases oneForm_of_tensorial Bop hBop_add hBop_smul with ⟨eta, heta⟩
  rcases global_extend_one_form dbl eta (fun X => by simpa [heta X] using hBop_cd X) with
    ⟨eta₀, heta₀_cd, heta₀_ext⟩
  let Btilde : ∀ q : Mtilde, TangentSpace (interiorModel n) q →ₗ[ℝ] (CN N →L[ℂ] CN N) :=
    fun q =>
      { toFun := fun v => (1 / 2 : ℝ) • (eta₀ q v - adjointRLM N N (eta₀ q v))
        map_add' := fun v₁ v₂ => by simp only [map_add, smul_add, smul_sub]; abel
        map_smul' := fun a v => by
          have hsc := smul_comm (1 / 2 : ℝ) a (eta₀ q v - adjointRLM N N (eta₀ q v))
          rw [(eta₀ q).map_smul, (adjointRLM N N).map_smul,
            ← smul_sub a (eta₀ q v) (adjointRLM N N (eta₀ q v)), hsc]; rfl }
  have hBt_cd : ∀ Xtilde : SmoothVectorField (interiorModel n) Mtilde,
      ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ (fun q => Btilde q (Xtilde q)) :=
    fun Xtilde =>
      (contMDiff_const (I := interiorModel n) (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).smul
        ((heta₀_cd Xtilde).sub ((adjointRLM N N).contDiff.contMDiff.comp (heta₀_cd Xtilde)))
  have hBt_skew : ∀ q v, ContinuousLinearMap.adjoint (Btilde q v) = -Btilde q v := fun q v => by
    change adjointRLM N N ((1 / 2 : ℝ) • (eta₀ q v - adjointRLM N N (eta₀ q v))) =
      -((1 / 2 : ℝ) • (eta₀ q v - adjointRLM N N (eta₀ q v)))
    rw [(adjointRLM N N).map_smul, (adjointRLM N N).map_sub, adjointRLM_apply, adjointRLM_apply,
      ContinuousLinearMap.adjoint_adjoint]
    have hneg : ContinuousLinearMap.adjoint (eta₀ q v) - eta₀ q v =
        -(eta₀ q v - ContinuousLinearMap.adjoint (eta₀ q v)) :=
      (neg_sub (eta₀ q v) (ContinuousLinearMap.adjoint (eta₀ q v))).symm
    rw [hneg, smul_neg]
  refine ⟨Btilde, hBt_cd, hBt_skew, fun X x => ?_⟩
  change (1 / 2 : ℝ) • _ = Bop X x
  rw [heta₀_ext x (X x), heta X x, adjointRLM_apply, hBop_skew X x, sub_neg_eq_add]
  exact half_add_self_clm (Bop X x)

private lemma extend_skew_connection_form {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {gM : RiemannianMetric (boundaryModel n) M}
    {Mtilde : Type} [TopologicalSpace Mtilde] [T2Space Mtilde] [SecondCountableTopology Mtilde]
    [CompactSpace Mtilde] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {gtilde : RiemannianMetric (interiorModel n) Mtilde}
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ∞ F E (boundaryModel n)]
    (h : HermitianMetric (boundaryModel n) F E)
    (nabla : CompatibleConnection (boundaryModel n) F E h)
    (hinf : (∞ : WithTop ℕ∞) ≠ 0)
    {N : ℕ}
    (s : Fin N → ContMDiffSection (boundaryModel n) F ∞ E)
    (hpars : ∀ (x : M) (u : E x), u = ∑ k, h.inner x (s k x) u • s k x)
    (J : ∀ x : M, E x →ₗ[ℂ] CN N)
    (hJ_sec_cd : ∀ t : ContMDiffSection (boundaryModel n) F ∞ E,
      ContMDiff (boundaryModel n) 𝓘(ℝ, CN N) ∞ (fun x => J x (t x)))
    (hJ_entry : ∀ (x : M) (u : E x) (k : Fin N), J x u k = h.inner x (s k x) u)
    (P : M → (CN N →L[ℂ] CN N))
    (hclm_sum_entry : ∀ (c : Fin N → Fin N → ℂ) (w : CN N) (l : Fin N),
      ((∑ j : Fin N, ∑ k : Fin N, c j k • rankOneCLM j k : CN N →L[ℂ] CN N) w) l =
        ∑ k : Fin N, c l k * w k)
    (hP_apply : ∀ (x : M) (w : CN N), P x w = J x (∑ k : Fin N, w k • s k x))
    (hP_J : ∀ (x : M) (u : E x), P x (J x u) = J x u)
    (hmat_cd : ∀ (c : Fin N → Fin N → M → ℂ),
      (∀ l k, ContMDiff (boundaryModel n) 𝓘(ℝ, ℂ) ∞ (c l k)) →
      ContMDiff (boundaryModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞
        (fun x => ∑ l : Fin N, ∑ k : Fin N, c l k x • rankOneCLM l k))
    (hP_cd : ContMDiff (boundaryModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ P)
    (hP_sa : ∀ x, ContinuousLinearMap.adjoint (P x) = P x)
    (hP_idem : ∀ x, P x * P x = P x) :
    ∃ Btilde : ∀ q : Mtilde, TangentSpace (interiorModel n) q →ₗ[ℝ] (CN N →L[ℂ] CN N),
      (∀ Xtilde : SmoothVectorField (interiorModel n) Mtilde,
        ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞
          (fun q => Btilde q (Xtilde q))) ∧
      (∀ q v, ContinuousLinearMap.adjoint (Btilde q v) = -Btilde q v) ∧
      (∀ (X : SmoothVectorField (boundaryModel n) M)
         (t : ContMDiffSection (boundaryModel n) F ∞ E) (x : M),
        J x (nabla.covDeriv X t x) =
          P x ((show CN N from mfderiv (boundaryModel n) 𝓘(ℝ, CN N)
            (fun y => J y (t y)) x (X x)) +
            Btilde (dbl.embed₁ x)
              (mfderiv (boundaryModel n) (interiorModel n) dbl.embed₁ x (X x))
              (J x (t x)))) := by
  let Γop : SmoothVectorField (boundaryModel n) M → M → (CN N →L[ℂ] CN N) := fun X x =>
    ∑ k : Fin N, ∑ l : Fin N, h.inner x (s k x) (nabla.covDeriv X (s l) x) • rankOneCLM k l
  let Bop : SmoothVectorField (boundaryModel n) M → M → (CN N →L[ℂ] CN N) := fun X x =>
    P x * Γop X x * P x
  have hΓ_cd : ∀ X, ContMDiff (boundaryModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ (Γop X) :=
    fun X => hmat_cd _ fun k l => h.smooth (s k) (nabla.covDeriv X (s l))
  have hBop_cd : ∀ X, ContMDiff (boundaryModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ (Bop X) := fun X => by
    have hmb : IsBoundedBilinearMap ℝ
        (fun p : (CN N →L[ℂ] CN N) × (CN N →L[ℂ] CN N) => p.1 * p.2) :=
      { add_left := add_mul, smul_left := fun _ _ _ => rfl, add_right := mul_add,
        smul_right := fun a A B => ContinuousLinearMap.ext fun v => map_smul A (a : ℂ) (B v),
        bound := ⟨1, zero_lt_one, fun A B => by rw [one_mul]; exact norm_mul_le A B⟩ }
    exact hmb.contDiff.contMDiff.comp
      ((hmb.contDiff.contMDiff.comp (hP_cd.prodMk_space (hΓ_cd X))).prodMk_space hP_cd)
  have hBop_add : ∀ X Y x, Bop (X + Y) x = Bop X x + Bop Y x := fun X Y x => by
    have hΓ : Γop (X + Y) x = Γop X x + Γop Y x := by
      dsimp only [Γop]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by
        rw [nabla.add_vec, h.add_right]
        exact add_smul _ _ (rankOneCLM k l)
    simp only [Bop, hΓ, mul_add, add_mul]
  have hBop_smul : ∀ (f : M → ℝ) (X fX : SmoothVectorField (boundaryModel n) M) (x : M),
      ContMDiff (boundaryModel n) 𝓘(ℝ, ℝ) ∞ f → (∀ y, fX y = f y • X y) →
      Bop fX x = f x • Bop X x := fun f X fX x hf hfX => by
    have hΓ : Γop fX x = f x • Γop X x := by
      simp only [Γop, nabla.smul_vec f X fX _ x hf hfX, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      change h.inner x (s k x) ((f x : ℂ) • nabla.covDeriv X (s l) x) • rankOneCLM k l = _
      rw [h.smul_right]; ext w j; simp [mul_assoc]
    refine ContinuousLinearMap.ext fun v => ?_
    change P x (Γop fX x (P x v)) = (f x : ℂ) • P x (Γop X x (P x v))
    rw [hΓ]; exact map_smul (P x) (f x : ℂ) (Γop X x (P x v))
  have hBop_skew : ∀ X x, ContinuousLinearMap.adjoint (Bop X x) = -Bop X x := by
    intro X x
    let dP : CN N →L[ℂ] CN N := mfderiv (boundaryModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) P x (X x)
    have hΓ_sum : Γop X x + ContinuousLinearMap.adjoint (Γop X x) = dP := by
      refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun z => ?_
      rw [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
      have hΓ_in : ∀ a b : CN N, @inner ℂ (CN N) _ a (Γop X x b) =
          ∑ k : Fin N, ∑ l : Fin N,
            starRingEnd ℂ (a k) * h.inner x (s k x) (nabla.covDeriv X (s l) x) * b l := by
        intro a b; rw [cn_inner_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hclm_sum_entry, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      have hcs : @inner ℂ (CN N) _ (Γop X x z) w =
          starRingEnd ℂ (@inner ℂ (CN N) _ w (Γop X x z)) := (inner_conj_symm _ _).symm
      rw [hcs, hΓ_in z w, hΓ_in w z, map_sum]
      conv_lhs => arg 2; arg 2; ext l; rw [map_sum]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      have hlhs : (∑ k : Fin N, ((∑ l : Fin N,
            starRingEnd ℂ (z k) * h.inner x (s k x) (nabla.covDeriv X (s l) x) * w l) +
          ∑ l : Fin N, starRingEnd ℂ (starRingEnd ℂ (w l) *
            h.inner x (s l x) (nabla.covDeriv X (s k) x) * z k))) =
          ∑ k : Fin N, ∑ l : Fin N, starRingEnd ℂ (z k) *
            (show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ)
              (fun y => h.inner y (s k y) (s l y)) x (X x)) * w l := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, h.conj_symm,
          nabla.metric_compat X (s k) (s l) x]
        ring
      rw [hlhs]
      let ev : (CN N →L[ℂ] CN N) →L[ℝ] ℂ :=
        LinearMap.mkContinuous
          { toFun := fun L => @inner ℂ (CN N) _ z (L w)
            map_add' := fun _ _ => by simp
            map_smul' := fun a L => by
              change @inner ℂ (CN N) _ z ((a : ℂ) • L w) = (a : ℂ) * @inner ℂ (CN N) _ z (L w)
              rw [inner_smul_right] }
          (‖z‖ * ‖w‖)
          (fun L => by
            calc ‖@inner ℂ (CN N) _ z (L w)‖ ≤ ‖z‖ * ‖L w‖ := norm_inner_le_norm _ _
              _ ≤ ‖z‖ * (‖L‖ * ‖w‖) := mul_le_mul_of_nonneg_left (L.le_opNorm w) (norm_nonneg z)
              _ = ‖z‖ * ‖w‖ * ‖L‖ := by ring)
      have hev_comp : (show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ)
          (fun y => ev (P y)) x (X x)) = ev dP := by
        have hc := mfderiv_comp x ev.hasFDerivAt.differentiableAt.mdifferentiableAt
          (hP_cd.contMDiffAt.mdifferentiableAt hinf)
        have h1 : mfderiv 𝓘(ℝ, CN N →L[ℂ] CN N) 𝓘(ℝ, ℂ) ev (P x) = ev := by
          rw [mfderiv_eq_fderiv]; exact ev.hasFDerivAt.fderiv
        rw [h1] at hc; exact DFunLike.congr_fun hc (X x)
      change _ = ev dP
      rw [← hev_comp]
      have hev_fn : (fun y => ev (P y)) = fun y =>
          ∑ k : Fin N, ∑ l : Fin N, starRingEnd ℂ (z k) * h.inner y (s k y) (s l y) * w l := by
        ext y; dsimp [ev]; rw [cn_inner_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hP_apply y w, hJ_entry, herm_sum_right, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [h.smul_right]; ring
      rw [hev_fn]
      have hmf_sum : ∀ {ι : Type} (S : Finset ι) (g : ι → M → ℂ),
          (∀ i ∈ S, MDifferentiableAt (boundaryModel n) 𝓘(ℝ, ℂ) (g i) x) →
          (show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ) (fun y => ∑ i ∈ S, g i y) x (X x)) =
            ∑ i ∈ S, (show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ) (g i) x (X x)) := by
        intro ι S g hg
        classical
        induction S using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact DFunLike.congr_fun mfderiv_const (X x)
        | insert a S has ih =>
          have hdS : MDifferentiableAt (boundaryModel n) 𝓘(ℝ, ℂ) (fun y => ∑ i ∈ S, g i y) x := by
            have hgS : ∀ i ∈ S, MDifferentiableAt (boundaryModel n) 𝓘(ℝ, ℂ) (g i) x :=
              fun i hi => hg i (Finset.mem_insert_of_mem hi)
            clear ih has hg
            induction S using Finset.induction_on with
            | empty => exact mdifferentiableAt_const
            | insert b T hbt ihT =>
              simp_rw [Finset.sum_insert hbt]
              exact (hgS b (Finset.mem_insert_self b T)).add
                (ihT fun i hi => hgS i (Finset.mem_insert_of_mem hi))
          have hfnS : (fun y => ∑ i ∈ insert a S, g i y) = (fun y => g a y + ∑ i ∈ S, g i y) :=
            funext fun y => Finset.sum_insert has
          have hadd : (show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ)
                (fun y => g a y + ∑ i ∈ S, g i y) x (X x)) =
              (show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ) (g a) x (X x)) +
              (show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ) (fun y => ∑ i ∈ S, g i y) x (X x)) :=
            DFunLike.congr_fun (mfderiv_add (hg a (Finset.mem_insert_self a S)) hdS) (X x)
          refine (congrArg (fun f : M → ℂ =>
            (show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ) f x (X x))) hfnS).trans (hadd.trans ?_)
          rw [ih fun i hi => hg i (Finset.mem_insert_of_mem hi), Finset.sum_insert has]
      have hlin_c : ∀ (c₁ c₂ : ℂ) (g : M → ℂ),
          MDifferentiableAt (boundaryModel n) 𝓘(ℝ, ℂ) g x →
          (show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ) (fun y => c₁ * g y * c₂) x (X x)) =
            c₁ * (show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ) g x (X x)) * c₂ := by
        intro c₁ c₂ g hg
        let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℂ ℂ (c₁ * c₂)).restrictScalars ℝ
        have hfn : (fun y => c₁ * g y * c₂) = L ∘ g := by ext y; dsimp [L]; ring
        rw [hfn]
        have hc := mfderiv_comp x L.hasFDerivAt.differentiableAt.mdifferentiableAt hg
        have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) L (g x) = L := by
          rw [mfderiv_eq_fderiv]; exact L.hasFDerivAt.fderiv
        rw [h1] at hc
        have happ : (show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ) (L ∘ g) x (X x)) =
            c₁ * c₂ * (show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ) g x (X x)) :=
          DFunLike.congr_fun hc (X x)
        exact happ.trans (by ring)
      have hmd_term : ∀ k l : Fin N, MDifferentiableAt (boundaryModel n) 𝓘(ℝ, ℂ)
          (fun y => starRingEnd ℂ (z k) * h.inner y (s k y) (s l y) * w l) x := fun k l => by
        let L : ℂ →L[ℝ] ℂ :=
          (ContinuousLinearMap.mul ℂ ℂ (starRingEnd ℂ (z k) * w l)).restrictScalars ℝ
        have hfn : (fun y => starRingEnd ℂ (z k) * h.inner y (s k y) (s l y) * w l) =
            L ∘ (fun y => h.inner y (s k y) (s l y)) := by ext y; dsimp [L]; ring
        rw [hfn]
        exact (L.contDiff.contMDiff.comp (h.smooth (s k) (s l))).contMDiffAt.mdifferentiableAt hinf
      symm
      refine (hmf_sum (Finset.univ : Finset (Fin N))
        (fun k y => ∑ l : Fin N, starRingEnd ℂ (z k) * h.inner y (s k y) (s l y) * w l)
        (fun k _ => by
          have hS : ∀ T : Finset (Fin N), MDifferentiableAt (boundaryModel n) 𝓘(ℝ, ℂ)
              (fun y => ∑ l ∈ T, starRingEnd ℂ (z k) * h.inner y (s k y) (s l y) * w l) x := by
            intro T
            induction T using Finset.induction_on with
            | empty => exact mdifferentiableAt_const
            | insert a T hat ih => simp_rw [Finset.sum_insert hat]; exact (hmd_term k a).add ih
          exact hS Finset.univ)).trans ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      refine (hmf_sum (Finset.univ : Finset (Fin N))
        (fun l y => starRingEnd ℂ (z k) * h.inner y (s k y) (s l y) * w l)
        (fun l _ => hmd_term k l)).trans ?_
      exact Finset.sum_congr rfl fun l _ =>
        hlin_c _ _ _ ((h.smooth (s k) (s l)).contMDiffAt.mdifferentiableAt hinf)
    have hadj : ContinuousLinearMap.adjoint (Bop X x) =
        P x * ContinuousLinearMap.adjoint (Γop X x) * P x := by
      change ContinuousLinearMap.adjoint (((P x).comp (Γop X x)).comp (P x)) = _
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hP_sa x]; rfl
    refine eq_neg_of_add_eq_zero_right ?_
    rw [hadj]; dsimp [Bop]; rw [← add_mul, ← mul_add, hΓ_sum]
    exact proj_dP_proj_zero hP_cd.contMDiffAt hP_idem (X x)
  have hnabla_gauss : ∀ (X : SmoothVectorField (boundaryModel n) M)
      (t : ContMDiffSection (boundaryModel n) F ∞ E) (x : M),
      J x (nabla.covDeriv X t x) =
        P x ((show CN N from mfderiv (boundaryModel n) 𝓘(ℝ, CN N) (fun y => J y (t y)) x (X x)) +
          Bop X x (J x (t x))) := by
    intro X t x
    let w : M → CN N := fun y => J y (t y)
    have hw_cd : ContMDiff (boundaryModel n) 𝓘(ℝ, CN N) ∞ w := hJ_sec_cd t
    let fl : Fin N → M → ℂ := fun l y => h.inner y (s l y) (t y)
    have hfl_cd : ∀ l, ContMDiff (boundaryModel n) 𝓘(ℝ, ℂ) ∞ (fl l) := fun l => h.smooth (s l) t
    have ht_eq : t = ∑ l : Fin N, smulSec (hfl_cd l) (s l) := by
      ext y
      have hs : ∀ S : Finset (Fin N),
          (∑ l ∈ S, smulSec (hfl_cd l) (s l) : ContMDiffSection (boundaryModel n) F ∞ E) y =
            ∑ l ∈ S, fl l y • s l y := by
        intro S
        induction S using Finset.induction_on with
        | empty => rfl
        | insert a S has ih =>
          rw [Finset.sum_insert has, ContMDiffSection.coe_add, Pi.add_apply, ih,
            Finset.sum_insert has]; rfl
      rw [hs Finset.univ]; exact hpars y (t y)
    have hcov_sum : ∀ S : Finset (Fin N),
        nabla.covDeriv X (∑ l ∈ S, smulSec (hfl_cd l) (s l)) x =
          ∑ l ∈ S, ((show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ) (fl l) x (X x)) • s l x +
            fl l x • nabla.covDeriv X (s l) x) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using nabla.smul_const X 0 0 0 x (fun _ => by simp)
      | insert a S has ih =>
        rw [Finset.sum_insert has, nabla.add_sec,
          nabla.leibniz X (fl a) (s a) (smulSec (hfl_cd a) (s a)) x (hfl_cd a) (fun _ => rfl),
          ih, Finset.sum_insert has]
    have hcov_t : nabla.covDeriv X t x =
        ∑ l : Fin N, ((show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ) (fl l) x (X x)) • s l x +
          fl l x • nabla.covDeriv X (s l) x) := by
      conv_lhs => rw [ht_eq]; exact hcov_sum Finset.univ
    have hdw_coord : ∀ l : Fin N,
        (show CN N from mfderiv (boundaryModel n) 𝓘(ℝ, CN N) w x (X x)) l =
          (show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ) (fl l) x (X x)) := by
      intro l
      let pr : CN N →L[ℝ] ℂ := (EuclideanSpace.proj l : CN N →L[ℂ] ℂ).restrictScalars ℝ
      have hc := mfderiv_comp x pr.hasFDerivAt.differentiableAt.mdifferentiableAt
        (hw_cd.contMDiffAt.mdifferentiableAt hinf)
      have h1 : mfderiv 𝓘(ℝ, CN N) 𝓘(ℝ, ℂ) pr (w x) = pr := by
        rw [mfderiv_eq_fderiv]; exact pr.hasFDerivAt.fderiv
      have hprw : (pr : CN N → ℂ) ∘ w = fl l := funext fun y => hJ_entry y (t y) l
      rw [h1, hprw] at hc; exact (DFunLike.congr_fun hc (X x)).symm
    let dw : CN N := mfderiv (boundaryModel n) 𝓘(ℝ, CN N) w x (X x)
    have hJ_cov : J x (nabla.covDeriv X t x) = P x dw + Γop X x (w x) := by
      rw [hcov_t, hP_apply]
      ext k
      rw [PiLp.add_apply, hclm_sum_entry]
      rw [hJ_entry, hJ_entry]
      simp only [herm_sum_right, h.add_right, h.smul_right, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun l _ =>
          (h.smul_right x (show ℂ from mfderiv (boundaryModel n) 𝓘(ℝ, ℂ) (fl l) x (X x))
            (s k x) (s l x)).trans
            (congrArg (· * h.inner x (s k x) (s l x)) (hdw_coord l).symm)
      · exact Finset.sum_congr rfl fun l _ => by
          dsimp only [fl, w]; rw [hJ_entry]; exact mul_comm _ _
    calc J x (nabla.covDeriv X t x) = P x (J x (nabla.covDeriv X t x)) := (hP_J x _).symm
      _ = P x (P x dw) + P x (Γop X x (P x (w x))) := by
          rw [hJ_cov, map_add]; congr 3; exact (hP_J x (t x)).symm
      _ = P x (dw + Bop X x (w x)) := by
          rw [map_add]
          have h1 : P x (P x dw) = P x dw := DFunLike.congr_fun (hP_idem x) dw
          have h2 : P x (Bop X x (w x)) = P x (Γop X x (P x (w x))) := by
            change (P x * (P x * Γop X x * P x)) (w x) = (P x * Γop X x * P x) (w x)
            rw [← mul_assoc, ← mul_assoc, hP_idem x]
          rw [h1, h2]
  rcases extend_skew_tensorial_form dbl Bop hBop_cd hBop_add hBop_smul hBop_skew with
    ⟨Btilde, hBt_cd, hBt_skew, hBt_ext⟩
  exact ⟨Btilde, hBt_cd, hBt_skew, fun X t x => by rw [hBt_ext X x]; exact hnabla_gauss X t x⟩

private lemma smooth_proj_coordChange {n N r : ℕ}
    {Mtilde : Type} [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Ptilde : Mtilde → (CN N →L[ℂ] CN N))
    (A : Mtilde → Mtilde → (CN r →L[ℂ] CN N))
    (Linv : Mtilde → Mtilde → (CN N →L[ℂ] CN r))
    (hA_cd : ∀ q₀, ContMDiff (interiorModel n) 𝓘(ℝ, CN r →L[ℂ] CN N) ∞ (A q₀))
    (hLinv_cd : ∀ q₀, ContMDiffOn (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN r) ∞
      (Linv q₀) {q | ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ)})
    (eF : F ≃L[ℂ] CN r) (q₁ q₂ : Mtilde) :
    ContMDiffOn (interiorModel n) 𝓘(ℝ, F →L[ℂ] F) ∞
      (fun q => (eF.symm : CN r →L[ℂ] F).comp
        ((Linv q₂ q).comp ((A q₁ q).comp (eF : F →L[ℂ] CN r))))
      ({q | ‖Ptilde q - Ptilde q₁‖ < (1 / 8 : ℝ)} ∩
        {q | ‖Ptilde q - Ptilde q₂‖ < (1 / 8 : ℝ)}) := by
  let Bset : Mtilde → Set Mtilde := fun q₀ => {q | ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ)}
  have hb1 : IsBoundedBilinearMap ℝ
      (fun p : (CN N →L[ℂ] CN r) × (CN r →L[ℂ] CN N) => p.1.comp p.2) :=
    { add_left := fun _ _ _ => rfl, smul_left := fun _ _ _ => rfl,
      add_right := fun L M₁ M₂ => ContinuousLinearMap.ext fun v => by simp,
      smul_right := fun t L M =>
        ContinuousLinearMap.ext fun v => by
          change L ((t : ℂ) • M v) = (t : ℂ) • L (M v); exact map_smul L (t : ℂ) (M v),
      bound := ⟨1, zero_lt_one, fun L M => by
        rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le L M⟩ }
  have hL2 : ContMDiffOn (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN r) ∞
      (Linv q₂) (Bset q₁ ∩ Bset q₂) := (hLinv_cd q₂).mono Set.inter_subset_right
  have hA1 : ContMDiffOn (interiorModel n) 𝓘(ℝ, CN r →L[ℂ] CN N) ∞
      (A q₁) (Bset q₁ ∩ Bset q₂) := (hA_cd q₁).contMDiffOn
  have hmid := hb1.contDiff.contMDiff.comp_contMDiffOn (hL2.prodMk_space hA1)
  let wrap : (CN r →L[ℂ] CN r) →L[ℝ] (F →L[ℂ] F) :=
    LinearMap.mkContinuous
      { toFun := fun L => (eF.symm : CN r →L[ℂ] F).comp (L.comp (eF : F →L[ℂ] CN r))
        map_add' := fun _ _ => ContinuousLinearMap.ext fun v => by simp
        map_smul' := fun a L =>
          ContinuousLinearMap.ext fun v => by
            change eF.symm ((a : ℂ) • L (eF v)) = (a : ℂ) • eF.symm (L (eF v))
            exact map_smul eF.symm (a : ℂ) _ }
      (‖(eF.symm : CN r →L[ℂ] F)‖ * ‖(eF : F →L[ℂ] CN r)‖)
      (fun L => by
        calc ‖(eF.symm : CN r →L[ℂ] F).comp (L.comp (eF : F →L[ℂ] CN r))‖
            ≤ ‖(eF.symm : CN r →L[ℂ] F)‖ * (‖L‖ * ‖(eF : F →L[ℂ] CN r)‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                  (norm_nonneg _))
          _ = ‖(eF.symm : CN r →L[ℂ] F)‖ * ‖(eF : F →L[ℂ] CN r)‖ * ‖L‖ := by ring)
  exact wrap.contDiff.contMDiff.comp_contMDiffOn hmid

private lemma build_proj_connection {n : ℕ}
    {Mtilde : Type} [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Etilde : Mtilde → Type} [∀ q, AddCommGroup (Etilde q)] [∀ q, Module ℂ (Etilde q)]
    [TopologicalSpace (TotalSpace F Etilde)] [∀ q, TopologicalSpace (Etilde q)]
    [FiberBundle F Etilde] [VectorBundle ℝ F Etilde] [VectorBundle ℂ F Etilde]
    [ContMDiffVectorBundle ∞ F Etilde (interiorModel n)]
    (htilde : HermitianMetric (interiorModel n) F Etilde)
    (hinf : (∞ : WithTop ℕ∞) ≠ 0)
    {N : ℕ}
    (Ψ : ∀ q : Mtilde, Etilde q →ₗ[ℂ] CN N)
    (Ψinv : ∀ q : Mtilde, CN N →ₗ[ℂ] Etilde q)
    (Ptilde : Mtilde → (CN N →L[ℂ] CN N))
    (hPt_cd : ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ Ptilde)
    (hPt_sa : ∀ q, ContinuousLinearMap.adjoint (Ptilde q) = Ptilde q)
    (hPt_idem : ∀ q, Ptilde q * Ptilde q = Ptilde q)
    (hΨ_in_range : ∀ q (a : Etilde q), Ptilde q (Ψ q a) = Ψ q a)
    (hΨ_inj : ∀ q, Function.Injective (Ψ q))
    (hΨ_right : ∀ q (w : CN N), Ptilde q w = w → Ψ q (Ψinv q w) = w)
    (hht_eq : ∀ q a b, htilde.inner q a b = @inner ℂ (CN N) _ (Ψ q a) (Ψ q b))
    (hsec_to_cn : ∀ st : ContMDiffSection (interiorModel n) F ∞ Etilde,
      ContMDiff (interiorModel n) 𝓘(ℝ, CN N) ∞ (fun q => Ψ q (st q)))
    (hcn_to_sec : ∀ (w : Mtilde → CN N),
      ContMDiff (interiorModel n) 𝓘(ℝ, CN N) ∞ w →
      (∀ q, Ptilde q (w q) = w q) →
      ContMDiff (interiorModel n) ((interiorModel n).prod 𝓘(ℝ, F)) ∞
        (fun q => TotalSpace.mk' F q (Ψinv q (w q))))
    (Btilde : ∀ q : Mtilde, TangentSpace (interiorModel n) q →ₗ[ℝ] (CN N →L[ℂ] CN N))
    (hBt_cd : ∀ Xtilde : SmoothVectorField (interiorModel n) Mtilde,
      ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ (fun q => Btilde q (Xtilde q)))
    (hBt_skew : ∀ q v, ContinuousLinearMap.adjoint (Btilde q v) = -Btilde q v) :
    ∃ nab : CompatibleConnection (interiorModel n) F Etilde htilde,
      ∀ Xtilde st q, Ψ q (nab.covDeriv Xtilde st q) =
        Ptilde q ((show CN N from mfderiv (interiorModel n) 𝓘(ℝ, CN N)
          (fun z => Ψ z (st z)) q (Xtilde q)) + Btilde q (Xtilde q) (Ψ q (st q))) := by
  let _ := hΨ_inj
  have happ_bil : IsBoundedBilinearMap ℝ (fun p : (CN N →L[ℂ] CN N) × CN N => p.1 p.2) :=
    { add_left := fun _ _ _ => rfl, smul_left := fun _ _ _ => rfl,
      add_right := fun L a b => map_add L a b,
      smul_right := fun a L u => by
        change L ((a : ℂ) • u) = (a : ℂ) • L u; exact map_smul L (a : ℂ) u,
      bound := ⟨1, zero_lt_one, fun L u => by rw [one_mul]; exact L.le_opNorm u⟩ }
  let covRaw : SmoothVectorField (interiorModel n) Mtilde →
      ContMDiffSection (interiorModel n) F ∞ Etilde → Mtilde → CN N :=
    fun Xtilde st q =>
      Ptilde q ((show CN N from mfderiv (interiorModel n) 𝓘(ℝ, CN N)
          (fun z => Ψ z (st z)) q (Xtilde q)) +
        Btilde q (Xtilde q) (Ψ q (st q)))
  have hcovRaw_cd : ∀ Xtilde st,
      ContMDiff (interiorModel n) 𝓘(ℝ, CN N) ∞ (covRaw Xtilde st) := fun Xtilde st => by
    have hdw : ContMDiff (interiorModel n) 𝓘(ℝ, CN N) ∞
        (fun q => mfderiv (interiorModel n) 𝓘(ℝ, CN N) (fun z => Ψ z (st z)) q (Xtilde q)) :=
      contMDiffOn_univ.mp
        (smooth_mfderiv_apply_on isOpen_univ (hsec_to_cn st).contMDiffOn Xtilde)
    have hBw := happ_bil.contDiff.contMDiff.comp
      ((hBt_cd Xtilde).prodMk_space (hsec_to_cn st))
    exact happ_bil.contDiff.contMDiff.comp (hPt_cd.prodMk_space (hdw.add hBw))
  have hcovRaw_range : ∀ Xtilde st q, Ptilde q (covRaw Xtilde st q) = covRaw Xtilde st q :=
    fun Xtilde st q => DFunLike.congr_fun (hPt_idem q) _
  let covSec : SmoothVectorField (interiorModel n) Mtilde →
      ContMDiffSection (interiorModel n) F ∞ Etilde →
      ContMDiffSection (interiorModel n) F ∞ Etilde :=
    fun Xtilde st => ⟨fun q => Ψinv q (covRaw Xtilde st q),
      hcn_to_sec (covRaw Xtilde st) (hcovRaw_cd Xtilde st) (hcovRaw_range Xtilde st)⟩
  have hΨ_cov : ∀ Xtilde st q, Ψ q (covSec Xtilde st q) = covRaw Xtilde st q :=
    fun Xtilde st q => hΨ_right q _ (hcovRaw_range Xtilde st q)
  let nablatilde : CompatibleConnection (interiorModel n) F Etilde htilde :=
    { covDeriv := covSec
      add_vec := fun X Y st q => hΨ_inj q (by
        rw [hΨ_cov, map_add, hΨ_cov, hΨ_cov]
        let L := mfderiv (interiorModel n) 𝓘(ℝ, CN N) (fun z => Ψ z (st z)) q
        let w : CN N := Ψ q (st q)
        have hd : (show CN N from L ((X + Y) q)) =
            (show CN N from L (X q)) + (show CN N from L (Y q)) := L.map_add (X q) (Y q)
        have hb : Btilde q ((X + Y) q) w = Btilde q (X q) w + Btilde q (Y q) w := by
          change ((Btilde q) (X q + Y q)) w = _; rw [(Btilde q).map_add, add_apply]
        change Ptilde q ((show CN N from L ((X + Y) q)) + Btilde q ((X + Y) q) w) =
          Ptilde q ((show CN N from L (X q)) + Btilde q (X q) w) +
            Ptilde q ((show CN N from L (Y q)) + Btilde q (Y q) w)
        rw [hd, hb, ← map_add]
        exact congrArg (Ptilde q) (add_add_add_comm _ _ _ _))
      smul_vec := fun f X fX st q _ hfX => hΨ_inj q (by
        rw [hΨ_cov, show Ψ q (f q • covSec X st q) = (f q : ℂ) • Ψ q (covSec X st q) from
          map_smul (Ψ q) (f q : ℂ) _, hΨ_cov]
        let L := mfderiv (interiorModel n) 𝓘(ℝ, CN N) (fun z => Ψ z (st z)) q
        let w : CN N := Ψ q (st q)
        have hd : (show CN N from L (fX q)) = (f q : ℂ) • (show CN N from L (X q)) := by
          rw [hfX q, L.map_smul]; rfl
        have hb : Btilde q (fX q) w = (f q : ℂ) • Btilde q (X q) w := by
          rw [hfX q, (Btilde q).map_smul]; rfl
        change Ptilde q ((show CN N from L (fX q)) + Btilde q (fX q) w) =
          (f q : ℂ) • Ptilde q ((show CN N from L (X q)) + Btilde q (X q) w)
        rw [hd, hb, ← smul_add, map_smul])
      add_sec := fun X st₁ st₂ q => hΨ_inj q (by
        rw [hΨ_cov, map_add, hΨ_cov, hΨ_cov]
        have hfn : (fun z => Ψ z ((st₁ + st₂) z)) =
            (fun z => Ψ z (st₁ z)) + (fun z => Ψ z (st₂ z)) :=
          funext fun z => map_add (Ψ z) (st₁ z) (st₂ z)
        have hmd₁ := ((hsec_to_cn st₁).contMDiffAt (x := q)).mdifferentiableAt hinf
        have hmd₂ := ((hsec_to_cn st₂).contMDiffAt (x := q)).mdifferentiableAt hinf
        have hd : (show CN N from mfderiv (interiorModel n) 𝓘(ℝ, CN N)
              (fun z => Ψ z ((st₁ + st₂) z)) q (X q)) =
            (show CN N from mfderiv (interiorModel n) 𝓘(ℝ, CN N)
              (fun z => Ψ z (st₁ z)) q (X q)) +
            (show CN N from mfderiv (interiorModel n) 𝓘(ℝ, CN N)
              (fun z => Ψ z (st₂ z)) q (X q)) := by
          rw [hfn, mfderiv_add hmd₁ hmd₂]; rfl
        have hb : Btilde q (X q) (Ψ q ((st₁ + st₂) q)) =
            Btilde q (X q) (Ψ q (st₁ q)) + Btilde q (X q) (Ψ q (st₂ q)) := by
          change Btilde q (X q) (Ψ q (st₁ q + st₂ q)) = _; rw [map_add, map_add]
        dsimp only [covRaw]
        refine (congrArg (Ptilde q) (congrArg₂ (· + ·) hd hb)).trans ?_
        rw [← (Ptilde q).map_add]
        exact congrArg (Ptilde q) (add_add_add_comm _ _ _ _))
      smul_const := fun X c st cst q hcst => hΨ_inj q (by
        rw [hΨ_cov, map_smul, hΨ_cov]
        have hfn : (fun z => Ψ z (cst z)) = fun z => c • Ψ z (st z) :=
          funext fun z => by rw [hcst z, map_smul]
        have hdm := mfderiv_bilinear_apply (csmul_bilinear (CN N))
          (contMDiffAt_const (c := c)) (hsec_to_cn st).contMDiffAt (X q)
        have hd : (show CN N from mfderiv (interiorModel n) 𝓘(ℝ, CN N)
              (fun z => Ψ z (cst z)) q (X q)) =
            c • (show CN N from mfderiv (interiorModel n) 𝓘(ℝ, CN N)
              (fun z => Ψ z (st z)) q (X q)) := by
          rw [hfn]
          refine hdm.trans ?_
          have hz0 : (show ℂ from mfderiv (interiorModel n) 𝓘(ℝ, ℂ)
              (fun _ : Mtilde => c) q (X q)) = 0 :=
            DFunLike.congr_fun mfderiv_const (X q)
          exact (congrArg₂ (· + ·)
            ((congrArg (fun a : ℂ => a • Ψ q (st q)) hz0).trans (zero_smul ℂ (Ψ q (st q))))
            rfl).trans (zero_add _)
        have hbc : Btilde q (X q) (Ψ q (cst q)) = c • Btilde q (X q) (Ψ q (st q)) := by
          rw [hcst q, (Ψ q).map_smul, (Btilde q (X q)).map_smul]
        dsimp only [covRaw]
        refine (congrArg (Ptilde q) (congrArg₂ (· + ·) hd hbc)).trans ?_
        rw [← smul_add, (Ptilde q).map_smul])
      leibniz := fun X f st fst q hf hfst => hΨ_inj q (by
        rw [hΨ_cov, map_add, map_smul, map_smul, hΨ_cov]
        have hfn : (fun z => Ψ z (fst z)) = fun z => f z • Ψ z (st z) :=
          funext fun z => by rw [hfst z, map_smul]
        have hdm := mfderiv_bilinear_apply (csmul_bilinear (CN N))
          hf.contMDiffAt (hsec_to_cn st).contMDiffAt (X q)
        have hd : (show CN N from mfderiv (interiorModel n) 𝓘(ℝ, CN N)
              (fun z => Ψ z (fst z)) q (X q)) =
            (show ℂ from mfderiv (interiorModel n) 𝓘(ℝ, ℂ) f q (X q)) • Ψ q (st q) +
            f q • (show CN N from mfderiv (interiorModel n) 𝓘(ℝ, CN N)
              (fun z => Ψ z (st z)) q (X q)) := by
          rw [hfn]; exact hdm
        have hbf : Btilde q (X q) (Ψ q (fst q)) = f q • Btilde q (X q) (Ψ q (st q)) := by
          rw [hfst q, (Ψ q).map_smul, (Btilde q (X q)).map_smul]
        dsimp only [covRaw]
        refine (congrArg (Ptilde q) (congrArg₂ (· + ·) hd hbf)).trans ?_
        rw [add_assoc, ← smul_add, (Ptilde q).map_add, (Ptilde q).map_smul,
          (Ptilde q).map_smul, hΨ_in_range q (st q)])
      metric_compat := fun X st₁ st₂ q => by
        have hfn : (fun z => htilde.inner z (st₁ z) (st₂ z)) =
            fun z => @inner ℂ (CN N) _ (Ψ z (st₁ z)) (Ψ z (st₂ z)) :=
          funext fun z => hht_eq z _ _
        have hdm := mfderiv_bilinear_apply (inner_cn_bilinear N)
          (hsec_to_cn st₁).contMDiffAt (hsec_to_cn st₂).contMDiffAt (X q)
        let d₁ : CN N := mfderiv (interiorModel n) 𝓘(ℝ, CN N) (fun z => Ψ z (st₁ z)) q (X q)
        let d₂ : CN N := mfderiv (interiorModel n) 𝓘(ℝ, CN N) (fun z => Ψ z (st₂ z)) q (X q)
        have hlhs : (show ℂ from mfderiv (interiorModel n) 𝓘(ℝ, ℂ)
              (fun z => htilde.inner z (st₁ z) (st₂ z)) q (X q)) =
            @inner ℂ (CN N) _ d₁ (Ψ q (st₂ q)) + @inner ℂ (CN N) _ (Ψ q (st₁ q)) d₂ := by
          rw [hfn]; exact hdm
        change (show ℂ from mfderiv _ _ _ q (X q)) = _
        rw [hlhs, hht_eq, hht_eq, hΨ_cov, hΨ_cov]
        have hr1 : @inner ℂ (CN N) _ (covRaw X st₁ q) (Ψ q (st₂ q)) =
            @inner ℂ (CN N) _ d₁ (Ψ q (st₂ q)) -
              @inner ℂ (CN N) _ (Ψ q (st₁ q)) (Btilde q (X q) (Ψ q (st₂ q))) := by
          change @inner ℂ (CN N) _ (Ptilde q (d₁ + Btilde q (X q) (Ψ q (st₁ q)))) _ = _
          rw [← ContinuousLinearMap.adjoint_inner_right (Ptilde q), hPt_sa q,
            hΨ_in_range q (st₂ q), inner_add_left,
            ← ContinuousLinearMap.adjoint_inner_right (Btilde q (X q)), hBt_skew q (X q),
            neg_apply, inner_neg_right, sub_eq_add_neg]
        have hr2 : @inner ℂ (CN N) _ (Ψ q (st₁ q)) (covRaw X st₂ q) =
            @inner ℂ (CN N) _ (Ψ q (st₁ q)) d₂ +
              @inner ℂ (CN N) _ (Ψ q (st₁ q)) (Btilde q (X q) (Ψ q (st₂ q))) := by
          change @inner ℂ (CN N) _ _ (Ptilde q (d₂ + Btilde q (X q) (Ψ q (st₂ q)))) = _
          rw [← ContinuousLinearMap.adjoint_inner_left (Ptilde q), hPt_sa q,
            hΨ_in_range q (st₁ q), inner_add_right]
        rw [hr1, hr2]; ring }
  exact ⟨nablatilde, hΨ_cov⟩

private lemma cn_inner_self_re_pos {N : ℕ} {w : CN N} (hw : w ≠ 0) :
    0 < (@inner ℂ (CN N) _ w w).re := by
  have hne : ∃ k : Fin N, w k ≠ 0 := by
    by_contra hall; refine hw ?_; ext k; by_contra hk; exact hall ⟨k, hk⟩
  rcases hne with ⟨k₀, hk₀⟩
  rw [cn_inner_apply, Complex.re_sum]
  have hterm : ∀ k : Fin N, (starRingEnd ℂ (w k) * w k).re = Complex.normSq (w k) := fun k => by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring
  simp_rw [hterm]
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hk₀)
    (Finset.single_le_sum (f := fun k : Fin N => Complex.normSq (w k))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ k₀))

private lemma exists_proj_hermitian_bundle {n N r : ℕ}
    {Mtilde : Type} [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Ptilde : Mtilde → (CN N →L[ℂ] CN N))
    (A : Mtilde → Mtilde → (CN r →L[ℂ] CN N))
    (Linv : Mtilde → Mtilde → (CN N →L[ℂ] CN r))
    (hBopen : ∀ q₀, IsOpen {q | ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ)})
    (hBmem : ∀ q₀, ‖Ptilde q₀ - Ptilde q₀‖ < (1 / 8 : ℝ))
    (hA_cd : ∀ q₀, ContMDiff (interiorModel n) 𝓘(ℝ, CN r →L[ℂ] CN N) ∞ (A q₀))
    (hLinv_cd : ∀ q₀, ContMDiffOn (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN r) ∞
      (Linv q₀) {q | ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ)})
    (hA_range : ∀ q₀ q v, Ptilde q (A q₀ q v) = A q₀ q v)
    (hLinv_left : ∀ q₀ q, ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ) →
      ∀ v : CN r, Linv q₀ q (A q₀ q v) = v)
    (hLinv_right : ∀ q₀ q, ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ) →
      ∀ w : CN N, Ptilde q w = w → A q₀ q (Linv q₀ q w) = w)
    (eF : F ≃L[ℂ] CN r) :
    ∃ (Etilde : Mtilde → Type)
      (_ : ∀ q, AddCommGroup (Etilde q))
      (_ : ∀ q, Module ℂ (Etilde q))
      (_ : TopologicalSpace (TotalSpace F Etilde))
      (_ : ∀ q, TopologicalSpace (Etilde q))
      (_ : FiberBundle F Etilde)
      (_ : VectorBundle ℝ F Etilde)
      (_ : VectorBundle ℂ F Etilde)
      (_ : ContMDiffVectorBundle ∞ F Etilde (interiorModel n))
      (htilde : HermitianMetric (interiorModel n) F Etilde)
      (Ψ : ∀ q : Mtilde, Etilde q →ₗ[ℂ] CN N)
      (Ψinv : ∀ q : Mtilde, CN N →ₗ[ℂ] Etilde q),
      (∀ q a, Ptilde q (Ψ q a) = Ψ q a) ∧
      (∀ q, Function.Injective (Ψ q)) ∧
      (∀ q w, Ptilde q w = w → Ψ q (Ψinv q w) = w) ∧
      (∀ q a b, htilde.inner q a b = @inner ℂ (CN N) _ (Ψ q a) (Ψ q b)) ∧
      (∀ st : ContMDiffSection (interiorModel n) F ∞ Etilde,
        ContMDiff (interiorModel n) 𝓘(ℝ, CN N) ∞ (fun q => Ψ q (st q))) ∧
      (∀ (w : Mtilde → CN N),
        ContMDiff (interiorModel n) 𝓘(ℝ, CN N) ∞ w →
        (∀ q, Ptilde q (w q) = w q) →
        ContMDiff (interiorModel n) ((interiorModel n).prod 𝓘(ℝ, F)) ∞
          (fun q => TotalSpace.mk' F q (Ψinv q (w q)))) ∧
      (∀ {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
        {IP : ModelWithCorners ℝ EP HP} {X : Type} [TopologicalSpace X] [ChartedSpace HP X]
        (base : X → Mtilde) (g : X → CN N) (p₀ : X),
        ContMDiffAt IP (interiorModel n) ∞ base p₀ →
        ContMDiffAt IP 𝓘(ℝ, CN N) ∞ g p₀ →
        (∀ p : X, Ptilde (base p) (g p) = g p) →
        ContMDiffAt IP ((interiorModel n).prod 𝓘(ℝ, F)) ∞
          (fun p : X => TotalSpace.mk' F (base p) (Ψinv (base p) (g p))) p₀) := by
  let Bset : Mtilde → Set Mtilde := fun q₀ => {q | ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ)}
  have hcc_cd := smooth_proj_coordChange Ptilde A Linv hA_cd hLinv_cd eF
  let Z : VectorBundleCore ℂ Mtilde F Mtilde :=
    mkProjVBC Ptilde A Linv eF hBopen hBmem hA_range hLinv_left hLinv_right
      (fun q₁ q₂ => (hcc_cd q₁ q₂).continuousOn)
  have hZ_idx : ∀ q, Z.indexAt q = q := fun _ => rfl
  have hZ_cc : ∀ q₁ q₂ q v, Z.coordChange q₁ q₂ q v =
      eF.symm (Linv q₂ q (A q₁ q (eF v))) := fun _ _ _ _ => rfl
  have vbR : VectorBundle ℝ F Z.Fiber := vbc_real_and_smooth (n := n) Z hcc_cd
  have smB : ContMDiffVectorBundle ∞ F Z.Fiber (interiorModel n) :=
    vbc_smooth (n := n) Z hcc_cd
  let Ψ : ∀ q : Mtilde, Z.Fiber q →ₗ[ℂ] CN N := fun q =>
    ((A q q).comp (eF : F →L[ℂ] CN r)).toLinearMap
  let Ψinv : ∀ q : Mtilde, CN N →ₗ[ℂ] Z.Fiber q := fun q =>
    ((eF.symm : CN r →L[ℂ] F).comp (Linv q q)).toLinearMap
  have hΨ_range : ∀ q (a : Z.Fiber q), Ptilde q (Ψ q a) = Ψ q a :=
    fun q a => hA_range q q (eF a)
  have hΨ_inj : ∀ q, Function.Injective (Ψ q) := fun q a b hab => by
    have he : eF.symm (Linv q q (A q q (eF a))) = eF.symm (Linv q q (A q q (eF b))) :=
      congrArg (fun w => eF.symm (Linv q q w)) hab
    rw [hLinv_left q q (hBmem q), hLinv_left q q (hBmem q)] at he
    exact eF.injective (eF.symm.injective he)
  have hΨ_right : ∀ q (w : CN N), Ptilde q w = w → Ψ q (Ψinv q w) = w := fun q w hw => by
    change A q q (eF (eF.symm (Linv q q w))) = w
    rw [eF.apply_symm_apply]; exact hLinv_right q q (hBmem q) w hw
  have hΨ_triv : ∀ q₀, ∀ q ∈ Bset q₀, ∀ a : Z.Fiber q,
      (Z.localTriv q₀ ⟨q, a⟩).2 = eF.symm (Linv q₀ q (Ψ q a)) ∧
      Ψ q a = A q₀ q (eF (Z.localTriv q₀ ⟨q, a⟩).2) := fun q₀ q hq a => by
    have h1 : (Z.localTriv q₀ ⟨q, a⟩).2 = eF.symm (Linv q₀ q (Ψ q a)) := by
      have htr : Z.localTriv q₀ ⟨q, a⟩ = (q, Z.coordChange (Z.indexAt q) q₀ q a) :=
        Z.localTriv_apply ⟨q, a⟩
      rw [htr, hZ_idx q]; exact hZ_cc q q₀ q a
    exact ⟨h1, by rw [h1, eF.apply_symm_apply, hLinv_right q₀ q hq _ (hΨ_range q a)]⟩
  have hsec_to_cn : ∀ st : ContMDiffSection (interiorModel n) F ∞ Z.Fiber,
      ContMDiff (interiorModel n) 𝓘(ℝ, CN N) ∞ (fun q => Ψ q (st q)) := fun st q₀ => by
    have hloc : ContMDiffAt (interiorModel n) 𝓘(ℝ, F) ∞
        (fun q => (Z.localTriv q₀ ⟨q, st q⟩).2) q₀ := by
      have hs := (contMDiffAt_section q₀).mp (st.contMDiff q₀)
      rwa [show trivializationAt F Z.Fiber q₀ = Z.localTriv q₀ from
        congrArg Z.localTriv (hZ_idx q₀)] at hs
    have heF_loc := ((eF : F →L[ℂ] CN r).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp
      q₀ hloc
    have hA0 := ((restrictScalarsCLM (CN r) (CN N)).contDiff.contMDiff.contMDiffAt.comp
      q₀ (hA_cd q₀).contMDiffAt).clm_apply heF_loc
    refine hA0.congr_of_eventuallyEq ?_
    filter_upwards [(hBopen q₀).mem_nhds (hBmem q₀)] with q hq
    exact (hΨ_triv q₀ q hq (st q)).2
  have hmap_to_tot : ∀ {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
      [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
      {X : Type} [TopologicalSpace X] [ChartedSpace HP X]
      (base : X → Mtilde) (g : X → CN N) (p₀ : X),
      ContMDiffAt IP (interiorModel n) ∞ base p₀ →
      ContMDiffAt IP 𝓘(ℝ, CN N) ∞ g p₀ →
      (∀ p : X, Ptilde (base p) (g p) = g p) →
      ContMDiffAt IP ((interiorModel n).prod 𝓘(ℝ, F)) ∞
        (fun p : X => TotalSpace.mk' F (base p) (Ψinv (base p) (g p))) p₀ := by
    intro EP HP _ _ _ IP X _ _ base g p₀ hbase hg hgr
    let q₀ := base p₀
    rw [contMDiffAt_totalSpace]
    refine ⟨hbase, ?_⟩
    rw [show trivializationAt F Z.Fiber q₀ = Z.localTriv q₀ from
      congrArg Z.localTriv (hZ_idx q₀)]
    have hL0 := ((restrictScalarsCLM (CN N) (CN r)).contDiff.contMDiff.contMDiffAt.comp q₀
      (((hLinv_cd q₀) q₀ (hBmem q₀)).contMDiffAt
        ((hBopen q₀).mem_nhds (hBmem q₀)))).comp p₀ hbase
    have happ := ((eF.symm : CN r →L[ℂ] F).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp
      p₀ (hL0.clm_apply hg)
    refine happ.congr_of_eventuallyEq ?_
    filter_upwards [hbase.continuousAt.preimage_mem_nhds
      ((hBopen q₀).mem_nhds (hBmem q₀))] with p hp
    have h1 := (hΨ_triv q₀ (base p) hp (Ψinv (base p) (g p))).1
    rw [hΨ_right (base p) (g p) (hgr p)] at h1
    exact h1
  have hcn_to_sec : ∀ (w : Mtilde → CN N),
      ContMDiff (interiorModel n) 𝓘(ℝ, CN N) ∞ w →
      (∀ q, Ptilde q (w q) = w q) →
      ContMDiff (interiorModel n) ((interiorModel n).prod 𝓘(ℝ, F)) ∞
        (fun q => TotalSpace.mk' F q (Ψinv q (w q))) :=
    fun w hw hwr q₀ => hmap_to_tot id w q₀ contMDiffAt_id hw.contMDiffAt hwr
  let htilde : HermitianMetric (interiorModel n) F Z.Fiber :=
    { inner := fun q a b => @inner ℂ (CN N) _ (Ψ q a) (Ψ q b)
      add_right := fun q a b c => by rw [map_add, inner_add_right]
      smul_right := fun q c a b => by rw [map_smul, inner_smul_right]
      conj_symm := fun q a b => inner_conj_symm (Ψ q b) (Ψ q a)
      pos_re := fun q a ha => cn_inner_self_re_pos fun h0 =>
        ha (hΨ_inj q (h0.trans (map_zero (Ψ q)).symm))
      smooth := fun st₁ st₂ =>
        (inner_cn_bilinear N).contDiff.contMDiff.comp
          ((hsec_to_cn st₁).prodMk_space (hsec_to_cn st₂)) }
  exact ⟨Z.Fiber, inferInstance, inferInstance, Z.toTopologicalSpace, inferInstance,
    Z.fiberBundle, vbR, Z.vectorBundle, smB, htilde, Ψ, Ψinv, hΨ_range, hΨ_inj, hΨ_right,
    fun _ _ _ => rfl, hsec_to_cn, hcn_to_sec,
    fun base g p₀ hb hg hgr => hmap_to_tot base g p₀ hb hg hgr⟩

private lemma finish_extension {n : ℕ} [NeZero n]
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (boundaryModel n) ∞ M]
    {gM : RiemannianMetric (boundaryModel n) M}
    {Mtilde : Type} [TopologicalSpace Mtilde] [T2Space Mtilde] [SecondCountableTopology Mtilde]
    [CompactSpace Mtilde] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    {gtilde : RiemannianMetric (interiorModel n) Mtilde}
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ∞ F E (boundaryModel n)]
    (h : HermitianMetric (boundaryModel n) F E)
    (nabla : CompatibleConnection (boundaryModel n) F E h)
    (hinf : (∞ : WithTop ℕ∞) ≠ 0)
    {N r : ℕ}
    (s : Fin N → ContMDiffSection (boundaryModel n) F ∞ E)
    (hpars : ∀ (x : M) (u : E x), u = ∑ k, h.inner x (s k x) u • s k x)
    (J : ∀ x : M, E x →ₗ[ℂ] CN N)
    (hJ_iso : ∀ (x : M) (u v : E x), @inner ℂ (CN N) _ (J x u) (J x v) = h.inner x u v)
    (hJ_sec_cd : ∀ t : ContMDiffSection (boundaryModel n) F ∞ E,
      ContMDiff (boundaryModel n) 𝓘(ℝ, CN N) ∞ (fun x => J x (t x)))
    (hJ_entry : ∀ (x : M) (u : E x) (k : Fin N), J x u k = h.inner x (s k x) u)
    (P : M → (CN N →L[ℂ] CN N))
    (hclm_sum_entry : ∀ (c : Fin N → Fin N → ℂ) (w : CN N) (l : Fin N),
      ((∑ j : Fin N, ∑ k : Fin N, c j k • rankOneCLM j k : CN N →L[ℂ] CN N) w) l =
        ∑ k : Fin N, c l k * w k)
    (hP_apply : ∀ (x : M) (w : CN N), P x w = J x (∑ k : Fin N, w k • s k x))
    (hP_J : ∀ (x : M) (u : E x), P x (J x u) = J x u)
    (hmat_cd : ∀ (c : Fin N → Fin N → M → ℂ),
      (∀ l k, ContMDiff (boundaryModel n) 𝓘(ℝ, ℂ) ∞ (c l k)) →
      ContMDiff (boundaryModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞
        (fun x => ∑ l : Fin N, ∑ k : Fin N, c l k x • rankOneCLM l k))
    (hP_cd : ContMDiff (boundaryModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ P)
    (hP_sa : ∀ x, ContinuousLinearMap.adjoint (P x) = P x)
    (hP_idem : ∀ x, P x * P x = P x)
    (Ptilde : Mtilde → (CN N →L[ℂ] CN N))
    (hPt_cd : ContMDiff (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ Ptilde)
    (hPt_sa : ∀ q, ContinuousLinearMap.adjoint (Ptilde q) = Ptilde q)
    (hPt_idem : ∀ q, Ptilde q * Ptilde q = Ptilde q)
    (hPt_eq : ∀ x, Ptilde (dbl.embed₁ x) = P x)
    (A : Mtilde → Mtilde → (CN r →L[ℂ] CN N))
    (Linv : Mtilde → Mtilde → (CN N →L[ℂ] CN r))
    (hBopen : ∀ q₀, IsOpen {q | ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ)})
    (hBmem : ∀ q₀, ‖Ptilde q₀ - Ptilde q₀‖ < (1 / 8 : ℝ))
    (hA_cd : ∀ q₀, ContMDiff (interiorModel n) 𝓘(ℝ, CN r →L[ℂ] CN N) ∞ (A q₀))
    (hLinv_cd : ∀ q₀, ContMDiffOn (interiorModel n) 𝓘(ℝ, CN N →L[ℂ] CN r) ∞
      (Linv q₀) {q | ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ)})
    (hA_range : ∀ q₀ q v, Ptilde q (A q₀ q v) = A q₀ q v)
    (hLinv_left : ∀ q₀ q, ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ) →
      ∀ v : CN r, Linv q₀ q (A q₀ q v) = v)
    (hLinv_right : ∀ q₀ q, ‖Ptilde q - Ptilde q₀‖ < (1 / 8 : ℝ) →
      ∀ w : CN N, Ptilde q w = w → A q₀ q (Linv q₀ q w) = w)
    (eF : F ≃L[ℂ] CN r)
    : ExtendsToDouble n M gM Mtilde gtilde dbl F E h nabla := by
  rcases exists_proj_hermitian_bundle Ptilde A Linv hBopen hBmem hA_cd hLinv_cd
    hA_range hLinv_left hLinv_right eF with
    ⟨Etilde, iAdd, iMod, iTop, iFTop, iFB, iVBR, iVBC, iSmB, htilde, Ψ, Ψinv,
     hΨ_range, hΨ_inj, hΨ_right, hht_eq, hsec_to_cn, hcn_to_sec, hmap_to_tot⟩
  let := iAdd; let := iMod; let := iTop; let := iFTop; let := iFB
  have := iVBR; have := iVBC; have := iSmB
  let iso : ∀ x : M, E x ≃ₗ[ℂ] Etilde (dbl.embed₁ x) := fun x =>
    { toFun := fun u => Ψinv (dbl.embed₁ x) (J x u)
      map_add' := fun u v => by rw [map_add, map_add]
      map_smul' := fun c u => by rw [map_smul, map_smul]; rfl
      invFun := fun a => ∑ k : Fin N, (Ψ (dbl.embed₁ x) a k) • s k x
      left_inv := fun u => by
        dsimp only
        rw [hΨ_right (dbl.embed₁ x) (J x u) (by rw [hPt_eq x, hP_J x u])]
        simp_rw [hJ_entry]
        exact (hpars x u).symm
      right_inv := fun a => hΨ_inj (dbl.embed₁ x) (by
        dsimp only
        rw [hΨ_right _ _ (by rw [hPt_eq x, ← hP_apply]; exact DFunLike.congr_fun (hP_idem x) _),
          ← hP_apply, ← hPt_eq x, hΨ_range]) }
  have hΨ_iso : ∀ (x : M) (u : E x), Ψ (dbl.embed₁ x) (iso x u) = J x u := fun x u =>
    hΨ_right (dbl.embed₁ x) (J x u) (by rw [hPt_eq x, hP_J x u])
  rcases extend_skew_connection_form dbl h nabla hinf s hpars J hJ_sec_cd hJ_entry
    P hclm_sum_entry hP_apply hP_J hmat_cd hP_cd hP_sa hP_idem with
    ⟨Btilde, hBt_cd, hBt_skew, hnabla_gauss'⟩
  rcases build_proj_connection htilde hinf Ψ Ψinv Ptilde hPt_cd hPt_sa hPt_idem
    hΨ_range hΨ_inj hΨ_right hht_eq hsec_to_cn hcn_to_sec
    Btilde hBt_cd hBt_skew with ⟨nablatilde, hΨ_cov⟩
  refine ⟨Etilde, inferInstance, inferInstance, iTop,
    iFTop, iFB, iVBR, iVBC, iSmB, htilde, nablatilde, iso,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro p₀
    let x₀ := p₀.proj
    let q₀ := dbl.embed₁ x₀
    let tE := trivializationAt F E x₀
    have hproj : ContMDiffAt ((boundaryModel n).prod 𝓘(ℝ, F)) (boundaryModel n) ∞
        (TotalSpace.proj : TotalSpace F E → M) p₀ := (contMDiff_proj E).contMDiffAt
    have hx₀ : x₀ ∈ tE.baseSet := mem_baseSet_trivializationAt F E x₀
    rcases exists_smooth_cutoff_at (n := n) tE.open_baseSet hx₀ with ⟨χ, hχ_cd, hχ_supp, hχ_one⟩
    let χC : M → ℂ := fun x => (χ x : ℂ)
    have hχC_cd : ContMDiff (boundaryModel n) 𝓘(ℝ, ℂ) ∞ χC :=
      Complex.ofRealCLM.contDiff.contMDiff.comp hχ_cd
    have hχC_supp : tsupport χC ⊆ tE.baseSet :=
      (tsupport_comp_subset Complex.ofReal_zero χ).trans hχ_supp
    let bF : Fin r → F := fun j => eF.symm (EuclideanSpace.single j (1 : ℂ))
    let ej : Fin r → ContMDiffSection (boundaryModel n) F ∞ E := fun j =>
      cutoffSec tE.open_baseSet hχC_cd hχC_supp (fun y => tE.symm y (bF j)) (by
        intro y hy
        let ty := trivializationAt F E y
        have hyt : y ∈ ty.baseSet := mem_baseSet_trivializationAt F E y
        have hcc_on : ContMDiffOn (boundaryModel n) 𝓘(ℝ, F →L[ℝ] F) ∞
            (fun z => (tE.coordChangeL ℝ ty z : F →L[ℝ] F)) (tE.baseSet ∩ ty.baseSet) :=
          contMDiffOn_coordChangeL tE ty
        have hcc := (hcc_on y ⟨hy, hyt⟩).contMDiffAt
          ((tE.open_baseSet.inter ty.open_baseSet).mem_nhds ⟨hy, hyt⟩)
        refine ((contMDiffAt_section y).mpr
          ((hcc.clm_apply (contMDiffAt_const (c := bF j))).congr_of_eventuallyEq
            ?_)).contMDiffWithinAt
        filter_upwards [(tE.open_baseSet.inter ty.open_baseSet).mem_nhds ⟨hy, hyt⟩] with z hz
        exact (tE.coordChangeL_apply (R := ℝ) ty hz (bF j)).symm)
    have htE_snd : ContMDiffAt ((boundaryModel n).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
        (fun p : TotalSpace F E => (tE p).2) p₀ :=
      (Bundle.contMDiffAt_totalSpace.mp contMDiffAt_id).2
    have hcoord : ∀ j : Fin r, ContMDiffAt ((boundaryModel n).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℂ) ∞
        (fun p : TotalSpace F E => eF (tE p).2 j) p₀ := fun j =>
      (((EuclideanSpace.proj j : CN r →L[ℂ] ℂ).comp
        eF.toContinuousLinearMap).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp p₀ htE_snd
    have hterm : ∀ j : Fin r, ContMDiffAt ((boundaryModel n).prod 𝓘(ℝ, F)) 𝓘(ℝ, CN N) ∞
        (fun p : TotalSpace F E => (eF (tE p).2 j) • J p.proj (ej j p.proj)) p₀ := fun j =>
      (csmul_bilinear (CN N)).contDiff.contMDiff.contMDiffAt.comp p₀
        ((hcoord j).prodMk_space ((hJ_sec_cd (ej j)).contMDiffAt.comp p₀ hproj))
    have hsum_p : ∀ S : Finset (Fin r), ContMDiffAt ((boundaryModel n).prod 𝓘(ℝ, F)) 𝓘(ℝ, CN N) ∞
        (fun p : TotalSpace F E => ∑ j ∈ S, (eF (tE p).2 j) • J p.proj (ej j p.proj)) p₀ := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact contMDiffAt_const
      | insert a S has ih => simp_rw [Finset.sum_insert has]; exact (hterm a).add ih
    have hJ_p : ContMDiffAt ((boundaryModel n).prod 𝓘(ℝ, F)) 𝓘(ℝ, CN N) ∞
        (fun p : TotalSpace F E => J p.proj p.snd) p₀ := by
      refine (hsum_p Finset.univ).congr_of_eventuallyEq ?_
      filter_upwards [(FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds
        (Filter.inter_mem (tE.open_baseSet.mem_nhds hx₀) hχ_one)] with p ⟨hpB, hp1⟩
      have hp1' : χ p.proj = 1 := hp1
      have hvec : eF (tE p).2 = ∑ j : Fin r, (eF (tE p).2 j) • EuclideanSpace.single j (1 : ℂ) := by
        ext k; simp [Pi.single_apply]
      have hfp : (tE p).2 = ∑ j : Fin r, (eF (tE p).2 j) • bF j := by
        calc (tE p).2 = eF.symm (eF (tE p).2) := (eF.symm_apply_apply _).symm
          _ = eF.symm (∑ j : Fin r, (eF (tE p).2 j) • EuclideanSpace.single j (1 : ℂ)) :=
              congrArg eF.symm hvec
          _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul eF.symm _ _
      let leq : E p.proj ≃ₗ[ℂ] F :=
        { toFun := fun u => (tE ⟨p.proj, u⟩).2
          map_add' := (tE.linear ℂ hpB).map_add
          map_smul' := (tE.linear ℂ hpB).map_smul
          invFun := fun z => tE.symm p.proj z
          left_inv := fun u => tE.symm_apply_apply_mk hpB u
          right_inv := fun z => congrArg Prod.snd (tE.apply_mk_symm hpB z) }
      have hsnd : p.snd = ∑ j : Fin r, (eF (tE p).2 j) • ej j p.proj := by
        calc p.snd = leq.symm (tE p).2 := (tE.symm_apply_apply_mk hpB p.snd).symm
          _ = ∑ j : Fin r, (eF (tE p).2 j) • leq.symm (bF j) := by
              conv_lhs => rw [hfp]
              rw [map_sum]
              exact Finset.sum_congr rfl fun j _ => map_smul leq.symm _ _
          _ = _ := Finset.sum_congr rfl fun j _ => by
              have hχ1 : χC p.proj = 1 := by simp [χC, hp1']
              change _ = _ • (χC p.proj • tE.symm p.proj (bF j))
              rw [hχ1, one_smul]; rfl
      change J p.proj p.snd = ∑ j : Fin r, (eF (tE p).2 j) • J p.proj (ej j p.proj)
      rw [hsnd, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul (J p.proj) _ _
    exact hmap_to_tot (fun p : TotalSpace F E => dbl.embed₁ p.proj)
      (fun p : TotalSpace F E => J p.proj p.snd) p₀
      (dbl.smooth₁.contMDiffAt.comp p₀ hproj) hJ_p
      (fun p => by rw [hPt_eq p.proj]; exact hP_J p.proj p.snd)
  · intro stilde
    have hw : ContMDiff (boundaryModel n) 𝓘(ℝ, CN N) ∞
        (fun x => Ψ (dbl.embed₁ x) (stilde (dbl.embed₁ x))) :=
      (hsec_to_cn stilde).comp dbl.smooth₁
    have hwk : ∀ k : Fin N, ContMDiff (boundaryModel n) 𝓘(ℝ, ℂ) ∞
        (fun x => Ψ (dbl.embed₁ x) (stilde (dbl.embed₁ x)) k) := fun k =>
      ((EuclideanSpace.proj k : CN N →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hw
    let pb : ContMDiffSection (boundaryModel n) F ∞ E := ∑ k : Fin N, smulSec (hwk k) (s k)
    refine pb.contMDiff.congr fun x => ?_
    have hs : ∀ S : Finset (Fin N),
        (∑ k ∈ S, smulSec (hwk k) (s k) : ContMDiffSection (boundaryModel n) F ∞ E) x =
          ∑ k ∈ S, (Ψ (dbl.embed₁ x) (stilde (dbl.embed₁ x)) k) • s k x := by
      intro S
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a S has ih =>
        rw [Finset.sum_insert has, ContMDiffSection.coe_add, Pi.add_apply, ih,
          Finset.sum_insert has]; rfl
    simp only [TotalSpace.mk']; congr 1; exact (hs Finset.univ).symm
  · intro s₀
    rcases global_smooth_extend dbl (hJ_sec_cd s₀) with ⟨w₀, hw₀_cd, hw₀_eq⟩
    let w : Mtilde → CN N := fun q => Ptilde q (w₀ q)
    have happ_bil : IsBoundedBilinearMap ℝ (fun p : (CN N →L[ℂ] CN N) × CN N => p.1 p.2) :=
      { add_left := fun _ _ _ => rfl
        smul_left := fun _ _ _ => rfl
        add_right := fun a b c => a.map_add b c
        smul_right := fun a L c => by
          change L ((a : ℂ) • c) = a • L c
          rw [L.map_smul]; rfl
        bound := ⟨1, zero_lt_one, fun a b => by simpa [one_mul] using a.le_opNorm b⟩ }
    have hw_cd : ContMDiff (interiorModel n) 𝓘(ℝ, CN N) ∞ w :=
      happ_bil.contDiff.contMDiff.comp (hPt_cd.prodMk_space hw₀_cd)
    have hw_r : ∀ q, Ptilde q (w q) = w q := fun q => DFunLike.congr_fun (hPt_idem q) (w₀ q)
    refine ⟨⟨fun q => Ψinv q (w q), hcn_to_sec w hw_cd hw_r⟩, fun x => ?_⟩
    apply hΨ_inj (dbl.embed₁ x)
    change Ψ (dbl.embed₁ x) (Ψinv (dbl.embed₁ x) (w (dbl.embed₁ x))) = _
    rw [hΨ_right _ _ (hw_r _), hΨ_iso]
    dsimp [w]; rw [hPt_eq x, hw₀_eq x, hP_J x (s₀ x)]
  · intro x u v
    rw [hht_eq, hΨ_iso, hΨ_iso, hJ_iso]
  · intro X Xtilde s₀ stilde x hX hs₀
    apply hΨ_inj (dbl.embed₁ x)
    rw [hΨ_cov, hΨ_iso, hnabla_gauss', hPt_eq x, hX, hs₀ x, hΨ_iso]
    congr 2
    have hcomp_fn : (fun z => Ψ z (stilde z)) ∘ dbl.embed₁ = (fun y => J y (s₀ y)) := by
      ext y; simp [Function.comp_apply, hs₀ y, hΨ_iso]
    have hc := mfderiv_comp x
      ((hsec_to_cn stilde).contMDiffAt.mdifferentiableAt hinf)
      (dbl.smooth₁.contMDiffAt.mdifferentiableAt hinf)
    rw [hcomp_fn] at hc
    exact (DFunLike.congr_fun hc (X x)).symm

theorem main_proof :
    ∀ (n : ℕ) [NeZero n]
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
      [IsManifold (boundaryModel n) ∞ M]
      (gM : RiemannianMetric (boundaryModel n) M)
      (Mtilde : Type) [TopologicalSpace Mtilde] [T2Space Mtilde]
      [SecondCountableTopology Mtilde] [CompactSpace Mtilde]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
      [IsManifold (interiorModel n) ∞ Mtilde]
      (gtilde : RiemannianMetric (interiorModel n) Mtilde)
      (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
      (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
      [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
      [ContMDiffVectorBundle ∞ F E (boundaryModel n)]
      (h : HermitianMetric (boundaryModel n) F E)
      (nabla : CompatibleConnection (boundaryModel n) F E h),
      ExtendsToDouble n M gM Mtilde gtilde dbl F E h nabla := by
  intro n _ M _ _ _ _ _ _ gM Mtilde _ _ _ _ _ _ gtilde dbl F _ _ _ E _ _ _ _ _ _ _ _ h nabla
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  by_cases hemp : IsEmpty M
  · exact extends_trivial_case n M gM Mtilde gtilde dbl F E h nabla (Or.inl hemp)
  have : Nonempty M := not_isEmpty_iff.mp hemp
  let r := Module.finrank ℂ F
  by_cases hr0 : r = 0
  · exact extends_trivial_case n M gM Mtilde gtilde dbl F E h nabla
      (Or.inr (Module.finrank_zero_iff.mp hr0))
  rcases exists_parseval_frame h with ⟨N, s, hpars⟩
  let J : ∀ x : M, E x →ₗ[ℂ] CN N := fun x =>
    { toFun := fun u => WithLp.toLp 2 (fun k : Fin N => h.inner x (s k x) u)
      map_add' := fun u v => by ext k; exact h.add_right x (s k x) u v
      map_smul' := fun c u => by ext k; exact h.smul_right x c (s k x) u }
  have hJ_iso : ∀ (x : M) (u v : E x), @inner ℂ (CN N) _ (J x u) (J x v) = h.inner x u v := by
    intro x u v
    rw [cn_inner_apply]
    conv_rhs => rw [hpars x u, herm_sum_left]
    exact Finset.sum_congr rfl fun k _ => (herm_smul_left h x _ _ _).symm
  have hJ_inj : ∀ x : M, Function.Injective (J x) := by
    intro x u v huv
    by_contra hne
    have hpos := h.pos_re x (u - v) (sub_ne_zero.mpr hne)
    rw [← hJ_iso, map_sub, huv, sub_self, inner_zero_right, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hJ_sec_cd : ∀ t : ContMDiffSection (boundaryModel n) F ∞ E,
      ContMDiff (boundaryModel n) 𝓘(ℝ, CN N) ∞ (fun x => J x (t x)) := by
    intro t
    have hsum : ∀ S : Finset (Fin N), ContMDiff (boundaryModel n) 𝓘(ℝ, CN N) ∞
        (fun x => ∑ k ∈ S, h.inner x (s k x) (t x) • (EuclideanSpace.single k 1 : CN N)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact contMDiff_const
      | insert a S has ih =>
        simp_rw [Finset.sum_insert has]
        have hsm : ContDiff ℝ ∞ (fun c : ℂ => c • (EuclideanSpace.single a 1 : CN N)) :=
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            (EuclideanSpace.single a 1 : CN N)).restrictScalars ℝ).contDiff
        exact (hsm.contMDiff.comp (h.smooth (s a) t)).add ih
    refine (hsum Finset.univ).congr fun x => ?_
    ext k
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single k (fun j _ hjk => if_neg (Ne.symm hjk))
      (fun hnot => absurd (Finset.mem_univ k) hnot), if_pos rfl]
    rfl
  let P : M → (CN N →L[ℂ] CN N) := fun x =>
    ∑ l : Fin N, ∑ k : Fin N, h.inner x (s l x) (s k x) • rankOneCLM l k
  have hclm_sum_entry : ∀ (c : Fin N → Fin N → ℂ) (w : CN N) (l : Fin N),
      ((∑ j : Fin N, ∑ k : Fin N, c j k • rankOneCLM j k : CN N →L[ℂ] CN N) w) l =
        ∑ k : Fin N, c l k * w k := by
    intro c w l
    have h1 : ((∑ j : Fin N, ∑ k : Fin N, c j k • rankOneCLM j k : CN N →L[ℂ] CN N) w) =
        ∑ j : Fin N, ∑ k : Fin N, c j k • (rankOneCLM j k w) := by simp
    rw [h1]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, rankOneCLM_apply, smul_eq_mul]
    rw [Finset.sum_eq_single l (fun j _ hjl => Finset.sum_eq_zero fun k _ => by
        rw [if_neg (Ne.symm hjl), mul_zero])
      (fun hnot => absurd (Finset.mem_univ l) hnot)]
    exact Finset.sum_congr rfl fun k _ => by rw [if_pos rfl]
  have hP_apply : ∀ (x : M) (w : CN N), P x w = J x (∑ k : Fin N, (w k) • s k x) := by
    intro x w; ext l
    rw [hclm_sum_entry]
    change _ = h.inner x (s l x) (∑ k : Fin N, w k • s k x)
    simp only [herm_sum_right, h.smul_right]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hP_J : ∀ (x : M) (u : E x), P x (J x u) = J x u := fun x u => by
    rw [hP_apply]; congr 1; exact (hpars x u).symm
  have hmat_cd : ∀ (c : Fin N → Fin N → M → ℂ),
      (∀ l k, ContMDiff (boundaryModel n) 𝓘(ℝ, ℂ) ∞ (c l k)) →
      ContMDiff (boundaryModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞
        (fun x => ∑ l : Fin N, ∑ k : Fin N, c l k x • rankOneCLM l k) := by
    intro c hc
    have hbil : ∀ l k : Fin N, ContDiff ℝ ∞
        (fun z : ℂ => z • (rankOneCLM l k : CN N →L[ℂ] CN N)) := fun l k =>
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (rankOneCLM l k : CN N →L[ℂ] CN N)).restrictScalars ℝ).contDiff
    have h1 : ∀ (l : Fin N) (S : Finset (Fin N)),
        ContMDiff (boundaryModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞
          (fun x => ∑ k ∈ S, c l k x • rankOneCLM l k) := fun l S => by
      induction S using Finset.induction_on with
      | empty => exact contMDiff_const
      | insert a S has ih =>
        simp_rw [Finset.sum_insert has]; exact ((hbil l a).contMDiff.comp (hc l a)).add ih
    have h2 : ∀ S : Finset (Fin N),
        ContMDiff (boundaryModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞
          (fun x => ∑ l ∈ S, ∑ k : Fin N, c l k x • rankOneCLM l k) := fun S => by
      induction S using Finset.induction_on with
      | empty => exact contMDiff_const
      | insert a S has ih =>
        simp_rw [Finset.sum_insert has]; exact (h1 a Finset.univ).add ih
    exact h2 Finset.univ
  have hP_cd : ContMDiff (boundaryModel n) 𝓘(ℝ, CN N →L[ℂ] CN N) ∞ P :=
    hmat_cd _ fun l k => h.smooth (s l) (s k)
  have hP_sa : ∀ x, ContinuousLinearMap.adjoint (P x) = P x := fun x => by
    refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun z => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, cn_inner_apply, cn_inner_apply]
    have hL : ∑ l : Fin N, starRingEnd ℂ (z l) * P x w l =
        ∑ l : Fin N, ∑ k : Fin N, starRingEnd ℂ (z l) * (h.inner x (s l x) (s k x) * w k) :=
      Finset.sum_congr rfl fun l _ => by rw [hclm_sum_entry, Finset.mul_sum]
    have hR : ∑ k : Fin N, starRingEnd ℂ (P x z k) * w k =
        ∑ k : Fin N, ∑ l : Fin N,
          starRingEnd ℂ (h.inner x (s k x) (s l x) * z l) * w k :=
      Finset.sum_congr rfl fun k _ => by rw [hclm_sum_entry, map_sum, Finset.sum_mul]
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, h.conj_symm]; ring
  have hP_idem : ∀ x, P x * P x = P x := fun x =>
    ContinuousLinearMap.ext fun w => by
      change P x (P x w) = P x w
      have h1 := hP_apply x w
      rw [h1, hP_J]
  have hP_rank : ∀ x, Module.finrank ℂ (LinearMap.range (P x).toLinearMap) = r := by
    intro x
    have hrange : LinearMap.range (P x).toLinearMap = LinearMap.range (J x) := by
      ext w; exact ⟨fun ⟨z, hz⟩ => ⟨_, hz ▸ (hP_apply x z).symm⟩,
        fun ⟨u, hu⟩ => ⟨J x u, hu ▸ hP_J x u⟩⟩
    rw [hrange, LinearMap.finrank_range_of_inj (hJ_inj x)]
    let t := trivializationAt F E x
    have hx := mem_baseSet_trivializationAt F E x
    let leq : E x ≃ₗ[ℂ] F :=
      { toFun := fun u => (t ⟨x, u⟩).2
        map_add' := (t.linear ℂ hx).map_add
        map_smul' := (t.linear ℂ hx).map_smul
        invFun := fun z => t.symm x z
        left_inv := fun u => t.symm_apply_apply_mk hx u
        right_inv := fun z => congrArg Prod.snd (t.apply_mk_symm hx z) }
    exact leq.finrank_eq
  rcases extend_smooth_projection dbl P hP_cd hP_sa hP_idem hP_rank with
    ⟨Ptilde, hPt_cd, hPt_sa, hPt_idem, hPt_rank, hPt_eq⟩
  rcases projection_local_frames Ptilde hPt_cd hPt_idem hPt_rank with
    ⟨A, Linv, hBopen, hBmem, hA_cd, hLinv_cd, hA_range, hLinv_left, hLinv_right⟩
  have hfinF : Module.finrank ℂ F = r := rfl
  exact finish_extension (n := n) (F := F) (E := E) (N := N) (r := r)
    dbl h nabla hinf s hpars J hJ_iso hJ_sec_cd (fun _ _ _ => rfl)
    P hclm_sum_entry hP_apply hP_J hmat_cd hP_cd hP_sa hP_idem
    Ptilde hPt_cd hPt_sa hPt_idem hPt_eq
    A Linv hBopen hBmem hA_cd hLinv_cd hA_range hLinv_left hLinv_right
    (((Module.finBasisOfFinrankEq ℂ F hfinF).equivFun.trans
      (WithLp.linearEquiv 2 ℂ (Fin r → ℂ)).symm).toContinuousLinearEquiv)
end MO396842Proof

theorem OMA.solution : type_of% @OMA.S_mo_396842.main := MO396842Proof.main_proof
