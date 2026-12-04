import OMAStatements.S_mo_481491
import Mathlib

/-!
# Proof of `OMA.S_mo_481491.main`

We prove existence and uniqueness (up to scalar multiple) of a nonzero polynomial of degree
at most `n + 1` in the linear span of the perfect-matching products
`∏_{k=0}^{n-1} f_{σ(2k), σ(2k+1)}`, where `f_{i,j} = (t_i - t_j) X_i X_j + X_i - X_j`.

* **Existence:** Following the Varchenko-type determinant construction discussed on
  MathOverflow 481491, we define the `n × n` matrix `M_{i,j} = f_{n+j, i} / (t_{n+j} - t_i)`
  and set `g = det M`. Expanding `det M` along permutations expresses `g` as an `ℝ`-linear
  combination of matching products in `A`. Writing `M = N + R` with `N_{i,j} = (X_{n+j} - X_i)/(t_{n+j} - t_i)`
  (degree `≤ 1`) and the rank-one matrix `R_{i,j} = X_i X_{n+j}` (degree `2`), multilinearity of
  the determinant kills all terms choosing `≥ 2` rows from `R`, giving `g.totalDegree ≤ n + 1`.
  Setting variables outside `lead` to `0` isolates the `r = n - 1` term and evaluates
  `g.coeff lead` to a Cauchy-like determinant, shown nonzero by univariate root counting.
* **Uniqueness:** Every `h ∈ span A` is multiaffine of minimum degree `≥ n` and satisfies
  a polynomial reversal identity relating `revEval y h` to a homogeneous degree-`n` polynomial
  `Q(t - y)` whose values on `n`-element indicators match the degree-`n` coefficients of `h`.
  When `h.totalDegree ≤ n + 1`, evaluating `revEval` on `(n - 1)`-subsets `W` yields
  `c_{Wᶜ} ∏_{i ∈ W} (t_i - t_c) = Q(1_{W ∪ {c}}) ∏_{j ∉ W ∪ {c}} (t_c - t_j)`.
  If `h.coeff lead = 0`, walking across `(n - 1)`-subsets forces all degree-`(n + 1)` and
  degree-`n` coefficients of `h` to vanish, hence `h = 0`.
-/

namespace OMA.P_mo_481491

open MvPolynomial

noncomputable section

section Helpers

variable {n : ℕ}

private def ind (S : Finset (Fin (2 * n))) : Fin (2 * n) →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

private lemma ind_apply (S : Finset (Fin (2 * n))) (i : Fin (2 * n)) :
    ind S i = if i ∈ S then 1 else 0 := by
  simp only [ind, Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases hi : i ∈ S
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [hbi]
    · intro hni
      exact absurd hi hni
  · rw [if_neg hi, Finset.sum_eq_zero]
    intro b hb
    have hbi : b ≠ i := fun h => hi (h ▸ hb)
    simp [hbi]

private lemma ind_support (S : Finset (Fin (2 * n))) : (ind S).support = S := by
  ext i
  simp [Finsupp.mem_support_iff, ind_apply]

private lemma ind_sum (S : Finset (Fin (2 * n))) :
    (ind S).sum (fun _ k => k) = S.card := by
  rw [Finsupp.sum, ind_support]
  calc
    ∑ i ∈ S, ind S i = ∑ _i ∈ S, 1 := Finset.sum_congr rfl fun i hi => by simp [ind_apply, hi]
    _ = S.card := by simp

private lemma ind_injective : Function.Injective (ind (n := n)) := by
  intro S T h
  have := congrArg Finsupp.support h
  rwa [ind_support, ind_support] at this

private lemma ind_empty : ind (∅ : Finset (Fin (2 * n))) = 0 := by
  simp [ind]

private lemma ind_insert {a : Fin (2 * n)} {S : Finset (Fin (2 * n))} (ha : a ∉ S) :
    ind (insert a S) = Finsupp.single a 1 + ind S := by
  simp [ind, Finset.sum_insert ha]

private lemma monomial_ind (S : Finset (Fin (2 * n))) :
    (monomial (ind S) (1 : ℝ) : MvPolynomial (Fin (2 * n)) ℝ) = ∏ i ∈ S, X i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ind_empty]
  | @insert a S ha ih =>
    rw [ind_insert ha, Finset.prod_insert ha, ← ih, X, monomial_mul, one_mul]

private lemma eval_prod_X (x : Fin (2 * n) → ℝ) (S : Finset (Fin (2 * n))) :
    eval x (∏ i ∈ S, (X i : MvPolynomial (Fin (2 * n)) ℝ)) = ∏ i ∈ S, x i := by
  simp [map_prod]

private def lo (i : Fin n) : Fin (2 * n) := ⟨i.val, by omega⟩
private def hi (j : Fin n) : Fin (2 * n) := ⟨n + j.val, by omega⟩

private lemma lo_injective : Function.Injective (lo (n := n)) := by
  intro a b h
  ext
  simpa [lo] using congrArg Fin.val h

private lemma hi_injective : Function.Injective (hi (n := n)) := by
  intro a b h
  ext
  have := congrArg Fin.val h
  dsimp [hi] at this
  omega

private lemma hi_ne_lo (j i : Fin n) : hi j ≠ lo i := by
  intro h
  have := congrArg Fin.val h
  dsimp [hi, lo] at this
  omega

private def leadSet (n : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun i : Fin (2 * n) => n - 1 ≤ i.val)

private lemma leadSet_card (hn : 1 ≤ n) : (leadSet n).card = n + 1 := by
  have hbij : (leadSet n).card = (Finset.univ : Finset (Fin (n + 1))).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val - (n - 1), by
      have h1 : n - 1 ≤ i.val := (Finset.mem_filter.mp hi).2
      have h2 : i.val < 2 * n := i.isLt
      omega⟩) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha' : n - 1 ≤ a.val := (Finset.mem_filter.mp ha).2
      have hb' : n - 1 ≤ b.val := (Finset.mem_filter.mp hb).2
      have hval : a.val - (n - 1) = b.val - (n - 1) := congrArg Fin.val hab
      ext
      omega
    · intro k _
      refine ⟨⟨n - 1 + k.val, by omega⟩, ?_, ?_⟩
      · simp only [leadSet, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · ext
        dsimp
        omega
  simpa using hbij

private lemma leadSet_eq_insert (hn : 1 ≤ n) :
    leadSet n = insert (lo ⟨n - 1, by omega⟩) (Finset.univ.image (hi (n := n))) := by
  ext x
  simp only [leadSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_image]
  constructor
  · intro hx
    by_cases h : x.val = n - 1
    · left
      ext
      simpa [lo] using h
    · right
      refine ⟨⟨x.val - n, by omega⟩, ?_⟩
      ext
      dsimp [hi]
      omega
  · rintro (rfl | ⟨j, rfl⟩)
    · simp [lo]
    · simp only [hi]
      omega

private lemma lo_last_not_mem_image_hi (hn : 1 ≤ n) :
    lo ⟨n - 1, by omega⟩ ∉ Finset.univ.image (hi (n := n)) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro j
  exact hi_ne_lo j ⟨n - 1, by omega⟩

private lemma totalDegree_le_of_coeff_zero {p : MvPolynomial (Fin (2 * n)) ℝ} {d : ℕ}
    (h : ∀ m ∈ p.support, m.sum (fun _ k => k) ≤ d) : p.totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree]
  exact Finset.sup_le h

private lemma coeff_eq_zero_of_totalDegree_lt {p : MvPolynomial (Fin (2 * n)) ℝ}
    {m : Fin (2 * n) →₀ ℕ} (h : p.totalDegree < m.sum (fun _ k => k)) :
    p.coeff m = 0 := by
  by_contra hne
  have hm : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : m.sum (fun _ k => k) ≤ p.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin (2 * n) →₀ ℕ => s.sum (fun _ k => k)) hm
  omega

private lemma totalDegree_finset_prod_le {ι : Type*} (s : Finset ι)
    (q : ι → MvPolynomial (Fin (2 * n)) ℝ) (d : ι → ℕ)
    (hd : ∀ i ∈ s, (q i).totalDegree ≤ d i) :
    (∏ i ∈ s, q i).totalDegree ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      (q a * ∏ i ∈ s, q i).totalDegree
          ≤ (q a).totalDegree + (∏ i ∈ s, q i).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ d a + ∑ i ∈ s, d i :=
        add_le_add (hd a (Finset.mem_insert_self a s))
          (ih fun i hi => hd i (Finset.mem_insert_of_mem hi))

private lemma totalDegree_X_sub_X_le (a b : Fin (2 * n)) :
    (X a - X b : MvPolynomial (Fin (2 * n)) ℝ).totalDegree ≤ 1 := by
  calc
    (X a - X b : MvPolynomial (Fin (2 * n)) ℝ).totalDegree
        ≤ max (X a : MvPolynomial (Fin (2 * n)) ℝ).totalDegree
            (X b : MvPolynomial (Fin (2 * n)) ℝ).totalDegree := MvPolynomial.totalDegree_sub _ _
    _ ≤ 1 := by simp [MvPolynomial.totalDegree_X]

private lemma totalDegree_X_mul_X_le (a b : Fin (2 * n)) :
    (X a * X b : MvPolynomial (Fin (2 * n)) ℝ).totalDegree ≤ 2 := by
  calc
    (X a * X b : MvPolynomial (Fin (2 * n)) ℝ).totalDegree
        ≤ (X a : MvPolynomial (Fin (2 * n)) ℝ).totalDegree +
          (X b : MvPolynomial (Fin (2 * n)) ℝ).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 2 := by simp [MvPolynomial.totalDegree_X]

private lemma coeff_X_mul_eq_zero_of_apply_zero (i : Fin (2 * n))
    (q : MvPolynomial (Fin (2 * n)) ℝ) (m : Fin (2 * n) →₀ ℕ) (hm : m i = 0) :
    (X i * q).coeff m = 0 := by
  rw [X, MvPolynomial.coeff_monomial_mul']
  have hnot : ¬ Finsupp.single i 1 ≤ m := by
    intro hle
    have := hle i
    simp [hm] at this
  simp [hnot]

end Helpers

section Existence

variable {n : ℕ} (t : Fin (2 * n) → ℝ)

private def fPoly (i j : Fin (2 * n)) : MvPolynomial (Fin (2 * n)) ℝ :=
  C (t i - t j) * X i * X j + X i - X j

private def matchSet : Set (MvPolynomial (Fin (2 * n)) ℝ) :=
  {p | ∃ σ : Equiv.Perm (Fin (2 * n)),
    p = ∏ k : Fin n, fPoly t (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)}

private noncomputable def varMatrix : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (2 * n)) ℝ) :=
  fun i j => C ((t (hi j) - t (lo i))⁻¹) * fPoly t (hi j) (lo i)

private noncomputable def linMatrix : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (2 * n)) ℝ) :=
  fun i j => C ((t (hi j) - t (lo i))⁻¹) * (X (hi j) - X (lo i))

private noncomputable def rk1Matrix (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (2 * n)) ℝ) :=
  fun i j => X (lo i) * X (hi j)

private lemma varMatrix_eq_add (ht : Function.Injective t) :
    varMatrix t = linMatrix t + rk1Matrix n := by
  refine Matrix.ext fun i j => ?_
  simp only [varMatrix, linMatrix, rk1Matrix, Matrix.add_apply, fPoly]
  have hne : t (hi j) - t (lo i) ≠ 0 :=
    sub_ne_zero.mpr (ht.ne (hi_ne_lo j i))
  have hinv : (t (hi j) - t (lo i))⁻¹ * (t (hi j) - t (lo i)) = 1 :=
    inv_mul_cancel₀ hne
  have hC : C ((t (hi j) - t (lo i))⁻¹) * C (t (hi j) - t (lo i)) =
      (1 : MvPolynomial (Fin (2 * n)) ℝ) := by
    rw [← map_mul, hinv, map_one]
  calc
    C ((t (hi j) - t (lo i))⁻¹) * (C (t (hi j) - t (lo i)) * X (hi j) * X (lo i) + X (hi j) - X (lo i))
        = (C ((t (hi j) - t (lo i))⁻¹) * C (t (hi j) - t (lo i))) * (X (lo i) * X (hi j)) +
          C ((t (hi j) - t (lo i))⁻¹) * (X (hi j) - X (lo i)) := by ring
    _ = C ((t (hi j) - t (lo i))⁻¹) * (X (hi j) - X (lo i)) + X (lo i) * X (hi j) := by
      rw [hC, one_mul, add_comm]

private def permFromBipartite (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) where
  toFun x :=
    if h : x.val % 2 = 0 then hi ⟨x.val / 2, by omega⟩
    else lo (π ⟨x.val / 2, by omega⟩)
  invFun y :=
    if h : y.val < n then ⟨2 * (π.symm ⟨y.val, h⟩).val + 1, by omega⟩
    else ⟨2 * (y.val - n), by omega⟩
  left_inv x := by
    dsimp only
    have hx := x.isLt
    by_cases h : x.val % 2 = 0
    · rw [dif_pos h]
      have hnot : ¬ ((hi (⟨x.val / 2, by omega⟩ : Fin n)).val < n) := by
        dsimp [hi]
        omega
      rw [dif_neg hnot]
      ext
      simp only [hi]
      omega
    · rw [dif_neg h]
      have hlt : (lo (π ⟨x.val / 2, by omega⟩)).val < n := (π ⟨x.val / 2, by omega⟩).isLt
      rw [dif_pos hlt]
      ext
      dsimp only
      have heq : (⟨(lo (π ⟨x.val / 2, by omega⟩)).val, hlt⟩ : Fin n) =
          π ⟨x.val / 2, by omega⟩ := Fin.ext rfl
      rw [heq, Equiv.symm_apply_apply]
      dsimp only
      omega
  right_inv y := by
    dsimp only
    have hy := y.isLt
    by_cases h : y.val < n
    · rw [dif_pos h]
      have hodd : ¬ ((2 * (π.symm ⟨y.val, h⟩).val + 1) % 2 = 0) := by omega
      rw [dif_neg hodd]
      ext
      dsimp only [lo]
      have hdiv : (⟨(2 * (π.symm ⟨y.val, h⟩).val + 1) / 2, by omega⟩ : Fin n) =
          π.symm ⟨y.val, h⟩ := by
        ext; dsimp; omega
      rw [hdiv, Equiv.apply_symm_apply]
    · rw [dif_neg h]
      have hev : (2 * (y.val - n)) % 2 = 0 := by omega
      rw [dif_pos hev]
      ext
      dsimp only [hi]
      omega

private lemma varMatrix_det_mem_span :
    (varMatrix t).det ∈ Submodule.span ℝ (matchSet t) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun π _ => ?_
  have hprod :
      ∏ i : Fin n, varMatrix t (π i) i =
        (∏ i : Fin n, (t (hi i) - t (lo (π i)))⁻¹) •
          ∏ i : Fin n, fPoly t (hi i) (lo (π i)) := by
    simp only [varMatrix]
    rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.C_mul']
  have hmemA : ∏ i : Fin n, fPoly t (hi i) (lo (π i)) ∈ matchSet t := by
    refine ⟨permFromBipartite π, ?_⟩
    refine Finset.prod_congr rfl fun k _ => ?_
    have hev : permFromBipartite π ⟨2 * k.val, by omega⟩ = hi k := by
      simp only [permFromBipartite, Equiv.coe_fn_mk]
      have h0 : (2 * k.val) % 2 = 0 := by omega
      rw [dif_pos h0]
      congr 1; ext; dsimp; omega
    have hodd : permFromBipartite π ⟨2 * k.val + 1, by omega⟩ = lo (π k) := by
      simp only [permFromBipartite, Equiv.coe_fn_mk]
      have h1 : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
      rw [dif_neg h1]
      congr 1; congr 1; ext; dsimp; omega
    rw [hev, hodd]
  rw [hprod]
  have hmem :
      ((∏ i : Fin n, (t (hi i) - t (lo (π i)))⁻¹) •
        ∏ i : Fin n, fPoly t (hi i) (lo (π i))) ∈ Submodule.span ℝ (matchSet t) :=
    Submodule.smul_mem _ _ (Submodule.subset_span hmemA)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · simpa [hs] using hmem
  · simpa [hs] using Submodule.neg_mem _ hmem

private noncomputable def mixMatrix (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (2 * n)) ℝ) :=
  fun i j => if i ∈ S then rk1Matrix n i j else linMatrix t i j

private lemma det_varMatrix_eq_sum_mix (ht : Function.Injective t) :
    (varMatrix t).det = ∑ S : Finset (Fin n), (mixMatrix t S).det := by
  rw [varMatrix_eq_add t ht]
  have hdet_row : ∀ M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (2 * n)) ℝ),
      M.det = ∑ π : Equiv.Perm (Fin n), Equiv.Perm.sign π • ∏ i : Fin n, M i (π i) := by
    intro M
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  rw [hdet_row]
  simp_rw [hdet_row, Matrix.add_apply]
  calc
    ∑ π : Equiv.Perm (Fin n), Equiv.Perm.sign π •
        ∏ i : Fin n, (linMatrix t i (π i) + rk1Matrix n i (π i))
        = ∑ π : Equiv.Perm (Fin n), Equiv.Perm.sign π •
            ∑ S : Finset (Fin n), ∏ i : Fin n,
              (if i ∈ S then rk1Matrix n i (π i) else linMatrix t i (π i)) := by
          refine Finset.sum_congr rfl fun π _ => ?_
          congr 1
          have hcomm :
              (∏ i : Fin n, (linMatrix t i (π i) + rk1Matrix n i (π i))) =
                ∏ i : Fin n, (rk1Matrix n i (π i) + linMatrix t i (π i)) :=
            Finset.prod_congr rfl fun i _ => add_comm _ _
          rw [hcomm, Fintype.prod_add]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.prod_mul_prod_compl S (f := fun i =>
            if i ∈ S then rk1Matrix n i (π i) else linMatrix t i (π i))]
          congr 1
          · refine Finset.prod_congr rfl fun i hi => by simp [hi]
          · refine Finset.prod_congr rfl fun i hi => by
              have hni : i ∉ S := Finset.mem_compl.mp hi
              simp [hni]
    _ = ∑ π : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
          Equiv.Perm.sign π • ∏ i : Fin n, mixMatrix t S i (π i) := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Finset.smul_sum]
          rfl
    _ = ∑ S : Finset (Fin n), ∑ π : Equiv.Perm (Fin n),
          Equiv.Perm.sign π • ∏ i : Fin n, mixMatrix t S i (π i) := Finset.sum_comm

private lemma mixMatrix_det_eq_zero_of_two_le {S : Finset (Fin n)} (hS : 2 ≤ S.card) :
    (mixMatrix t S).det = 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  let M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (2 * n)) ℝ) :=
    (mixMatrix t S).updateRow a (fun j => (X (hi j) : MvPolynomial (Fin (2 * n)) ℝ))
  let M2 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (2 * n)) ℝ) :=
    M1.updateRow b (fun j => (X (hi j) : MvPolynomial (Fin (2 * n)) ℝ))
  have h1 : mixMatrix t S =
      M1.updateRow a ((X (lo a) : MvPolynomial (Fin (2 * n)) ℝ) • M1 a) := by
    refine Matrix.ext fun i j => ?_
    by_cases hi' : i = a
    · subst hi'
      simp [M1, mixMatrix, rk1Matrix, ha]
    · simp [M1, hi']
  have h2 : M1 =
      M2.updateRow b ((X (lo b) : MvPolynomial (Fin (2 * n)) ℝ) • M2 b) := by
    refine Matrix.ext fun i j => ?_
    by_cases hi' : i = b
    · subst hi'
      simp [M2, M1, mixMatrix, rk1Matrix, hb, hab.symm]
    · simp [M2, hi']
  have hdet2 : M2.det = 0 := by
    refine Matrix.det_zero_of_row_eq hab ?_
    funext j
    simp [M2, M1, hab]
  rw [h1, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
    h2, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hdet2, mul_zero, mul_zero]

private lemma det_varMatrix_eq_empty_add_sum (ht : Function.Injective t) :
    (varMatrix t).det = (mixMatrix t ∅).det + ∑ r : Fin n, (mixMatrix t {r}).det := by
  rw [det_varMatrix_eq_sum_mix t ht]
  have hpart :
      (Finset.univ : Finset (Finset (Fin n))) =
        ({∅} ∪ Finset.univ.image (fun r : Fin n => ({r} : Finset (Fin n)))) ∪
        (Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card)) := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, true_and, true_iff]
    by_cases h0 : S.card = 0
    · left; left; exact Finset.card_eq_zero.mp h0
    · by_cases h1 : S.card = 1
      · left; right
        obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨r, rfl⟩
      · right; omega
  have hdisj1 : Disjoint ({∅} ∪ Finset.univ.image (fun r : Fin n => ({r} : Finset (Fin n))))
      (Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    have h2 : 2 ≤ S.card := (Finset.mem_filter.mp hS2).2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at hS1
    rcases hS1 with rfl | ⟨r, rfl⟩ <;> simp at h2
  have hdisj0 : Disjoint ({∅} : Finset (Finset (Fin n)))
      (Finset.univ.image (fun r : Fin n => ({r} : Finset (Fin n)))) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    simp only [Finset.mem_singleton] at hS1
    subst hS1
    simp at hS2
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj0, Finset.sum_singleton]
  have hzero :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card), (mixMatrix t S).det = 0 :=
    Finset.sum_eq_zero fun S hS => mixMatrix_det_eq_zero_of_two_le t (Finset.mem_filter.mp hS).2
  rw [hzero, add_zero]
  congr 1
  rw [Finset.sum_image]
  intro a _ b _ hab
  exact Finset.singleton_injective hab

private lemma totalDegree_linMatrix_le (i j : Fin n) :
    (linMatrix t i j).totalDegree ≤ 1 := by
  calc
    (linMatrix t i j).totalDegree
        ≤ (C ((t (hi j) - t (lo i))⁻¹) : MvPolynomial (Fin (2 * n)) ℝ).totalDegree +
          (X (hi j) - X (lo i) : MvPolynomial (Fin (2 * n)) ℝ).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + 1 := add_le_add (by simp) (totalDegree_X_sub_X_le _ _)
    _ = 1 := zero_add 1

private lemma totalDegree_mixMatrix_empty_le :
    (mixMatrix t ∅).det.totalDegree ≤ n := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro π _
  have hsign : (Equiv.Perm.sign π • ∏ i : Fin n, mixMatrix t ∅ i (π i)).totalDegree ≤
      (∏ i : Fin n, mixMatrix t ∅ i (π i)).totalDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]
  calc
    (Equiv.Perm.sign π • ∏ i : Fin n, (mixMatrix t ∅).transpose (π i) i).totalDegree
        ≤ (∏ i : Fin n, mixMatrix t ∅ i (π i)).totalDegree := hsign
    _ ≤ ∑ _i : Fin n, 1 := totalDegree_finset_prod_le _ _ (fun _ => 1) fun i _ => by
          simpa [mixMatrix] using totalDegree_linMatrix_le t i (π i)
    _ = n := by simp

private lemma totalDegree_mixMatrix_singleton_le (r : Fin n) :
    (mixMatrix t {r}).det.totalDegree ≤ n + 1 := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro π _
  have hsign : (Equiv.Perm.sign π • ∏ i : Fin n, mixMatrix t {r} i (π i)).totalDegree ≤
      (∏ i : Fin n, mixMatrix t {r} i (π i)).totalDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]
  calc
    (Equiv.Perm.sign π • ∏ i : Fin n, (mixMatrix t {r}).transpose (π i) i).totalDegree
        ≤ (∏ i : Fin n, mixMatrix t {r} i (π i)).totalDegree := hsign
    _ ≤ ∑ i : Fin n, (if i = r then 2 else 1) :=
        totalDegree_finset_prod_le _ _ (fun i => if i = r then 2 else 1) fun i _ => by
          by_cases hir : i = r
          · subst hir
            simpa [mixMatrix, rk1Matrix] using totalDegree_X_mul_X_le (lo i) (hi (π i))
          · simpa [mixMatrix, hir] using totalDegree_linMatrix_le t i (π i)
    _ = n + 1 := by
        have hpos : 1 ≤ n := by have := r.isLt; omega
        have hsum : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase r, (1 : ℕ) = n - 1 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ r)]
        have hsplit : (∑ i : Fin n, (if i = r then 2 else 1)) =
            2 + ∑ i ∈ (Finset.univ : Finset (Fin n)).erase r, 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          simp only [ite_true]
          congr 1
          refine Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        omega

private lemma totalDegree_varMatrix_det_le (ht : Function.Injective t) :
    (varMatrix t).det.totalDegree ≤ n + 1 := by
  rw [det_varMatrix_eq_empty_add_sum t ht]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mixMatrix_empty_le t).trans (Nat.le_succ n)
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro r _
    exact totalDegree_mixMatrix_singleton_le t r

private lemma coeff_lead_mixMatrix_singleton_of_lt (r : Fin n) (hr : r.val < n - 1) :
    (mixMatrix t {r}).det.coeff (ind (leadSet n)) = 0 := by
  let M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (2 * n)) ℝ) :=
    (mixMatrix t {r}).updateRow r (fun j => (X (hi j) : MvPolynomial (Fin (2 * n)) ℝ))
  have h1 : mixMatrix t {r} =
      M1.updateRow r ((X (lo r) : MvPolynomial (Fin (2 * n)) ℝ) • M1 r) := by
    refine Matrix.ext fun i j => ?_
    by_cases hir : i = r
    · subst hir
      simp [M1, mixMatrix, rk1Matrix]
    · simp [M1, hir]
  rw [h1, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  apply coeff_X_mul_eq_zero_of_apply_zero
  rw [ind_apply, if_neg]
  simp only [leadSet, Finset.mem_filter, Finset.mem_univ, true_and, lo]
  omega

private noncomputable def cauchyLike : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val = n - 1 then 1 else (t (hi j) - t (lo i))⁻¹

private lemma cauchyLike_det_ne_zero (hn : 1 ≤ n) (ht : Function.Injective t) :
    (cauchyLike t).det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  let rLast : Fin n := ⟨n - 1, by omega⟩
  let S : Finset (Fin n) := Finset.univ.erase rLast
  let q : Polynomial ℝ :=
    Polynomial.C (w rLast) * (∏ i ∈ S, (Polynomial.X - Polynomial.C (t (lo i)))) +
    ∑ i ∈ S, Polynomial.C (w i) * (∏ k ∈ S.erase i, (Polynomial.X - Polynomial.C (t (lo k))))
  have hS_card : S.card = n - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ rLast)]
  have hdeg : q.natDegree ≤ n - 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · calc
        (Polynomial.C (w rLast) * ∏ i ∈ S, (Polynomial.X - Polynomial.C (t (lo i)))).natDegree
            ≤ (Polynomial.C (w rLast)).natDegree +
              (∏ i ∈ S, (Polynomial.X - Polynomial.C (t (lo i)))).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 0 + ∑ _i ∈ S, 1 := by
          rw [Polynomial.natDegree_C]
          refine add_le_add le_rfl ?_
          refine (Polynomial.natDegree_prod_le S _).trans ?_
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Polynomial.natDegree_X_sub_C]
        _ = n - 1 := by simp [hS_card]
    · refine (Polynomial.natDegree_sum_le S _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i hi => ?_⟩
      calc
        (Polynomial.C (w i) * ∏ k ∈ S.erase i, (Polynomial.X - Polynomial.C (t (lo k)))).natDegree
            ≤ (Polynomial.C (w i)).natDegree +
              (∏ k ∈ S.erase i, (Polynomial.X - Polynomial.C (t (lo k)))).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 0 + ∑ _k ∈ S.erase i, 1 := by
          rw [Polynomial.natDegree_C]
          refine add_le_add le_rfl ?_
          refine (Polynomial.natDegree_prod_le (S.erase i) _).trans ?_
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Polynomial.natDegree_X_sub_C]
        _ ≤ n - 1 := by
          simp only [Finset.sum_const, smul_eq_mul, mul_one, zero_add]
          rw [Finset.card_erase_of_mem hi, hS_card]
          omega
  have hroot : ∀ j : Fin n, q.eval (t (hi j)) = 0 := by
    intro j
    have hwj : ∑ i : Fin n, w i * cauchyLike t i j = 0 := by
      have := congrFun hw j
      simpa [Matrix.vecMul, dotProduct] using this
    have hsplit :
        w rLast + ∑ i ∈ S, w i * (t (hi j) - t (lo i))⁻¹ = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rLast)] at hwj
      have hr : cauchyLike t rLast j = 1 := by simp [cauchyLike, rLast]
      rw [hr, mul_one] at hwj
      have hrest : ∑ i ∈ S, w i * cauchyLike t i j =
          ∑ i ∈ S, w i * (t (hi j) - t (lo i))⁻¹ := by
        refine Finset.sum_congr rfl fun i hi' => ?_
        have hne : i ≠ rLast := (Finset.mem_erase.mp hi').1
        have hval : i.val ≠ n - 1 := fun hv => hne (Fin.ext hv)
        simp [cauchyLike, hval]
      simpa [S, hrest] using hwj
    have hPne : ∏ i ∈ S, (t (hi j) - t (lo i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ht.ne (hi_ne_lo j i))
    have heval :
        q.eval (t (hi j)) =
          (∏ k ∈ S, (t (hi j) - t (lo k))) *
            (w rLast + ∑ i ∈ S, w i * (t (hi j) - t (lo i))⁻¹) := by
      simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_finsetSum]
      rw [mul_add, mul_comm (w rLast), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi' => ?_
      have hfac := Finset.mul_prod_erase S (fun k => t (hi j) - t (lo k)) hi'
      have hne : t (hi j) - t (lo i) ≠ 0 := sub_ne_zero.mpr (ht.ne (hi_ne_lo j i))
      rw [← hfac]
      field_simp [hne]
    rw [heval, hsplit, mul_zero]
  have hq0 : q = 0 := by
    by_contra hqne
    have hsub : Finset.univ.image (fun j : Fin n => t (hi j)) ⊆ q.roots.toFinset := by
      intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqne).mpr (hroot j))
    have hcard_im : (Finset.univ.image (fun j : Fin n => t (hi j))).card = n := by
      rw [Finset.card_image_of_injective Finset.univ (f := fun j : Fin n => t (hi j))
        (fun a b h => hi_injective (ht h)), Finset.card_fin]
    have hcard_le : n ≤ q.natDegree := by
      calc
        n = (Finset.univ.image (fun j : Fin n => t (hi j))).card := hcard_im.symm
        _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ q.roots.card := Multiset.toFinset_card_le _
        _ ≤ q.natDegree := Polynomial.card_roots' q
    omega
  have hw_S : ∀ i ∈ S, w i = 0 := by
    intro i hi'
    have h0 : q.eval (t (lo i)) = 0 := by rw [hq0, Polynomial.eval_zero]
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_finsetSum] at h0
    have hterm1 : ∏ k ∈ S, (t (lo i) - t (lo k)) = 0 :=
      Finset.prod_eq_zero hi' (sub_self _)
    rw [hterm1, mul_zero, zero_add] at h0
    rw [Finset.sum_eq_single i] at h0
    · have hne : ∏ k ∈ S.erase i, (t (lo i) - t (lo k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk =>
          sub_ne_zero.mpr (ht.ne (lo_injective.ne (Finset.mem_erase.mp hk).1.symm))
      exact (mul_eq_zero.mp h0).resolve_right hne
    · intro k hk hki
      have hi_mem : i ∈ S.erase k := Finset.mem_erase.mpr ⟨hki.symm, hi'⟩
      rw [Finset.prod_eq_zero hi_mem (sub_self _), mul_zero]
    · intro hni
      exact absurd hi' hni
  have hw_last : w rLast = 0 := by
    have h0 : q.eval (t (hi ⟨0, by omega⟩)) = 0 := by rw [hq0, Polynomial.eval_zero]
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_finsetSum] at h0
    have hsum0 : ∑ i ∈ S, w i * ∏ k ∈ S.erase i, (t (hi ⟨0, by omega⟩) - t (lo k)) = 0 :=
      Finset.sum_eq_zero fun i hi' => by rw [hw_S i hi', zero_mul]
    rw [hsum0, add_zero] at h0
    have hne : ∏ i ∈ S, (t (hi ⟨0, by omega⟩) - t (lo i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ht.ne (hi_ne_lo _ _))
    exact (mul_eq_zero.mp h0).resolve_right hne
  apply hw0
  ext i
  by_cases hir : i = rLast
  · subst hir; exact hw_last
  · exact hw_S i (Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩)

private noncomputable def evalLead (n : ℕ) :
    MvPolynomial (Fin (2 * n)) ℝ →ₐ[ℝ] MvPolynomial (Fin (2 * n)) ℝ :=
  MvPolynomial.aeval (fun k : Fin (2 * n) => if k ∈ leadSet n then X k else 0)

private lemma coeff_evalLead_lead (p : MvPolynomial (Fin (2 * n)) ℝ) :
    (evalLead n p).coeff (ind (leadSet n)) = p.coeff (ind (leadSet n)) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial m a =>
    rw [evalLead, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      MvPolynomial.smul_eq_C_mul, mul_one]
    have hprod :
        (Finsupp.prod m fun k e => (if k ∈ leadSet n then (X k : MvPolynomial (Fin (2 * n)) ℝ) else 0) ^ e) =
          if m.support ⊆ leadSet n then monomial m (1 : ℝ) else 0 := by
      by_cases hsub : m.support ⊆ leadSet n
      · rw [if_pos hsub, Finsupp.prod]
        calc
          ∏ k ∈ m.support, (if k ∈ leadSet n then (X k : MvPolynomial (Fin (2 * n)) ℝ) else 0) ^ m k
              = ∏ k ∈ m.support, (X k : MvPolynomial (Fin (2 * n)) ℝ) ^ m k :=
                Finset.prod_congr rfl fun k hk => by rw [if_pos (hsub hk)]
          _ = monomial m (1 : ℝ) := by
                rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      · rw [if_neg hsub, Finsupp.prod]
        obtain ⟨k, hk, hkn⟩ := Finset.not_subset.mp hsub
        have hmk : m k ≠ 0 := Finsupp.mem_support_iff.mp hk
        refine Finset.prod_eq_zero hk ?_
        rw [if_neg hkn, zero_pow hmk]
    rw [hprod]
    by_cases hsub : m.support ⊆ leadSet n
    · rw [if_pos hsub]
      simp [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
    · rw [if_neg hsub, mul_zero, MvPolynomial.coeff_zero, MvPolynomial.coeff_monomial]
      rw [if_neg]
      intro hmeq
      subst hmeq
      exact hsub (by rw [ind_support])

private lemma coeff_lead_mixMatrix_last (hn : 1 ≤ n) :
    (mixMatrix t {⟨n - 1, by omega⟩}).det.coeff (ind (leadSet n)) = (cauchyLike t).det := by
  let rLast : Fin n := ⟨n - 1, by omega⟩
  rw [← coeff_evalLead_lead]
  have hmap :
      evalLead n (mixMatrix t {rLast}).det =
        ((mixMatrix t {rLast}).map (evalLead n)).det := by
    simpa using (AlgHom.map_det (evalLead n) (mixMatrix t {rLast}))
  rw [hmap]
  rw [← Matrix.det_transpose ((mixMatrix t {rLast}).map (evalLead n)), Matrix.det_apply,
    ← Matrix.det_transpose (cauchyLike t), Matrix.det_apply]
  have hentry : ∀ (i j : Fin n),
      evalLead n (mixMatrix t {rLast} i j) =
        C (cauchyLike t i j) *
          (if i = rLast then X (lo rLast) * X (hi j) else X (hi j)) := by
    intro i j
    have hhi : hi j ∈ leadSet n := by
      simp only [leadSet, Finset.mem_filter, Finset.mem_univ, true_and, hi]
      omega
    by_cases hir : i = rLast
    · subst hir
      have hlo : lo rLast ∈ leadSet n := by
        simp only [leadSet, Finset.mem_filter, Finset.mem_univ, true_and, lo, rLast]
        omega
      simp [mixMatrix, rk1Matrix, cauchyLike, rLast, evalLead, hlo, hhi]
    · have hval : i.val ≠ n - 1 := fun hv => hir (Fin.ext hv)
      have hlo : lo i ∉ leadSet n := by
        simp only [leadSet, Finset.mem_filter, Finset.mem_univ, true_and, lo]
        omega
      simp [mixMatrix, linMatrix, cauchyLike, hir, hval, evalLead, hlo, hhi]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      ∏ i : Fin n, evalLead n (mixMatrix t {rLast} i (π i)) =
        monomial (ind (leadSet n)) (∏ i : Fin n, cauchyLike t i (π i)) := by
    intro π
    simp_rw [hentry]
    rw [Finset.prod_mul_distrib, ← map_prod]
    have hX :
        (∏ i : Fin n, (if i = rLast then (X (lo rLast) : MvPolynomial (Fin (2 * n)) ℝ) * X (hi (π i))
            else X (hi (π i)))) =
          monomial (ind (leadSet n)) (1 : ℝ) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ rLast)]
      simp only [ite_true]
      have hrest :
          ∏ i ∈ (Finset.univ : Finset (Fin n)).erase rLast,
            (if i = rLast then (X (lo rLast) : MvPolynomial (Fin (2 * n)) ℝ) * X (hi (π i))
              else X (hi (π i))) =
            ∏ i ∈ (Finset.univ : Finset (Fin n)).erase rLast, X (hi (π i)) :=
        Finset.prod_congr rfl fun i hi' => by simp [(Finset.mem_erase.mp hi').1]
      rw [hrest, mul_assoc, Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
        (fun i => (X (hi (π i)) : MvPolynomial (Fin (2 * n)) ℝ)) (Finset.mem_univ rLast)]
      have hperm :
          (∏ i : Fin n, (X (hi (π i)) : MvPolynomial (Fin (2 * n)) ℝ)) =
            ∏ j : Fin n, X (hi j) :=
        Equiv.prod_comp π (fun j => (X (hi j) : MvPolynomial (Fin (2 * n)) ℝ))
      rw [hperm, monomial_ind, leadSet_eq_insert hn, Finset.prod_insert (lo_last_not_mem_image_hi hn),
        Finset.prod_image (fun a _ b _ h => hi_injective h)]
    rw [hX, MvPolynomial.C_mul_monomial, mul_one]
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  change coeff (ind (leadSet n)) (Equiv.Perm.sign π • ∏ i : Fin n, evalLead n (mixMatrix t {rLast} i (π i))) =
    Equiv.Perm.sign π • ∏ i : Fin n, cauchyLike t i (π i)
  rw [hterm π]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · simp [hs, MvPolynomial.coeff_monomial]
  · simp [hs, MvPolynomial.coeff_monomial]

private lemma coeff_lead_varMatrix_det (hn : 1 ≤ n) (ht : Function.Injective t) :
    (varMatrix t).det.coeff (ind (leadSet n)) = (cauchyLike t).det := by
  rw [det_varMatrix_eq_empty_add_sum t ht, MvPolynomial.coeff_add, MvPolynomial.coeff_sum]
  have hempty : (mixMatrix t ∅).det.coeff (ind (leadSet n)) = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    rw [ind_sum, leadSet_card hn]
    exact (totalDegree_mixMatrix_empty_le t).trans_lt (Nat.lt_succ_self n)
  rw [hempty, zero_add]
  let rLast : Fin n := ⟨n - 1, by omega⟩
  rw [Finset.sum_eq_single rLast]
  · exact coeff_lead_mixMatrix_last t hn
  · intro r _ hne
    have hlt : r.val < n - 1 := by
      have : r.val ≠ n - 1 := fun hv => hne (Fin.ext hv)
      omega
    exact coeff_lead_mixMatrix_singleton_of_lt t r hlt
  · intro hmem
    exact absurd (Finset.mem_univ rLast) hmem

private lemma totalDegree_varMatrix_det_eq (hn : 1 ≤ n) (ht : Function.Injective t) :
    (varMatrix t).det.totalDegree = n + 1 := by
  apply le_antisymm (totalDegree_varMatrix_det_le t ht)
  have hne : (varMatrix t).det.coeff (ind (leadSet n)) ≠ 0 := by
    rw [coeff_lead_varMatrix_det t hn ht]
    exact cauchyLike_det_ne_zero t hn ht
  have hmem : ind (leadSet n) ∈ (varMatrix t).det.support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hle : (ind (leadSet n)).sum (fun _ k => k) ≤ (varMatrix t).det.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin (2 * n) →₀ ℕ => s.sum (fun _ k => k)) hmem
  rwa [ind_sum, leadSet_card hn] at hle

end Existence

section Uniqueness

variable {n : ℕ} (t : Fin (2 * n) → ℝ)

private def IsMultiaffine (p : MvPolynomial (Fin (2 * n)) ℝ) : Prop :=
  ∀ m ∈ p.support, ∀ i, m i ≤ 1

private def MinDegGe (d : ℕ) (p : MvPolynomial (Fin (2 * n)) ℝ) : Prop :=
  ∀ m ∈ p.support, d ≤ m.sum (fun _ k => k)

private lemma isMultiaffine_zero : IsMultiaffine (0 : MvPolynomial (Fin (2 * n)) ℝ) := by
  intro m hm
  simp at hm

private lemma isMultiaffine_add {p q : MvPolynomial (Fin (2 * n)) ℝ}
    (hp : IsMultiaffine p) (hq : IsMultiaffine q) : IsMultiaffine (p + q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

private lemma isMultiaffine_smul {p : MvPolynomial (Fin (2 * n)) ℝ} (c : ℝ)
    (hp : IsMultiaffine p) : IsMultiaffine (c • p) := by
  intro m hm
  exact hp m (MvPolynomial.support_smul hm)

private lemma minDegGe_zero (d : ℕ) : MinDegGe d (0 : MvPolynomial (Fin (2 * n)) ℝ) := by
  intro m hm
  simp at hm

private lemma minDegGe_add {d : ℕ} {p q : MvPolynomial (Fin (2 * n)) ℝ}
    (hp : MinDegGe d p) (hq : MinDegGe d q) : MinDegGe d (p + q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

private lemma minDegGe_smul {d : ℕ} {p : MvPolynomial (Fin (2 * n)) ℝ} (c : ℝ)
    (hp : MinDegGe d p) : MinDegGe d (c • p) := by
  intro m hm
  exact hp m (MvPolynomial.support_smul hm)

private lemma eq_ind_of_multiaffine {m : Fin (2 * n) →₀ ℕ} (hm : ∀ i, m i ≤ 1) :
    m = ind m.support := by
  ext i
  rw [ind_apply]
  by_cases hi : i ∈ m.support
  · rw [if_pos hi]
    have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle := hm i
    omega
  · rw [if_neg hi]
    exact Finsupp.notMem_support_iff.mp hi

private lemma eq_sum_ind_of_multiaffine {p : MvPolynomial (Fin (2 * n)) ℝ}
    (hp : IsMultiaffine p) :
    p = ∑ S : Finset (Fin (2 * n)), C (p.coeff (ind S)) * ∏ i ∈ S, X i := by
  ext m
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ S : Finset (Fin (2 * n)),
      (C (p.coeff (ind S)) * ∏ i ∈ S, (X i : MvPolynomial (Fin (2 * n)) ℝ)).coeff m =
        if ind S = m then p.coeff (ind S) else 0 := by
    intro S
    rw [← monomial_ind, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  by_cases hma : ∀ i, m i ≤ 1
  · have hm : m = ind m.support := eq_ind_of_multiaffine hma
    rw [Finset.sum_eq_single m.support]
    · rw [if_pos hm.symm, ← hm]
    · intro S _ hne
      rw [if_neg]
      intro heq
      exact hne (ind_injective (heq.trans hm))
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hm0 : p.coeff m = 0 := by
      by_contra hne
      exact hma (hp m (MvPolynomial.mem_support_iff.mpr hne))
    rw [hm0, Finset.sum_eq_zero]
    intro S _
    rw [if_neg]
    intro heq
    apply hma
    intro i
    rw [← heq, ind_apply]
    split_ifs <;> omega

private noncomputable def revEval (y : Fin (2 * n) → ℝ)
    (p : MvPolynomial (Fin (2 * n)) ℝ) : ℝ :=
  ∑ S : Finset (Fin (2 * n)), p.coeff (ind S) * ∏ i ∈ Sᶜ, y i

private lemma revEval_zero (y : Fin (2 * n) → ℝ) : revEval y 0 = 0 := by
  simp [revEval]

private lemma revEval_add (y : Fin (2 * n) → ℝ) (p q : MvPolynomial (Fin (2 * n)) ℝ) :
    revEval y (p + q) = revEval y p + revEval y q := by
  simp only [revEval, MvPolynomial.coeff_add, add_mul, Finset.sum_add_distrib]

private lemma revEval_smul (y : Fin (2 * n) → ℝ) (c : ℝ) (p : MvPolynomial (Fin (2 * n)) ℝ) :
    revEval y (c • p) = c * revEval y p := by
  simp only [revEval, MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private def qOf (σ : Equiv.Perm (Fin (2 * n))) : MvPolynomial (Fin (2 * n)) ℝ :=
  ∏ k : Fin n, (X (σ ⟨2 * k.val, by omega⟩) - X (σ ⟨2 * k.val + 1, by omega⟩))

private def pOf (σ : Equiv.Perm (Fin (2 * n))) : MvPolynomial (Fin (2 * n)) ℝ :=
  ∏ k : Fin n, fPoly t (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)

private lemma pOf_props (σ : Equiv.Perm (Fin (2 * n))) :
    IsMultiaffine (pOf t σ) ∧ MinDegGe n (pOf t σ) := by
  have hsub : ∀ I : Finset (Fin n),
      ∀ m ∈ (∏ k ∈ I, fPoly t (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)).support,
        (∀ i, m i ≤ 1) ∧
        (∀ i ∈ m.support, ∃ k ∈ I,
          i = σ ⟨2 * k.val, by omega⟩ ∨ i = σ ⟨2 * k.val + 1, by omega⟩) ∧
        I.card ≤ m.sum (fun _ v => v) := by
    intro I
    classical
    induction I using Finset.induction_on with
    | empty =>
      intro m hm
      rw [Finset.prod_empty] at hm
      have hm0 : m = 0 := by
        by_contra hne
        have hcoeff := MvPolynomial.mem_support_iff.mp hm
        simp [MvPolynomial.coeff_one, Ne.symm hne] at hcoeff
      subst hm0
      exact ⟨fun _ => by simp, fun _ hi => by simp at hi, by simp⟩
    | @insert k I hk ih =>
      intro m hm
      rw [Finset.prod_insert hk] at hm
      obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      obtain ⟨hma2, hsupp2, hdeg2⟩ := ih m2 hm2
      let a : Fin (2 * n) := σ ⟨2 * k.val, by omega⟩
      let b : Fin (2 * n) := σ ⟨2 * k.val + 1, by omega⟩
      have hab : a ≠ b := by
        intro h
        have := σ.injective h
        have := congrArg Fin.val this
        dsimp at this
        omega
      have ha2 : m2 a = 0 := by
        by_contra hne
        obtain ⟨k', hk', hchoice⟩ := hsupp2 a (Finsupp.mem_support_iff.mpr hne)
        rcases hchoice with h | h
        · have := congrArg Fin.val (σ.injective h)
          dsimp at this
          exact hk (by convert hk'; ext; omega)
        · have := congrArg Fin.val (σ.injective h)
          dsimp at this
          omega
      have hb2 : m2 b = 0 := by
        by_contra hne
        obtain ⟨k', hk', hchoice⟩ := hsupp2 b (Finsupp.mem_support_iff.mpr hne)
        rcases hchoice with h | h
        · have := congrArg Fin.val (σ.injective h)
          dsimp at this
          omega
        · have := congrArg Fin.val (σ.injective h)
          dsimp at this
          exact hk (by convert hk'; ext; omega)
      -- Support of fPoly t a b is contained in {single a 1 + single b 1, single a 1, single b 1}
      have hf_cases : m1 = Finsupp.single a 1 + Finsupp.single b 1 ∨
          m1 = Finsupp.single a 1 ∨ m1 = Finsupp.single b 1 := by
        have hf_eq : fPoly t a b =
            monomial (Finsupp.single a 1 + Finsupp.single b 1) (t a - t b) +
            monomial (Finsupp.single a 1) 1 +
            monomial (Finsupp.single b 1) (-1) := by
          simp only [fPoly, X, sub_eq_add_neg]
          rw [MvPolynomial.C_mul_monomial, mul_one, monomial_mul, mul_one, ← map_neg]
        rw [hf_eq] at hm1
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm1) with h12 | h3
        · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
          · left
            exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
          · right; left
            exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)
        · right; right
          exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h3)
      have hdeg1 : 1 ≤ m1.sum (fun _ v => v) := by
        rcases hf_cases with rfl | rfl | rfl
        · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
          omega
        · rw [Finsupp.sum_single_index rfl]
        · rw [Finsupp.sum_single_index rfl]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rcases hf_cases with rfl | rfl | rfl
        · simp only [Finsupp.add_apply, Finsupp.single_apply]
          by_cases hia : a = i
          · subst hia; simp [hab.symm, ha2]
          · by_cases hib : b = i
            · subst hib; simp [hab, hb2]
            · simp [hia, hib, hma2 i]
        · simp only [Finsupp.add_apply, Finsupp.single_apply]
          by_cases hia : a = i
          · subst hia; simp [ha2]
          · simp [hia, hma2 i]
        · simp only [Finsupp.add_apply, Finsupp.single_apply]
          by_cases hib : b = i
          · subst hib; simp [hb2]
          · simp [hib, hma2 i]
      · intro i hi
        rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi1 | hi2
        · refine ⟨k, Finset.mem_insert_self k I, ?_⟩
          rcases hf_cases with rfl | rfl | rfl
          · rcases Finset.mem_union.mp (Finsupp.support_add hi1) with hia | hib
            · left; exact Finset.mem_singleton.mp (Finsupp.support_single_subset hia)
            · right; exact Finset.mem_singleton.mp (Finsupp.support_single_subset hib)
          · left; exact Finset.mem_singleton.mp (Finsupp.support_single_subset hi1)
          · right; exact Finset.mem_singleton.mp (Finsupp.support_single_subset hi1)
        · obtain ⟨k', hk', hch⟩ := hsupp2 i hi2
          exact ⟨k', Finset.mem_insert_of_mem hk', hch⟩
      · rw [Finset.card_insert_of_notMem hk,
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        omega
  exact ⟨fun m hm => (hsub Finset.univ m hm).1,
    fun m hm => by simpa using (hsub Finset.univ m hm).2.2⟩

private lemma prod_fin_two_mul (g : Fin (2 * n) → ℝ) :
    ∏ i : Fin (2 * n), g i =
      ∏ k : Fin n, (g ⟨2 * k.val, by omega⟩ * g ⟨2 * k.val + 1, by omega⟩) := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
      left_inv := fun ⟨a, b⟩ => by
        ext <;> dsimp <;> omega
      right_inv := fun i => by
        ext; dsimp; omega }
  rw [← Equiv.prod_comp e g, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fin.prod_univ_two]
  rfl

private lemma revEval_pOf_of_ne_zero (σ : Equiv.Perm (Fin (2 * n)))
    (y : Fin (2 * n) → ℝ) (hy : ∀ i, y i ≠ 0) :
    revEval y (pOf t σ) = eval (fun i => t i - y i) (qOf σ) := by
  have hma : IsMultiaffine (pOf t σ) := (pOf_props t σ).1
  have h1 : revEval y (pOf t σ) = (∏ i : Fin (2 * n), y i) * eval (fun i => (y i)⁻¹) (pOf t σ) := by
    conv_rhs => rw [eq_sum_ind_of_multiaffine hma]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_mul, eval_C, eval_prod_X]
    have hsplit : (∏ i : Fin (2 * n), y i) = (∏ i ∈ Sᶜ, y i) * (∏ i ∈ S, y i) :=
      (Finset.prod_mul_prod_compl S y).symm.trans (mul_comm _ _)
    rw [hsplit]
    have hcancel : (∏ i ∈ S, y i) * (∏ i ∈ S, (y i)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hy i)
    calc
      (pOf t σ).coeff (ind S) * ∏ i ∈ Sᶜ, y i
          = (pOf t σ).coeff (ind S) * ((∏ i ∈ Sᶜ, y i) * ((∏ i ∈ S, y i) * (∏ i ∈ S, (y i)⁻¹))) := by
            rw [hcancel, mul_one]
      _ = (∏ i ∈ Sᶜ, y i) * (∏ i ∈ S, y i) * ((pOf t σ).coeff (ind S) * ∏ i ∈ S, (y i)⁻¹) := by
            ring
  rw [h1, pOf, qOf, map_prod, map_prod]
  rw [← Equiv.prod_comp σ y, prod_fin_two_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  set a := σ ⟨2 * k.val, by omega⟩
  set b := σ ⟨2 * k.val + 1, by omega⟩
  simp only [fPoly, map_sub, map_add, map_mul, eval_C, eval_X]
  have ha : y a ≠ 0 := hy a
  have hb : y b ≠ 0 := hy b
  field_simp [ha, hb]
  ring

private lemma revEval_pOf (σ : Equiv.Perm (Fin (2 * n))) (y : Fin (2 * n) → ℝ) :
    revEval y (pOf t σ) = eval (fun i => t i - y i) (qOf σ) := by
  let y_eps : ℝ → Fin (2 * n) → ℝ := fun ε i => if y i = 0 then ε else y i
  have hlim : Filter.Tendsto (fun ε : ℝ => y_eps ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds y) := by
    rw [tendsto_pi_nhds]
    intro i
    by_cases hi : y i = 0
    · simp only [y_eps, hi, ite_true]
      exact tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    · simp only [y_eps, hi, ite_false]
      exact tendsto_const_nhds
  have hcont1 : Continuous (fun z : Fin (2 * n) → ℝ => revEval z (pOf t σ)) := by
    unfold revEval
    fun_prop
  have hcont2 : Continuous (fun z : Fin (2 * n) → ℝ => eval (fun i => t i - z i) (qOf σ)) := by
    unfold qOf
    simp only [map_prod, map_sub, eval_X]
    fun_prop
  have ht1 : Filter.Tendsto (fun ε => revEval (y_eps ε) (pOf t σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (revEval y (pOf t σ))) :=
    (hcont1.tendsto y).comp hlim
  have ht2 : Filter.Tendsto (fun ε => eval (fun i => t i - y_eps ε i) (qOf σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (eval (fun i => t i - y i) (qOf σ))) :=
    (hcont2.tendsto y).comp hlim
  have heq : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε => revEval (y_eps ε) (pOf t σ))
      (fun ε => eval (fun i => t i - y_eps ε i) (qOf σ)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply revEval_pOf_of_ne_zero
    intro i
    by_cases hi : y i = 0
    · simp only [y_eps, hi, ite_true]
      exact ne_of_gt hε
    · simp only [y_eps, hi, ite_false]
      exact hi
  exact tendsto_nhds_unique ht1 (ht2.congr' heq.symm)

private lemma coeff_pOf_eq_eval_qOf (σ : Equiv.Perm (Fin (2 * n)))
    (U : Finset (Fin (2 * n))) (hU : U.card = n) :
    (pOf t σ).coeff (ind U) = eval (fun i => if i ∈ U then 1 else 0) (qOf σ) := by
  have hma := (pOf_props t σ).1
  have hmd := (pOf_props t σ).2
  let x : Fin (2 * n) → ℝ := fun i => if i ∈ U then 1 else 0
  have hLHS : Filter.Tendsto
      (fun ε : ℝ => ε⁻¹ ^ n * eval (fun i => ε * x i) (pOf t σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((pOf t σ).coeff (ind U))) := by
    have heq : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun ε : ℝ => ε⁻¹ ^ n * eval (fun i => ε * x i) (pOf t σ))
        (fun ε : ℝ => ∑ S : Finset (Fin (2 * n)),
          if n ≤ S.card then (pOf t σ).coeff (ind S) * ε ^ (S.card - n) * ∏ i ∈ S, x i else 0) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := ne_of_gt hε
      conv_lhs => rw [eq_sum_ind_of_multiaffine hma]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [map_mul, eval_C, eval_prod_X, Finset.prod_mul_distrib, Finset.prod_const]
      by_cases hSc : n ≤ S.card
      · rw [if_pos hSc]
        have hpow : ε⁻¹ ^ n * ε ^ S.card = ε ^ (S.card - n) := by
          conv_lhs => rw [← Nat.add_sub_of_le hSc, pow_add]
          calc
            ε⁻¹ ^ n * (ε ^ n * ε ^ (S.card - n)) = (ε⁻¹ * ε) ^ n * ε ^ (S.card - n) := by
              rw [← mul_assoc, ← mul_pow]
            _ = ε ^ (S.card - n) := by rw [inv_mul_cancel₀ hε0, one_pow, one_mul]
        calc
          ε⁻¹ ^ n * ((pOf t σ).coeff (ind S) * (ε ^ S.card * ∏ i ∈ S, x i))
              = (pOf t σ).coeff (ind S) * (ε⁻¹ ^ n * ε ^ S.card) * ∏ i ∈ S, x i := by ring
          _ = (pOf t σ).coeff (ind S) * ε ^ (S.card - n) * ∏ i ∈ S, x i := by rw [hpow]
      · rw [if_neg hSc]
        have hzero : (pOf t σ).coeff (ind S) = 0 := by
          by_contra hne
          have hge := hmd (ind S) (MvPolynomial.mem_support_iff.mpr hne)
          rw [ind_sum] at hge
          exact hSc hge
        simp [hzero]
    refine Filter.Tendsto.congr' heq.symm ?_
    have htarget : (pOf t σ).coeff (ind U) =
        ∑ S : Finset (Fin (2 * n)),
          if n ≤ S.card then
            (pOf t σ).coeff (ind S) * (if S.card = n then (1 : ℝ) else 0) * ∏ i ∈ S, x i
          else 0 := by
      rw [Finset.sum_eq_single U]
      · simp only [hU, le_refl, ite_true, mul_one]
        have hprod1 : ∏ i ∈ U, x i = 1 :=
          Finset.prod_eq_one fun i hi => by simp [x, hi]
        rw [hprod1, mul_one]
      · intro S _ hSU
        by_cases hSc : n ≤ S.card
        · rw [if_pos hSc]
          by_cases hEq : S.card = n
          · rw [if_pos hEq, mul_one]
            have hnot : ¬ S ⊆ U := fun hsub =>
              hSU (Finset.eq_of_subset_of_card_le hsub (by omega))
            obtain ⟨i, hiS, hiU⟩ := Finset.not_subset.mp hnot
            rw [Finset.prod_eq_zero hiS (by simp [x, hiU]), mul_zero]
          · simp [hEq]
        · rw [if_neg hSc]
      · intro h
        exact absurd (Finset.mem_univ U) h
    rw [htarget]
    refine tendsto_finsetSum _ fun S _ => ?_
    by_cases hSc : n ≤ S.card
    · simp only [hSc, ite_true]
      by_cases hEq : S.card = n
      · simp only [hEq, Nat.sub_self, pow_zero, ite_true]
        exact tendsto_const_nhds
      · simp only [hEq, ite_false, mul_zero, zero_mul]
        have hpos : 0 < S.card - n := by omega
        have hpow : Filter.Tendsto (fun ε : ℝ => ε ^ (S.card - n))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have := (continuous_pow (S.card - n)).tendsto (0 : ℝ)
          rw [zero_pow (Nat.ne_of_gt hpos)] at this
          exact tendsto_nhdsWithin_of_tendsto_nhds this
        simpa using (tendsto_const_nhds.mul hpow).mul tendsto_const_nhds
    · simp only [hSc, ite_false]
      exact tendsto_const_nhds
  have hRHS : Filter.Tendsto
      (fun ε : ℝ => ε⁻¹ ^ n * eval (fun i => ε * x i) (pOf t σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (eval x (qOf σ))) := by
    have heq : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun ε : ℝ => ε⁻¹ ^ n * eval (fun i => ε * x i) (pOf t σ))
        (fun ε : ℝ => ∏ k : Fin n,
          (ε * (t (σ ⟨2 * k.val, by omega⟩) - t (σ ⟨2 * k.val + 1, by omega⟩)) *
            x (σ ⟨2 * k.val, by omega⟩) * x (σ ⟨2 * k.val + 1, by omega⟩) +
            (x (σ ⟨2 * k.val, by omega⟩) - x (σ ⟨2 * k.val + 1, by omega⟩)))) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := ne_of_gt hε
      rw [pOf, map_prod]
      have hinv : ε⁻¹ ^ n = ∏ _k : Fin n, ε⁻¹ := by simp
      rw [hinv, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [fPoly, map_sub, map_add, map_mul, eval_C, eval_X]
      field_simp [hε0]
      ring
    refine Filter.Tendsto.congr' heq.symm ?_
    rw [qOf, map_prod]
    refine tendsto_finsetProd _ fun k _ => ?_
    simp only [map_sub, eval_X]
    have h0 : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    have hmul : Filter.Tendsto
        (fun ε : ℝ => ε * (t (σ ⟨2 * k.val, by omega⟩) - t (σ ⟨2 * k.val + 1, by omega⟩)) *
          x (σ ⟨2 * k.val, by omega⟩) * x (σ ⟨2 * k.val + 1, by omega⟩) +
          (x (σ ⟨2 * k.val, by omega⟩) - x (σ ⟨2 * k.val + 1, by omega⟩)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (0 * (t (σ ⟨2 * k.val, by omega⟩) - t (σ ⟨2 * k.val + 1, by omega⟩)) *
          x (σ ⟨2 * k.val, by omega⟩) * x (σ ⟨2 * k.val + 1, by omega⟩) +
          (x (σ ⟨2 * k.val, by omega⟩) - x (σ ⟨2 * k.val + 1, by omega⟩)))) := by
      exact (((h0.mul tendsto_const_nhds).mul tendsto_const_nhds).mul tendsto_const_nhds).add
        tendsto_const_nhds
    simpa using hmul
  exact tendsto_nhds_unique hLHS hRHS

private lemma exists_same_in_U_of_not_cross (σ : Equiv.Perm (Fin (2 * n)))
    (U : Finset (Fin (2 * n))) (hU : U.card = n)
    (hnot : ¬ ∀ k : Fin n,
      (σ ⟨2 * k.val, by omega⟩ ∈ U ∧ σ ⟨2 * k.val + 1, by omega⟩ ∉ U) ∨
      (σ ⟨2 * k.val, by omega⟩ ∉ U ∧ σ ⟨2 * k.val + 1, by omega⟩ ∈ U)) :
    ∃ k : Fin n, σ ⟨2 * k.val, by omega⟩ ∈ U ∧ σ ⟨2 * k.val + 1, by omega⟩ ∈ U := by
  let a : Fin n → Fin (2 * n) := fun k => σ ⟨2 * k.val, by omega⟩
  let b : Fin n → Fin (2 * n) := fun k => σ ⟨2 * k.val + 1, by omega⟩
  by_contra hall
  push Not at hall
  have hsum_eq : ∑ k : Fin n, ((if a k ∈ U then 1 else 0) + (if b k ∈ U then 1 else 0)) = n := by
    let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
      { toFun := fun p => σ ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun i => (⟨(σ.symm i).val / 2, by omega⟩, ⟨(σ.symm i).val % 2, by omega⟩)
        left_inv := fun ⟨k, j⟩ => by
          simp only [Equiv.symm_apply_apply]
          ext <;> dsimp <;> omega
        right_inv := fun i => by
          have : (⟨2 * ((σ.symm i).val / 2) + (σ.symm i).val % 2, by omega⟩ : Fin (2 * n)) =
              σ.symm i := by ext; dsimp; omega
          simp [this] }
    calc
      ∑ k : Fin n, ((if a k ∈ U then (1 : ℕ) else 0) + (if b k ∈ U then 1 else 0))
          = ∑ p : Fin n × Fin 2, (if e p ∈ U then (1 : ℕ) else 0) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Fin.sum_univ_two]
            rfl
      _ = ∑ i : Fin (2 * n), (if i ∈ U then (1 : ℕ) else 0) :=
            Equiv.sum_comp e (fun i => if i ∈ U then (1 : ℕ) else 0)
      _ = n := by simp [hU]
  have hle1 : ∀ k : Fin n, (if a k ∈ U then (1 : ℕ) else 0) + (if b k ∈ U then 1 else 0) ≤ 1 := by
    intro k
    by_cases ha : a k ∈ U
    · have hb : b k ∉ U := hall k ha
      simp [ha, hb]
    · by_cases hb : b k ∈ U <;> simp [ha, hb]
  have heq1 : ∀ k : Fin n, (if a k ∈ U then (1 : ℕ) else 0) + (if b k ∈ U then 1 else 0) = 1 := by
    intro k
    by_contra hne
    have hlt : (if a k ∈ U then (1 : ℕ) else 0) + (if b k ∈ U then 1 else 0) < 1 :=
      lt_of_le_of_ne (hle1 k) hne
    have hsum_lt :
        ∑ j : Fin n, ((if a j ∈ U then (1 : ℕ) else 0) + (if b j ∈ U then 1 else 0)) <
          ∑ _j : Fin n, 1 :=
      Finset.sum_lt_sum (fun j _ => hle1 j) ⟨k, Finset.mem_univ k, hlt⟩
    simp [hsum_eq] at hsum_lt
  apply hnot
  intro k
  have hk1 := heq1 k
  by_cases ha : a k ∈ U
  · left
    refine ⟨ha, ?_⟩
    intro hb
    simp only [a, b, ha, hb, ite_true] at hk1
    omega
  · right
    refine ⟨ha, ?_⟩
    by_contra hb
    simp only [a, b, ha, hb, ite_false] at hk1
    omega

private lemma eval_qOf_const_on_U (σ : Equiv.Perm (Fin (2 * n)))
    (U : Finset (Fin (2 * n))) (c : Fin (2 * n)) (hU : U.card = n) :
    eval (fun i => if i ∈ U then t c else t i) (qOf σ) =
      eval (fun i => if i ∈ U then 1 else 0) (qOf σ) * ∏ j ∈ Uᶜ, (t c - t j) := by
  let a : Fin n → Fin (2 * n) := fun k => σ ⟨2 * k.val, by omega⟩
  let b : Fin n → Fin (2 * n) := fun k => σ ⟨2 * k.val + 1, by omega⟩
  let u : Fin (2 * n) → ℝ := fun i => if i ∈ U then t c else t i
  let v : Fin (2 * n) → ℝ := fun i => if i ∈ U then 1 else 0
  by_cases hcross : ∀ k : Fin n, (a k ∈ U ∧ b k ∉ U) ∨ (a k ∉ U ∧ b k ∈ U)
  · let outIdx : Fin n → Fin (2 * n) := fun k => if a k ∈ U then b k else a k
    have hout_mem : ∀ k : Fin n, outIdx k ∈ Uᶜ := by
      intro k
      rcases hcross k with ⟨ha, hb⟩ | ⟨ha, _⟩
      · simp [outIdx, ha, hb]
      · simp [outIdx, ha]
    have hout_inj : Function.Injective outIdx := by
      intro k1 k2 heq
      have hval : ∀ k, (outIdx k = a k ∨ outIdx k = b k) := fun k => by
        by_cases ha : a k ∈ U <;> simp [outIdx, ha]
      rcases hval k1 with h1 | h1 <;> rcases hval k2 with h2 | h2
      · have := congrArg Fin.val (σ.injective (h1.symm.trans (heq.trans h2)))
        dsimp at this; ext; omega
      · have := congrArg Fin.val (σ.injective (h1.symm.trans (heq.trans h2)))
        dsimp at this; omega
      · have := congrArg Fin.val (σ.injective (h1.symm.trans (heq.trans h2)))
        dsimp at this; omega
      · have := congrArg Fin.val (σ.injective (h1.symm.trans (heq.trans h2)))
        dsimp at this; ext; omega
    have him : Finset.univ.image outIdx = Uᶜ := by
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
        exact hout_mem k
      · rw [Finset.card_image_of_injective _ hout_inj, Finset.card_fin,
          Finset.card_compl, Fintype.card_fin, hU]
        omega
    rw [← him, Finset.prod_image (fun k1 _ k2 _ h => hout_inj h)]
    simp only [qOf, map_prod, map_sub, eval_X, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rcases hcross k with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [outIdx, a, b, ha, hb, ite_true, ite_false]
      ring
    · simp only [outIdx, a, b, ha, hb, ite_true, ite_false]
      ring
  · obtain ⟨k, ha, hb⟩ := exists_same_in_U_of_not_cross σ U hU hcross
    have hL : eval u (qOf σ) = 0 := by
      rw [qOf, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp [u, ha, hb]
    have hR : eval v (qOf σ) = 0 := by
      rw [qOf, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp [v, ha, hb]
    rw [hL, hR, zero_mul]

private def GoodSpan (h : MvPolynomial (Fin (2 * n)) ℝ) : Prop :=
  ∃ Q : MvPolynomial (Fin (2 * n)) ℝ,
    (∀ y : Fin (2 * n) → ℝ, revEval y h = eval (fun i => t i - y i) Q) ∧
    (∀ U : Finset (Fin (2 * n)), U.card = n →
      h.coeff (ind U) = eval (fun i => if i ∈ U then 1 else 0) Q) ∧
    (∀ (U : Finset (Fin (2 * n))) (c : Fin (2 * n)), U.card = n →
      eval (fun i => if i ∈ U then t c else t i) Q =
        eval (fun i => if i ∈ U then 1 else 0) Q * ∏ j ∈ Uᶜ, (t c - t j)) ∧
    IsMultiaffine h ∧ MinDegGe n h

private lemma goodSpan_of_mem_span {h : MvPolynomial (Fin (2 * n)) ℝ}
    (hh : h ∈ Submodule.span ℝ (matchSet t)) : GoodSpan t h := by
  induction hh using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨σ, rfl⟩ := hp
    refine ⟨qOf σ, revEval_pOf t σ, coeff_pOf_eq_eval_qOf t σ,
      fun U c hU => eval_qOf_const_on_U t σ U c hU, (pOf_props t σ).1, (pOf_props t σ).2⟩
  | zero =>
    refine ⟨0, fun y => by simp [revEval_zero], fun U _ => by simp,
      fun U c _ => by simp, isMultiaffine_zero, minDegGe_zero n⟩
  | add x y _ _ hx hy =>
    obtain ⟨Qx, hrx, hcx, hux, hmax, hmdx⟩ := hx
    obtain ⟨Qy, hry, hcy, huy, hmay, hmdy⟩ := hy
    refine ⟨Qx + Qy,
      fun z => by rw [revEval_add, map_add, hrx, hry],
      fun U hU => by rw [MvPolynomial.coeff_add, map_add, hcx U hU, hcy U hU],
      fun U c hU => by rw [map_add, map_add, add_mul, hux U c hU, huy U c hU],
      isMultiaffine_add hmax hmay, minDegGe_add hmdx hmdy⟩
  | smul a x _ hx =>
    obtain ⟨Qx, hrx, hcx, hux, hmax, hmdx⟩ := hx
    refine ⟨a • Qx,
      fun z => by rw [revEval_smul, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, hrx],
      fun U hU => by
        rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_mul, eval_C,
          hcx U hU],
      fun U c hU => by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, map_mul, eval_C, mul_assoc, hux U c hU],
      isMultiaffine_smul a hmax, minDegGe_smul a hmdx⟩

private lemma zero_of_goodSpan_lead_zero (ht : Function.Injective t) (hn : 1 ≤ n)
    {h : MvPolynomial (Fin (2 * n)) ℝ}
    (hgood : GoodSpan t h) (hdeg : h.totalDegree ≤ n + 1)
    (hlead : h.coeff (ind (leadSet n)) = 0) : h = 0 := by
  obtain ⟨Q, hrev, hcoeffU, hevalU, hma, hmd⟩ := hgood
  -- Key identity: for any W of card n - 1 and c ∉ W,
  -- h.coeff (ind Wᶜ) = 0 ↔ eval (1_{insert c W}) Q = 0.
  have hlink : ∀ (W : Finset (Fin (2 * n))) (c : Fin (2 * n)),
      W.card = n - 1 → c ∉ W →
      (h.coeff (ind Wᶜ) = 0 ↔ eval (fun i => if i ∈ insert c W then 1 else 0) Q = 0) := by
    intro W c hW hc
    let y : Fin (2 * n) → ℝ := fun i => if i ∈ W then t i - t c else 0
    have hty : (fun i => t i - y i) = (fun i => if i ∈ insert c W then t c else t i) := by
      ext i
      by_cases hiW : i ∈ W
      · have hiI : i ∈ insert c W := Finset.mem_insert_of_mem hiW
        simp [y, hiW, hiI]
      · by_cases hic : i = c
        · subst hic
          simp [y, hiW]
        · have hiI : i ∉ insert c W := by simp [hic, hiW]
          simp [y, hiW, hiI]
    have hLHS : revEval y h = h.coeff (ind Wᶜ) * ∏ i ∈ W, (t i - t c) := by
      rw [revEval, Finset.sum_eq_single Wᶜ]
      · rw [compl_compl]
        congr 1
        refine Finset.prod_congr rfl fun i hi => by simp [y, hi]
      · intro S _ hSW
        by_cases hsub : Sᶜ ⊆ W
        · -- Then Sᶜ ⊂ W, so Sᶜ.card < n - 1, hence S.card > n + 1, so h.coeff (ind S) = 0!
          have hlt : Sᶜ.card < W.card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
            intro heq
            exact hSW (by rw [← compl_compl S, heq])
          have hgt : n + 1 < S.card := by
            have hcS : S.card + Sᶜ.card = 2 * n := by
              rw [Finset.card_add_card_compl, Fintype.card_fin]
            omega
          have hzero : h.coeff (ind S) = 0 := by
            apply coeff_eq_zero_of_totalDegree_lt
            rw [ind_sum]
            omega
          rw [hzero, zero_mul]
        · obtain ⟨i, hiSc, hiW⟩ := Finset.not_subset.mp hsub
          rw [Finset.prod_eq_zero hiSc (by simp [y, hiW]), mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ Wᶜ) hmem
    have hUcard : (insert c W).card = n := by
      rw [Finset.card_insert_of_notMem hc, hW]
      omega
    have heq : h.coeff (ind Wᶜ) * ∏ i ∈ W, (t i - t c) =
        eval (fun i => if i ∈ insert c W then 1 else 0) Q *
          ∏ j ∈ (insert c W)ᶜ, (t c - t j) := by
      rw [← hLHS, hrev y, hty, hevalU (insert c W) c hUcard]
    have hp1 : ∏ i ∈ W, (t i - t c) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi =>
        sub_ne_zero.mpr (ht.ne (fun h => hc (h ▸ hi)))
    have hp2 : ∏ j ∈ (insert c W)ᶜ, (t c - t j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => by
        have hj' : j ∉ insert c W := Finset.mem_compl.mp hj
        exact sub_ne_zero.mpr (ht.ne (fun h => hj' (h ▸ Finset.mem_insert_self c W)))
    constructor
    · intro h0
      rw [h0, zero_mul] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_right hp2
    · intro h0
      rw [h0, zero_mul] at heq
      exact (mul_eq_zero.mp heq).resolve_right hp1
  -- Base subset W0 = (leadSet n)ᶜ has card n - 1 and h.coeff (ind W0ᶜ) = h.coeff (ind (leadSet n)) = 0
  let W0 : Finset (Fin (2 * n)) := (leadSet n)ᶜ
  have hW0_card : W0.card = n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, leadSet_card hn]
    omega
  have hW0_zero : h.coeff (ind W0ᶜ) = 0 := by
    simpa [W0, compl_compl] using hlead
  -- By strong induction on (W \ W0).card, h.coeff (ind Wᶜ) = 0 for every W of card n - 1!
  have hallW : ∀ k : ℕ, ∀ W : Finset (Fin (2 * n)),
      W.card = n - 1 → (W \ W0).card = k → h.coeff (ind Wᶜ) = 0 := by
    intro k
    induction k with
    | zero =>
      intro W hW hdiff
      have hsub : W ⊆ W0 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
      have heq : W = W0 := Finset.eq_of_subset_of_card_le hsub (by omega)
      subst heq
      exact hW0_zero
    | succ k ih =>
      intro W hW hdiff
      have hne1 : (W \ W0).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hne1
      have haW : a ∈ W := (Finset.mem_sdiff.mp ha).1
      have haW0 : a ∉ W0 := (Finset.mem_sdiff.mp ha).2
      have hne2 : (W0 \ W).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have heq : W0 = W := Finset.eq_of_subset_of_card_le hemp (by omega)
        exact haW0 (heq ▸ haW)
      obtain ⟨b, hb⟩ := hne2
      have hbW0 : b ∈ W0 := (Finset.mem_sdiff.mp hb).1
      have hbW : b ∉ W := (Finset.mem_sdiff.mp hb).2
      have hab : a ≠ b := fun h => hbW (h ▸ haW)
      let W' : Finset (Fin (2 * n)) := insert b (W.erase a)
      have hb_not_er : b ∉ W.erase a := fun h => hbW (Finset.mem_of_mem_erase h)
      have ha_not_W' : a ∉ W' := by
        simp [W', hab]
      have hW'_card : W'.card = n - 1 := by
        have hWpos : 0 < W.card := Finset.card_pos.mpr ⟨a, haW⟩
        rw [Finset.card_insert_of_notMem hb_not_er, Finset.card_erase_of_mem haW]
        omega
      have hW'_diff : (W' \ W0).card = k := by
        have hsdiff : W' \ W0 = (W \ W0).erase a := by
          ext x
          simp only [W', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hxa, hxW⟩, hxW0⟩
            · exact absurd hbW0 hxW0
            · exact ⟨hxa, hxW, hxW0⟩
          · rintro ⟨hxa, hxW, hxW0⟩
            exact ⟨Or.inr ⟨hxa, hxW⟩, hxW0⟩
        rw [hsdiff, Finset.card_erase_of_mem ha, hdiff]
        omega
      have hW'_zero : h.coeff (ind W'ᶜ) = 0 := ih W' hW'_card hW'_diff
      have hinsert_eq : insert a W' = insert b W := by
        ext x
        simp only [W', Finset.mem_insert, Finset.mem_erase]
        by_cases hxa : x = a
        · subst hxa; simp [haW]
        · by_cases hxb : x = b
          · subst hxb; simp
          · simp [hxa, hxb]
      have hQ0 : eval (fun i => if i ∈ insert a W' then 1 else 0) Q = 0 :=
        (hlink W' a hW'_card ha_not_W').mp hW'_zero
      rw [hinsert_eq] at hQ0
      exact (hlink W b hW hbW).mpr hQ0
  -- Deduce h.coeff (ind S) = 0 for EVERY S : Finset (Fin (2 * n))!
  rw [eq_sum_ind_of_multiaffine hma]
  refine Finset.sum_eq_zero fun S _ => ?_
  have hS0 : h.coeff (ind S) = 0 := by
    by_cases hlt : S.card < n
    · by_contra hne
      have hge := hmd (ind S) (MvPolynomial.mem_support_iff.mpr hne)
      rw [ind_sum] at hge
      omega
    · by_cases hgt : n + 1 < S.card
      · apply coeff_eq_zero_of_totalDegree_lt
        rw [ind_sum]
        omega
      · by_cases hEq1 : S.card = n + 1
        · have hSc_card : Sᶜ.card = n - 1 := by
            rw [Finset.card_compl, Fintype.card_fin, hEq1]
            omega
          have := hallW (Sᶜ \ W0).card Sᶜ hSc_card rfl
          rwa [compl_compl] at this
        · have hEq0 : S.card = n := by omega
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨c, hcS⟩ := hSne
          let W := S.erase c
          have hW_card : W.card = n - 1 := by
            rw [Finset.card_erase_of_mem hcS, hEq0]
          have hcW : c ∉ W := Finset.notMem_erase c S
          have hW_zero : h.coeff (ind Wᶜ) = 0 := hallW (W \ W0).card W hW_card rfl
          have hQ0 : eval (fun i => if i ∈ insert c W then 1 else 0) Q = 0 :=
            (hlink W c hW_card hcW).mp hW_zero
          rw [Finset.insert_erase hcS] at hQ0
          rw [hcoeffU S hEq0, hQ0]
  rw [hS0, map_zero, zero_mul]

end Uniqueness

theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ t : Fin (2 * n) → ℝ, Function.Injective t →
      let f : Fin (2 * n) → Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ := fun i j =>
        C (t i - t j) * X i * X j + X i - X j;
      let A : Set (MvPolynomial (Fin (2 * n)) ℝ) :=
        {p | ∃ σ : Equiv.Perm (Fin (2 * n)),
          p = ∏ k : Fin n, f (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)};
      let lead : Fin (2 * n) →₀ ℕ :=
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) => n - 1 ≤ i.val), Finsupp.single i 1;
      ∃ g ∈ Submodule.span ℝ A, g.totalDegree = n + 1 ∧ g.coeff lead ≠ 0 ∧
        ∀ h ∈ Submodule.span ℝ A, h.totalDegree ≤ n + 1 → ∃ c : ℝ, h = c • g := by
  intro n hn t ht
  dsimp only
  let g := (varMatrix t).det
  have hg_mem : g ∈ Submodule.span ℝ (matchSet t) := varMatrix_det_mem_span t
  have hg_deg : g.totalDegree = n + 1 := totalDegree_varMatrix_det_eq t hn ht
  have hg_lead : g.coeff (ind (leadSet n)) ≠ 0 := by
    rw [coeff_lead_varMatrix_det t hn ht]
    exact cauchyLike_det_ne_zero t hn ht
  refine ⟨g, hg_mem, hg_deg, hg_lead, fun h hh hdeg => ?_⟩
  let c : ℝ := h.coeff (ind (leadSet n)) / g.coeff (ind (leadSet n))
  refine ⟨c, ?_⟩
  have hdiff_mem : h - c • g ∈ Submodule.span ℝ (matchSet t) :=
    Submodule.sub_mem _ hh (Submodule.smul_mem _ c hg_mem)
  have hdiff_deg : (h - c • g).totalDegree ≤ n + 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hdeg ?_)
    exact (MvPolynomial.totalDegree_smul_le c g).trans (le_of_eq hg_deg)
  have hdiff_lead : (h - c • g).coeff (ind (leadSet n)) = 0 := by
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, smul_eq_mul, c]
    rw [div_mul_cancel₀ _ hg_lead, sub_self]
  have hdiff0 : h - c • g = 0 :=
    zero_of_goodSpan_lead_zero t ht hn (goodSpan_of_mem_span t hdiff_mem) hdiff_deg hdiff_lead
  exact sub_eq_zero.mp hdiff0

end

end OMA.P_mo_481491

theorem OMA.solution : type_of% @OMA.S_mo_481491.main :=
  OMA.P_mo_481491.main

