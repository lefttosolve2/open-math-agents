import OMAStatements.S_mo_389678
import Mathlib

section
open MvPolynomial OMA.S_mo_389678

private noncomputable def fs {n : ℕ} (α : Fin n → ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm α
private noncomputable def mono {n : ℕ} (α : Fin n → ℕ) : MvPolynomial (Fin n) ℝ := ∏ i, X i ^ α i
private noncomputable def ffac {n : ℕ} (γ : Fin n →₀ ℕ) : ℝ := ∏ i, ((γ i).factorial : ℝ)
private noncomputable def pair {n : ℕ} (P h : MvPolynomial (Fin n) ℝ) : ℝ := ∑ γ ∈ h.support, ffac γ * coeff γ P * coeff γ h
private noncomputable def lin {n : ℕ} (v : Fin n → ℝ) : MvPolynomial (Fin n) ℝ := ∑ k, C (v k) * X k
private noncomputable def lap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (P : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, ∑ l, A i l • pderiv l (pderiv i P)
private noncomputable def kap (n d : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => kap n d j * (2 * ((d : ℝ) - j) * ((n : ℝ) + 2 * ((d : ℝ) - j) - 2))

variable {n : ℕ}

private lemma pair_sub (P h : MvPolynomial (Fin n) ℝ) (s : Finset (Fin n →₀ ℕ)) (hs : h.support ⊆ s) :
    pair P h = ∑ γ ∈ s, ffac γ * coeff γ P * coeff γ h :=
  Finset.sum_subset hs fun _ _ hγ => by rw [notMem_support_iff.mp hγ, mul_zero]

private lemma pair_mon (P : MvPolynomial (Fin n) ℝ) (γ : Fin n →₀ ℕ) (c : ℝ) :
    pair P (monomial γ c) = ffac γ * coeff γ P * c := by
  classical rw [pair_sub P _ {γ} support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

private lemma pair_add_r (P h1 h2 : MvPolynomial (Fin n) ℝ) : pair P (h1 + h2) = pair P h1 + pair P h2 := by
  classical
  rw [pair_sub P _ (h1.support ∪ h2.support) support_add, pair_sub P h1 _ Finset.subset_union_left,
    pair_sub P h2 _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [coeff_add]; ring

private lemma pair_smul_r (P h : MvPolynomial (Fin n) ℝ) (c : ℝ) : pair P (c • h) = c * pair P h := by
  rw [pair_sub P (c • h) h.support support_smul, pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [coeff_smul, smul_eq_mul]; ring

private lemma pair_C_r (P h : MvPolynomial (Fin n) ℝ) (c : ℝ) : pair P (C c * h) = c * pair P h := by
  rw [C_mul', pair_smul_r]

private lemma pair_sum_r {ι : Type} (s : Finset ι) (P : MvPolynomial (Fin n) ℝ) (f : ι → MvPolynomial (Fin n) ℝ) :
    pair P (∑ i ∈ s, f i) = ∑ i ∈ s, pair P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pair_add_r, ih]

private lemma pair_smul_l (P h : MvPolynomial (Fin n) ℝ) (c : ℝ) : pair (c • P) h = c * pair P h := by
  rw [pair, pair, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [coeff_smul, smul_eq_mul]; ring

private lemma pair_sum_l {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ) (h : MvPolynomial (Fin n) ℝ) :
    pair (∑ i ∈ s, f i) h = ∑ i ∈ s, pair (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, pair, pair, pair, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [coeff_add]; ring

private lemma mono_eq_mon (α : Fin n → ℕ) : mono α = monomial (fs α) (1 : ℝ) := by
  rw [monic_monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl

private lemma mono_add (α β : Fin n → ℕ) : mono (fun i => α i + β i) = mono α * mono β := by
  rw [mono, mono, mono, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => pow_add _ _ _

private lemma pair_X (P h : MvPolynomial (Fin n) ℝ) (i : Fin n) : pair P (X i * h) = pair (pderiv i P) h := by
  classical
  induction h using MvPolynomial.induction_on' with
  | monomial δ c =>
    have hf : ffac (δ + Finsupp.single i 1) = ffac δ * ((δ i : ℝ) + 1) := by
      unfold ffac
      have hk : ∀ j : Fin n, (((δ + Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : ℝ) =
          ((δ j).factorial : ℝ) * (if j = i then (δ i : ℝ) + 1 else 1) := fun j => by
        by_cases hj : j = i
        · subst hj; rw [if_pos rfl, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]; push_cast; ring
        · rw [if_neg hj, Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_zero, mul_one]
      rw [Finset.prod_congr rfl (fun j _ => hk j), Finset.prod_mul_distrib,
        Finset.prod_ite_eq' Finset.univ i (fun _ => (δ i : ℝ) + 1), if_pos (Finset.mem_univ i)]
    rw [X, monomial_mul, one_mul, add_comm, pair_mon, pair_mon, coeff_pderiv, hf]; ring
  | add p q hp hq => rw [mul_add, pair_add_r, pair_add_r, hp, hq]

private lemma pair_multiPDeriv (α : Fin n → ℕ) (P h : MvPolynomial (Fin n) ℝ) :
    pair (multiPDeriv α P) h = pair P (mono α * h) := by
  have hiter (i : Fin n) (m : ℕ) : ∀ P h, pair ((pderiv i)^[m] P) h = pair P (X i ^ m * h) := by
    induction m with
    | zero => intro P h; simp
    | succ m ih => intro P h; rw [Function.iterate_succ_apply, ih, pow_succ', mul_assoc, pair_X]
  have hfold (L : List (Fin n)) : ∀ P, pair (L.foldl (fun Q i => (pderiv i)^[α i] Q) P) h =
      pair P ((L.map fun i => (X i : MvPolynomial (Fin n) ℝ) ^ α i).prod * h) := by
    induction L with
    | nil => intro P; simp
    | cons a L ih => intro P; rw [List.foldl_cons, ih, hiter, List.map_cons, List.prod_cons, mul_assoc]
  unfold multiPDeriv mono; rw [hfold, ← Fin.prod_univ_def]

private lemma hankelCoeff_eq (A : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) (γ : Fin n → ℕ) :
    hankelCoeff A d γ = pair ((quadForm A⁻¹) ^ d) (mono γ) := by
  have h1 : ∀ P : MvPolynomial (Fin n) ℝ, pair P 1 = constantCoeff P := fun P => by
    rw [← C_1, C_apply, pair_mon, show ffac (0 : Fin n →₀ ℕ) = 1 by simp [ffac], constantCoeff_eq, one_mul, mul_one]
  rw [hankelCoeff, ← h1, pair_multiPDeriv, mul_one]

private lemma pair_qpow (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (P h : MvPolynomial (Fin n) ℝ) :
    pair P (quadForm A ^ j * h) = pair ((lap A)^[j] P) h := by
  have h1 : ∀ P h, pair P (quadForm A * h) = pair (lap A P) h := fun P h => by
    unfold quadForm lap; rw [Finset.sum_mul, pair_sum_r, pair_sum_l]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_mul, pair_sum_r, pair_sum_l]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, mul_assoc, pair_C_r, pair_X, pair_X, pair_smul_l]
  induction j generalizing P with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply, pow_succ', mul_assoc, h1, ih]

private noncomputable def bTheta {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (D : MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℝ) (m : ℕ) :=
  ∑ j ∈ Finset.range (m + 1), (((-1 : ℝ) ^ j * (m.choose j : ℝ)) • (Q ^ j * D (Q ^ (m - j))))

private def bGood {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (D : MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℝ) (k : ℕ) (σ : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ m, (k < m → bTheta Q D m = 0) ∧ (k = m → bTheta Q D m = (m.factorial : ℝ) • σ)

private lemma binom_deriv (Q : MvPolynomial (Fin n) ℝ) (d : ℕ) (α : Fin n → ℕ) (hα : ∑ i, α i = d) :
    ∑ j ∈ Finset.range (d + 1), (((-1 : ℝ) ^ j * (d.choose j : ℝ)) • (Q ^ j * multiPDeriv α (Q ^ (d - j)))) =
      (d.factorial : ℝ) • ∏ i, (pderiv i Q) ^ (α i) := by
  have hθid (m : ℕ) : bTheta Q id m = if m = 0 then 1 else 0 := by
    have ha : ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j * (m.choose j : ℝ)) = if m = 0 then 1 else 0 := by
      simpa using congrArg (fun z : ℤ => (z : ℝ)) (Int.alternating_sum_range_choose (n := m))
    dsimp only [bTheta]
    rw [Finset.sum_congr rfl fun j hj => by simp only [id]; rw [← pow_add, Nat.add_sub_cancel' (by have := Finset.mem_range.mp hj; omega)],
      ← Finset.sum_smul, ha]; split_ifs with h <;> simp [h]
  have hθs (D : MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℝ) (i : Fin n) (m : ℕ) :
      bTheta Q (fun P => pderiv i (D P)) (m + 1) = pderiv i (bTheta Q D (m + 1)) + ((m : ℝ) + 1) • (pderiv i Q * bTheta Q D m) := by
    have hk : ∑ j ∈ Finset.range (m + 2), (((-1 : ℝ) ^ j * ((m + 1).choose j : ℝ)) • (pderiv i (Q ^ j) * D (Q ^ (m + 1 - j)))) =
        -(((m : ℝ) + 1) • (pderiv i Q * bTheta Q D m)) := by
      rw [Finset.sum_range_succ', pow_zero Q, pderiv_one, zero_mul, smul_zero, add_zero]
      dsimp only [bTheta]; rw [Finset.mul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show m + 1 - (j + 1) = m - j by omega, pderiv_pow, Nat.add_sub_cancel, ← map_natCast C (j + 1)]
      simp only [smul_eq_C_mul]
      have hnat : ((m : ℝ) + 1) * (m.choose j : ℝ) = ((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using (by exact_mod_cast Nat.add_one_mul_choose_eq m j : ((m + 1 : ℕ) : ℝ) * _ = _)
      have hC : C ((-1 : ℝ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℝ)) * C ((j + 1 : ℕ) : ℝ) =
          -(C ((m : ℝ) + 1) * C ((-1 : ℝ) ^ j * (m.choose j : ℝ)) : MvPolynomial (Fin n) ℝ) := by
        rw [← C_mul, ← C_mul, ← C_neg]; congr 1; rw [pow_succ]; linear_combination (-1 : ℝ) ^ j * hnat
      linear_combination (Q ^ j * pderiv i Q * D (Q ^ (m - j))) * hC
    have hd : pderiv i (bTheta Q D (m + 1)) = (∑ j ∈ Finset.range (m + 2), (((-1 : ℝ) ^ j * ((m + 1).choose j : ℝ)) • (pderiv i (Q ^ j) * D (Q ^ (m + 1 - j))))) +
        bTheta Q (fun P => pderiv i (D P)) (m + 1) := by
      dsimp only [bTheta]; rw [map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by rw [Derivation.map_smul, pderiv_mul, smul_add]
    rw [hd, hk]; abel
  have hstep {D k σ} (i : Fin n) (hG : bGood Q D k σ) : bGood Q (fun P => pderiv i (D P)) (k + 1) (pderiv i Q * σ) := fun m => by
    cases m with
    | zero => exact ⟨fun h => by omega, fun h => by omega⟩
    | succ m' =>
      rw [hθs]
      refine ⟨fun h => by rw [(hG (m' + 1)).1 (by omega), (hG m').1 (by omega)]; simp, fun h => ?_⟩
      rw [(hG (m' + 1)).1 (by omega), (hG m').2 (by omega), map_zero, zero_add, mul_smul_comm, smul_smul, Nat.factorial_succ]
      congr 1; push_cast; ring
  have hiter {D k σ} (i : Fin n) (hG : bGood Q D k σ) (m : ℕ) : bGood Q (fun P => (pderiv i)^[m] (D P)) (k + m) ((pderiv i Q) ^ m * σ) := by
    induction m with
    | zero => simpa using hG
    | succ m ih =>
      have e : (fun P => (pderiv i)^[m + 1] (D P)) = fun P => pderiv i ((pderiv i)^[m] (D P)) :=
        funext fun P => Function.iterate_succ_apply' _ _ _
      have e2 : (pderiv i Q) ^ (m + 1) * σ = pderiv i Q * ((pderiv i Q) ^ m * σ) := by ring
      rw [e, e2, ← add_assoc]
      exact hstep i ih
  have hlist (L : List (Fin n)) : bGood Q (fun P => L.foldl (fun Q' i => (pderiv i)^[α i] Q') P) (L.map α).sum (L.map fun i => (pderiv i Q) ^ α i).prod := by
    induction L using List.reverseRecOn with
    | nil =>
      have hid : bGood Q id 0 1 := fun m => by rw [hθid]; exact ⟨fun h => by simp [show m ≠ 0 by omega], fun h => by subst h; simp⟩
      simp only [List.foldl_nil, List.map_nil, List.sum_nil, List.prod_nil]; exact hid
    | append_singleton L i ih =>
      rw [show (fun P => (L ++ [i]).foldl (fun Q' i => (pderiv i)^[α i] Q') P) = fun P => (pderiv i)^[α i] (L.foldl (fun Q' i => (pderiv i)^[α i] Q') P) from
        funext fun _ => by rw [List.foldl_append]; rfl, show ((L ++ [i]).map α).sum = (L.map α).sum + α i by simp,
        show ((L ++ [i]).map fun i => (pderiv i Q) ^ α i).prod = (pderiv i Q) ^ α i * (L.map fun i => (pderiv i Q) ^ α i).prod by simp [mul_comm]]
      exact hiter i ih (α i)
  have h := (hlist (List.finRange n) d).2 (by rw [← Fin.sum_univ_def]; exact hα)
  rwa [← Fin.prod_univ_def] at h

private lemma eval_q (M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : eval y (quadForm M) = ∑ a, ∑ b, M a b * y a * y b := by simp [quadForm, map_sum]
private lemma eval_lin (v y : Fin n → ℝ) : eval y (lin v) = ∑ k, v k * y k := by simp [lin, map_sum]
private lemma pderiv_lin (v : Fin n → ℝ) (l : Fin n) : pderiv l (lin v) = C (v l) := by
  classical simp only [lin, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply]; simp

private lemma pderiv_q (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (i : Fin n) : pderiv i (quadForm M) = (2 : ℝ) • lin (M i) := by
  classical
  have ht (c : ℝ) (a b : Fin n) : pderiv i (C c * X a * X b : MvPolynomial (Fin n) ℝ) =
      (if a = i then C c * X b else 0) + (if b = i then C c * X a else 0) := by
    rw [mul_assoc, pderiv_C_mul, pderiv_mul, pderiv_X, pderiv_X]; simp only [Pi.single_apply]; split_ifs <;> ring
  have h1 (a : Fin n) : (∑ b : Fin n, (if a = i then C (M a b) * X b else 0) : MvPolynomial (Fin n) ℝ) = if a = i then ∑ b, C (M a b) * X b else 0 := by split_ifs <;> simp
  have h2 (a : Fin n) : (∑ b : Fin n, (if b = i then C (M a b) * X a else 0) : MvPolynomial (Fin n) ℝ) = C (M i a) * X a := by
    rw [Finset.sum_ite_eq' Finset.univ i (fun b => C (M a b) * X a)]; simp [hM.apply a i]
  simp only [quadForm, map_sum, ht, Finset.sum_add_distrib, h1, h2]
  rw [Finset.sum_ite_eq' Finset.univ i (fun a => ∑ b, C (M a b) * X b)]
  simp only [Finset.mem_univ, if_true, lin, two_smul]

private lemma inv_mv (A : Matrix (Fin n) (Fin n) ℝ) (hdet : IsUnit A.det) (x : Fin n → ℝ) (b : Fin n) :
    ∑ a, A⁻¹ b a * A.mulVec x a = x b :=
  congrFun (by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec] : A⁻¹.mulVec (A.mulVec x) = x) b

private lemma lap_iter (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (hdet : IsUnit A.det) (d j : ℕ) (hj : j ≤ d) :
    (lap A)^[j] ((quadForm A⁻¹) ^ d) = kap n d j • (quadForm A⁻¹) ^ (d - j) := by
  have hkey : ∑ i, ∑ l, A i l • (lin (A⁻¹ l) * lin (A⁻¹ i)) = quadForm A⁻¹ := MvPolynomial.funext fun x => by
    have hmv (i : Fin n) : ∑ l, A i l * (∑ k, A⁻¹ l k * x k) = x i :=
      congrFun (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec] : A.mulVec (A⁻¹.mulVec x) = x) i
    simp only [map_sum, smul_eval, map_mul, eval_lin, eval_q]
    calc ∑ i, ∑ l, A i l * ((∑ k, A⁻¹ l k * x k) * (∑ k, A⁻¹ i k * x k))
        = ∑ i, (∑ l, A i l * (∑ k, A⁻¹ l k * x k)) * (∑ k, A⁻¹ i k * x k) := Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ i, x i * ∑ k, A⁻¹ i k * x k := by simp only [hmv]
      _ = _ := Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have htr : (∑ i, ∑ l, C (A i l * A⁻¹ i l) : MvPolynomial (Fin n) ℝ) = C (n : ℝ) := by
    simp only [← map_sum]; congr 1
    have hi (i : Fin n) : ∑ l, A i l * A⁻¹ i l = 1 := by
      have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv A hdet) i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      exact (Finset.sum_congr rfl fun l _ => by rw [hA.inv.apply i l]).trans h1
    simp [hi]
  have hstep (r : ℕ) : lap A ((quadForm A⁻¹) ^ (r + 1)) = (2 * ((r : ℝ) + 1) * ((n : ℝ) + 2 * r)) • (quadForm A⁻¹) ^ r := by
    have hQ (i : Fin n) : pderiv i (quadForm A⁻¹) = C (2 : ℝ) * lin (A⁻¹ i) := by rw [pderiv_q _ hA.inv, smul_eq_C_mul]
    have hpd (i : Fin n) (f : MvPolynomial (Fin n) ℝ) (m : ℕ) : pderiv i (f ^ m) = C (m : ℝ) * f ^ (m - 1) * pderiv i f := by rw [pderiv_pow, map_natCast]
    have ht (i l : Fin n) : A i l • pderiv l (pderiv i ((quadForm A⁻¹) ^ (r + 1))) =
        (C ((r + 1 : ℕ) : ℝ) * C (r : ℝ) * (quadForm A⁻¹) ^ (r - 1) * C (2 : ℝ) * C (2 : ℝ)) * (A i l • (lin (A⁻¹ l) * lin (A⁻¹ i))) +
        (C ((r + 1 : ℕ) : ℝ) * (quadForm A⁻¹) ^ r * C (2 : ℝ)) * C (A i l * A⁻¹ i l) := by
      rw [hpd, Nat.add_sub_cancel, hQ, mul_assoc, pderiv_C_mul, pderiv_mul, hpd, pderiv_C_mul, pderiv_lin, hQ, smul_eq_C_mul, smul_eq_C_mul, C_mul]; ring
    have hpw : C (r : ℝ) * (quadForm A⁻¹) ^ (r - 1) * quadForm A⁻¹ = C (r : ℝ) * (quadForm A⁻¹) ^ r := by
      cases r with | zero => simp | succ s => rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
    have hC : C (2 * ((r : ℝ) + 1) * ((n : ℝ) + 2 * r)) = (C ((r + 1 : ℕ) : ℝ) * C (2 : ℝ) * C (2 : ℝ) * C (r : ℝ) + C ((r + 1 : ℕ) : ℝ) * C (2 : ℝ) * C (n : ℝ) : MvPolynomial (Fin n) ℝ) := by
      simp only [← C_mul, ← C_add]; congr 1; push_cast; ring
    unfold lap; simp only [ht, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hkey, htr, smul_eq_C_mul, hC]
    linear_combination C ((r + 1 : ℕ) : ℝ) * C (2 : ℝ) * C (2 : ℝ) * hpw
  induction j with
  | zero => simp [kap]
  | succ j ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Function.iterate_succ_apply', ih (by omega), show lap A (kap n (j + 1 + r) j • (quadForm A⁻¹) ^ (j + 1 + r - j)) =
      kap n (j + 1 + r) j • lap A ((quadForm A⁻¹) ^ (j + 1 + r - j)) from by
        unfold lap; simp only [Derivation.map_smul, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _,
      show j + 1 + r - j = r + 1 by omega, show j + 1 + r - (j + 1) = r by omega, hstep r, smul_smul]
    congr 1; simp only [kap]; push_cast; ring

private lemma mem_mi (k : ℕ) (β : Fin n → ℕ) : β ∈ multiIndexFinset n k ↔ ∑ i, β i = k := by
  unfold multiIndexFinset; rw [Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h => h.2, fun h => ⟨fun i => Finset.mem_range.2 (by have := Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega), h⟩⟩

private lemma hom_expand {G : MvPolynomial (Fin n) ℝ} {k : ℕ} (hG : ∀ γ : Fin n →₀ ℕ, coeff γ G ≠ 0 → ∑ i, γ i = k) :
    G = ∑ β ∈ multiIndexFinset n k, C (coeff (fs β) G) * mono β := by
  classical
  ext m; rw [coeff_sum]; simp only [coeff_C_mul, mono_eq_mon, coeff_monomial]
  by_cases hm : ∑ i, m i = k
  · rw [Finset.sum_eq_single (⇑m) (fun b _ hb => by rw [if_neg (fun h => hb (by rw [← h]; rfl)), mul_zero])
      (fun h => absurd ((mem_mi k _).2 hm) h), show fs (⇑m) = m from by ext; rfl, if_pos rfl, mul_one]
  · rw [show coeff m G = 0 from by by_contra h; exact hm (hG m h)]
    exact (Finset.sum_eq_zero fun b hb => by rw [if_neg (fun h => hm (by rw [← h]; exact (mem_mi k b).1 hb)), mul_zero]).symm

private lemma eval_expand {G : MvPolynomial (Fin n) ℝ} {k : ℕ} (hG : ∀ γ : Fin n →₀ ℕ, coeff γ G ≠ 0 → ∑ i, γ i = k) (x : Fin n → ℝ) :
    eval x G = ∑ β ∈ multiIndexFinset n k, coeff (fs β) G * ∏ i, x i ^ β i := by
  conv_lhs => rw [hom_expand hG]
  rw [map_sum]; exact Finset.sum_congr rfl fun β _ => by simp [mono, map_prod]

private lemma pair_lin_pow {P : MvPolynomial (Fin n) ℝ} {k : ℕ} (hP : ∀ γ : Fin n →₀ ℕ, coeff γ P ≠ 0 → ∑ i, γ i = k) (a : Fin n → ℝ) :
    pair P (lin a ^ k) = (k.factorial : ℝ) * eval a P := by
  have hpi : Finset.piAntidiag (Finset.univ : Finset (Fin n)) k = multiIndexFinset n k := by
    ext β; rw [Finset.mem_piAntidiag, mem_mi]; exact ⟨fun h => h.1, fun h => ⟨h, fun i _ => Finset.mem_univ i⟩⟩
  have hlp : lin a ^ k = ∑ β ∈ multiIndexFinset n k, C ((Nat.multinomial Finset.univ β : ℝ) * ∏ i, a i ^ β i) * mono β := by
    unfold lin; rw [Finset.sum_pow_eq_sum_piAntidiag, hpi]
    refine Finset.sum_congr rfl fun β _ => ?_; unfold mono
    rw [map_mul, map_natCast, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun _ _ => by rw [mul_pow, map_pow]
  rw [hlp, pair_sum_r, eval_expand hP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [pair_C_r, mono_eq_mon, pair_mon]
  have hsp : (∏ i, ((β i).factorial : ℝ)) * (Nat.multinomial Finset.univ β : ℝ) = (k.factorial : ℝ) := by
    have h := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) β; rw [(mem_mi k β).1 hβ] at h; exact_mod_cast h
  change (Nat.multinomial Finset.univ β : ℝ) * (∏ i, a i ^ β i) * ((∏ i, ((β i).factorial : ℝ)) * coeff (fs β) P * 1) = _
  rw [← hsp]; ring

private lemma qf_hom (M : Matrix (Fin n) (Fin n) ℝ) : (quadForm M).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_C_mul_X (M i j) i).mul (isHomogeneous_X ℝ j)

private lemma supp_hom {P : MvPolynomial (Fin n) ℝ} {k : ℕ} (h : P.IsHomogeneous k) : ∀ γ : Fin n →₀ ℕ, coeff γ P ≠ 0 → ∑ i, γ i = k :=
  fun γ hγ => by by_contra hne; exact hγ (h.coeff_eq_zero (by rwa [Finsupp.degree_eq_sum]))

private noncomputable def eps (n d j : ℕ) : ℝ := (-1) ^ j * (d.choose j : ℝ) / ((d.factorial : ℝ) * 2 ^ d * kap n d j * ((d - 2 * j).factorial : ℝ))
private noncomputable def c0 (n d : ℕ) : ℝ := ∑ j ∈ Finset.range (d / 2 + 1), eps n d j

private lemma key (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (hdet : IsUnit A.det) (d : ℕ) (x : Fin n → ℝ) :
    ∃ w : MultiIndex n d → ℝ, (∀ α, ∑ β, hankelMatrix A d α β * w β = ∏ i, x i ^ α.1 i) ∧
      ∑ α, (∏ i, x i ^ α.1 i) * w α = c0 n d * (eval x (quadForm A)) ^ d := by
  let G : MvPolynomial (Fin n) ℝ := ∑ j ∈ Finset.range (d / 2 + 1), C (eps n d j * (eval x (quadForm A)) ^ j) * (quadForm A ^ j * lin (A.mulVec x) ^ (d - 2 * j))
  have hG : ∀ γ : Fin n →₀ ℕ, coeff γ G ≠ 0 → ∑ i, γ i = d := supp_hom <| IsHomogeneous.sum _ _ _ fun j hj => by
    rw [Finset.mem_range] at hj
    have hlin : (lin (A.mulVec x)).IsHomogeneous 1 :=
      IsHomogeneous.sum (Finset.univ : Finset (Fin n)) _ _ fun k _ => isHomogeneous_C_mul_X (A.mulVec x k) k
    have h := (isHomogeneous_C (Fin n) (eps n d j * (eval x (quadForm A)) ^ j)).mul
      (((qf_hom A).pow j).mul (hlin.pow (d - 2 * j)))
    rwa [show 0 + (2 * j + 1 * (d - 2 * j)) = d by omega] at h
  have hds (j : ℕ) (α : Fin n → ℕ) (hα : ∑ i, α i = d) (γ : Fin n →₀ ℕ) (hγ : coeff γ (multiPDeriv α ((quadForm A⁻¹) ^ (d - j))) ≠ 0) :
      d + ∑ i, γ i = 2 * (d - j) := by
    have h1 := pair_multiPDeriv α ((quadForm A⁻¹) ^ (d - j)) (monomial γ 1)
    rw [mono_eq_mon, monomial_mul, pair_mon, pair_mon, mul_one, mul_one, mul_one] at h1
    have h2 : coeff (fs α + γ) ((quadForm A⁻¹) ^ (d - j)) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h1
      exact hγ ((mul_eq_zero.mp h1).resolve_left (Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)).ne')
    have h3 := supp_hom ((qf_hom A⁻¹).pow (d - j)) _ h2
    have h4 : ∑ i, (fs α + γ) i = ∑ i, α i + ∑ i, γ i := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp [fs]
    rw [h4, hα] at h3; omega
  have hkp : ∀ j, 2 * j ≤ d → 0 < kap n d j := fun j hj => by
    induction j with
    | zero => simp [kap]
    | succ j ih =>
      simp only [kap]; have hd : (2 : ℝ) * ((j : ℝ) + 1) ≤ d := by exact_mod_cast hj
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact mul_pos (ih (by omega)) (mul_pos (by linarith) (by linarith))
  refine ⟨fun β => coeff (fs β.1) G, fun α => ?_, ?_⟩
  · have hα : ∑ i, α.1 i = d := (mem_mi d α.1).1 α.2
    have h1 : ∑ β : MultiIndex n d, hankelMatrix A d α β * coeff (fs β.1) G = pair ((quadForm A⁻¹) ^ d) (mono α.1 * G) := by
      conv_rhs => rw [hom_expand hG]
      rw [Finset.mul_sum, pair_sum_r, ← Finset.sum_coe_sort (multiIndexFinset n d)]
      exact Finset.sum_congr rfl fun β _ => by rw [mul_left_comm, pair_C_r, ← mono_add, ← hankelCoeff_eq, mul_comm]; rfl
    have h2 : pair ((quadForm A⁻¹) ^ d) (mono α.1 * G) = ∑ j ∈ Finset.range (d / 2 + 1),
        (eps n d j * (eval x (quadForm A)) ^ j) * (kap n d j * (((d - 2 * j).factorial : ℝ) *
          eval (A.mulVec x) (multiPDeriv α.1 ((quadForm A⁻¹) ^ (d - j))))) := by
      dsimp only [G]; rw [Finset.mul_sum, pair_sum_r]
      refine Finset.sum_congr rfl fun j hj => ?_; rw [Finset.mem_range] at hj
      rw [mul_left_comm, pair_C_r]; congr 1
      rw [mul_left_comm, pair_qpow, lap_iter A hA hdet d j (by omega), pair_smul_l]; congr 1
      rw [← pair_multiPDeriv]; exact pair_lin_pow (fun γ hγ => by have := hds j α.1 hα γ hγ; omega) _
    have heq : eval (A.mulVec x) (quadForm A⁻¹) = eval x (quadForm A) := by
      rw [eval_q, eval_q]
      calc ∑ a, ∑ b, A⁻¹ a b * A.mulVec x a * A.mulVec x b
          = ∑ b, (∑ a, A⁻¹ b a * A.mulVec x a) * A.mulVec x b := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by rw [hA.inv.apply b a]
        _ = ∑ b, x b * A.mulVec x b := by simp only [inv_mv A hdet x]
        _ = _ := Finset.sum_congr rfl fun a _ => by rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h3 := congrArg (eval (A.mulVec x)) (binom_deriv (quadForm A⁻¹) d α.1 hα)
    simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, map_pow, map_prod, heq,
      show ∀ i, eval (A.mulVec x) (pderiv i (quadForm A⁻¹)) = 2 * x i from fun i => by rw [pderiv_q _ hA.inv, smul_eval, eval_lin, inv_mv A hdet x i]] at h3
    have h4 : ∑ j ∈ Finset.range (d / 2 + 1), ((-1 : ℝ) ^ j * (d.choose j : ℝ)) * ((eval x (quadForm A)) ^ j * eval (A.mulVec x) (multiPDeriv α.1 ((quadForm A⁻¹) ^ (d - j)))) =
        ∑ j ∈ Finset.range (d + 1), ((-1 : ℝ) ^ j * (d.choose j : ℝ)) * ((eval x (quadForm A)) ^ j * eval (A.mulVec x) (multiPDeriv α.1 ((quadForm A⁻¹) ^ (d - j)))) :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hj' => by
        rw [Finset.mem_range] at hj hj'
        have hz : multiPDeriv α.1 ((quadForm A⁻¹) ^ (d - j)) = 0 := by ext γ; rw [coeff_zero]; by_contra hγ; have := hds j α.1 hα γ hγ; omega
        rw [hz, map_zero, mul_zero, mul_zero]
    rw [← h4, show ∏ i, (2 * x i) ^ α.1 i = 2 ^ d * ∏ i, x i ^ α.1 i by simp_rw [mul_pow]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hα]] at h3
    have h5 : pair ((quadForm A⁻¹) ^ d) (mono α.1 * G) = (∑ j ∈ Finset.range (d / 2 + 1), ((-1 : ℝ) ^ j * (d.choose j : ℝ)) *
        ((eval x (quadForm A)) ^ j * eval (A.mulVec x) (multiPDeriv α.1 ((quadForm A⁻¹) ^ (d - j))))) / ((d.factorial : ℝ) * 2 ^ d) := by
      rw [h2, Finset.sum_div]; refine Finset.sum_congr rfl fun j hj => ?_; rw [Finset.mem_range] at hj
      have := (hkp j (by omega)).ne'; have : ((d - 2 * j).factorial : ℝ) ≠ 0 := by positivity
      have : (d.factorial : ℝ) ≠ 0 := by positivity
      unfold eps; field_simp
    rw [h1, h5, h3]
    have : (d.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · have hs : ∑ α : MultiIndex n d, (∏ i, x i ^ α.1 i) * coeff (fs α.1) G = eval x G := by
      rw [eval_expand hG x, ← Finset.sum_coe_sort (multiIndexFinset n d)]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hel : eval x (lin (A.mulVec x)) = eval x (quadForm A) := by
      rw [eval_lin, eval_q]; exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]; dsimp only [G, c0]; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_; rw [Finset.mem_range] at hj
    rw [map_mul, eval_C, map_mul, map_pow, map_pow, hel, mul_assoc, ← pow_add, ← pow_add, show j + (j + (d - 2 * j)) = d by omega]

end

theorem OMA.solution : type_of% @OMA.S_mo_389678.main := by
  open OMA.S_mo_389678 MvPolynomial in
  intro n d A hA hdet
  by_cases hne : Nonempty (MultiIndex n d)
  · have hw := fun x => key A hA hdet d x
    let B := hankelMatrix A d
    have hB : IsUnit B.det := isUnit_iff_ne_zero.2 fun h0 => by
      obtain ⟨φ, hφ, hφB⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
      apply hφ
      have hp : (∑ α : MultiIndex n d, C (φ α) * mono α.1) = 0 := MvPolynomial.funext fun x => by
        obtain ⟨w, hw1, _⟩ := hw x; rw [map_sum, map_zero]
        have h1 : ∑ α, eval x (C (φ α) * mono α.1) = ∑ α, φ α * ∑ β, B α β * w β :=
          Finset.sum_congr rfl fun α _ => by rw [hw1 α, map_mul, eval_C]; simp [mono, map_prod]
        have h2 : ∑ α, φ α * ∑ β, B α β * w β = ∑ β, (∑ α, φ α * B α β) * w β := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, h2]; exact Finset.sum_eq_zero fun β _ => by have := congrFun hφB β; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this; rw [this, zero_mul]
      funext α; classical
      have h4 := congrArg (coeff (fs α.1)) hp; rw [coeff_sum, coeff_zero] at h4
      simp only [coeff_C_mul, mono_eq_mon, coeff_monomial] at h4
      rw [Finset.sum_eq_single α (fun β _ hβ => by simp [show fs β.1 ≠ fs α.1 from fun h => hβ (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))])
        (fun h => absurd (Finset.mem_univ α) h)] at h4; simpa using h4
    have hker : ∑ α : MultiIndex n d, ∑ β : MultiIndex n d, C (B⁻¹ α β) * (∏ i : Fin n, X i ^ (α.1 i + β.1 i)) = C (c0 n d) * quadForm A ^ d :=
      MvPolynomial.funext fun x => by
        obtain ⟨w, hw1, hw2⟩ := hw x
        have hBw : B.mulVec w = fun α => ∏ i, x i ^ α.1 i := funext fun α => hw1 α
        have hw' (α : MultiIndex n d) : w α = ∑ β, B⁻¹ α β * ∏ i, x i ^ β.1 i := by
          have h5 : w = B⁻¹.mulVec (fun α => ∏ i, x i ^ α.1 i) := by rw [← hBw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]
          rw [h5]; rfl
        simp only [map_sum, map_mul, eval_C, map_pow, map_prod, eval_X]; rw [← hw2]
        refine Finset.sum_congr rfl fun α _ => ?_; rw [hw' α, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [show ∏ i, x i ^ (α.1 i + β.1 i) = (∏ i, x i ^ α.1 i) * ∏ i, x i ^ β.1 i by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => pow_add _ _ _]; ring
    refine ⟨hB, c0 n d, fun hc => ?_, hker⟩
    have htr : pair ((quadForm A⁻¹) ^ d) (∑ α : MultiIndex n d, ∑ β : MultiIndex n d, C (B⁻¹ α β) * (∏ i : Fin n, X i ^ (α.1 i + β.1 i))) = Fintype.card (MultiIndex n d) := by
      rw [pair_sum_r]
      have h1 (α : MultiIndex n d) : pair ((quadForm A⁻¹) ^ d) (∑ β : MultiIndex n d, C (B⁻¹ α β) * (∏ i : Fin n, X i ^ (α.1 i + β.1 i))) = (B⁻¹ * B) α α := by
        rw [pair_sum_r, Matrix.mul_apply]; refine Finset.sum_congr rfl fun β _ => ?_; rw [pair_C_r]; congr 1
        rw [show (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ (α.1 i + β.1 i)) = mono (fun i => β.1 i + α.1 i) from Finset.prod_congr rfl fun _ _ => by rw [add_comm], ← hankelCoeff_eq]; rfl
      rw [Finset.sum_congr rfl (fun α _ => h1 α), Matrix.nonsing_inv_mul _ hB]; simp
    rw [hker, hc, map_zero, zero_mul, show pair ((quadForm A⁻¹) ^ d) 0 = 0 by simp [pair]] at htr
    have : (0 : ℝ) < Fintype.card (MultiIndex n d) := by exact_mod_cast Fintype.card_pos
    linarith
  · have hemp : IsEmpty (MultiIndex n d) := not_nonempty_iff.mp hne
    have ⟨hn0, hd0⟩ : n = 0 ∧ d ≠ 0 := by
      by_contra hcon; apply hne
      by_cases hd : d = 0
      · exact ⟨⟨fun _ => 0, (mem_mi d _).2 (by simp [hd])⟩⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h => hcon ⟨h, hd⟩)
        exact ⟨⟨fun i => if i = 0 then d else 0, (mem_mi d _).2 (by simp)⟩⟩
    subst hn0; refine ⟨by simp, 1, one_ne_zero, ?_⟩; rw [show quadForm A = 0 by simp [quadForm], zero_pow hd0, mul_zero]; simp
