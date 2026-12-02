import OMAStatements.S_arxiv_2308_09074
import Mathlib

/-!
Lemma 3.4(a) and Lemma 3.8(a) of arXiv:2308.09074. Write `f = 1 + F`, `g = 1 + G` with
`F = X F'`, `G = X G'`. By the binomial theorem
`f^k g^l = ∑ C(k,i) C(l,j) F^i G^j`, and `q^n` has coefficient `0` in `F^i G^j` once `i + j > n`.
Over a `ℚ`-algebra, `C(k,i) = (∏_{t<i} (k - t)) / i!` is the value at `k` of a polynomial of
degree at most `i`, which gives the polynomials of degree at most `n`.
-/

open OMA.S_arxiv_2308_09074 PowerSeries

namespace OMA.P_arxiv_2308_09074

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `1 / j!` in `R`. -/
noncomputable def invFact (j : ℕ) : R := algebraMap ℚ R ((j.factorial : ℚ)⁻¹)

theorem prod_sub_eq (k j : ℕ) :
    ∏ t ∈ Finset.range j, ((k : R) - (t : R)) = ((k.descFactorial j : ℕ) : R) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
    rcases le_or_gt j k with h | h
    · rw [Nat.cast_mul, Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp

theorem invFact_mul (k j : ℕ) :
    invFact (R := R) j * ∏ t ∈ Finset.range j, ((k : R) - (t : R)) = ((k.choose j : ℕ) : R) := by
  rw [prod_sub_eq, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc]
  have h : invFact (R := R) j * ((j.factorial : ℕ) : R) = 1 := by
    rw [invFact, ← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ (by positivity),
      map_one]
  rw [h, one_mul]

theorem coeff_vanish (F G : R⟦X⟧) (hF : constantCoeff F = 0) (hG : constantCoeff G = 0)
    (n i j : ℕ) (h : n < i + j) : coeff n (F ^ i * G ^ j) = 0 := by
  obtain ⟨F', rfl⟩ := X_dvd_iff.2 hF
  obtain ⟨G', rfl⟩ := X_dvd_iff.2 hG
  have : (X * F') ^ i * (X * G') ^ j = X ^ (i + j) * (F' ^ i * G' ^ j) := by ring
  rw [this, coeff_X_pow_mul', if_neg (by omega)]

theorem expand (f : R⟦X⟧) (k : ℕ) :
    f ^ k = ∑ i ∈ Finset.range (k + 1), (f - 1) ^ i * C ((k.choose i : ℕ) : R) := by
  have : f = (f - 1) + 1 := by ring
  conv_lhs => rw [this, add_pow]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [one_pow, mul_one, map_natCast]

theorem part1 (f : R⟦X⟧) (hf : constantCoeff f = 1) (n : ℕ) :
    ∃ P : Polynomial R, P.natDegree ≤ n ∧
      ∀ k : ℕ, coeff n (f ^ k) = P.eval (k : R) := by
  set F := f - 1 with hFdef
  have hF : constantCoeff F = 0 := by rw [hFdef, map_sub, hf, map_one, sub_self]
  refine ⟨∑ i ∈ Finset.range (n + 1), Polynomial.C (coeff n (F ^ i) * invFact i) *
      ∏ t ∈ Finset.range i, (Polynomial.X - Polynomial.C (t : R)), ?_, fun k => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hs : ∑ t ∈ Finset.range i, (Polynomial.X - Polynomial.C (t : R)).natDegree ≤
        ∑ t ∈ Finset.range i, (1 : ℕ) :=
      Finset.sum_le_sum (f := fun t : ℕ => (Polynomial.X - Polynomial.C (t : R)).natDegree)
        (g := fun _ : ℕ => 1) (fun t _ => Polynomial.natDegree_X_sub_C_le ((t : ℕ) : R))
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hs
    omega
  · rw [expand f k, map_sum]
    simp only [coeff_mul_C]
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, mul_assoc, invFact_mul]
    have h1 : ∑ i ∈ Finset.range (k + 1), coeff n (F ^ i) * ((k.choose i : ℕ) : R) =
        ∑ i ∈ Finset.range (n + k + 1), coeff n (F ^ i) * ((k.choose i : ℕ) : R) := by
      refine Finset.sum_subset (fun i hi => by simp at hi ⊢; omega) (fun i _ hi => ?_)
      simp at hi
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have h2 : ∑ i ∈ Finset.range (n + 1), coeff n (F ^ i) * ((k.choose i : ℕ) : R) =
        ∑ i ∈ Finset.range (n + k + 1), coeff n (F ^ i) * ((k.choose i : ℕ) : R) := by
      refine Finset.sum_subset (fun i hi => by simp at hi ⊢; omega) (fun i _ hi => ?_)
      simp at hi
      have := coeff_vanish F 0 hF (by simp) n i 0 (by omega)
      simp only [pow_zero, mul_one] at this
      rw [this, zero_mul]
    rw [h1, ← h2]

theorem ext2 (T : ℕ → ℕ → R) (a b A B : ℕ) (ha : a ≤ A) (hb : b ≤ B)
    (hz : ∀ i j, (a ≤ i ∨ b ≤ j) → T i j = 0) :
    ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, T i j =
      ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, T i j := by
  rw [Finset.sum_subset (Finset.range_subset_range.2 ha) (fun i _ hi => by
    simp only [Finset.mem_range, not_lt] at hi
    exact Finset.sum_eq_zero (fun j _ => hz i j (Or.inl hi)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact Finset.sum_subset (Finset.range_subset_range.2 hb) (fun j _ hj => by
    simp only [Finset.mem_range, not_lt] at hj
    exact hz i j (Or.inr hj))

theorem totalDegree_prod_le (v : Fin 2) (i : ℕ) :
    (∏ t ∈ Finset.range i, (MvPolynomial.X v - MvPolynomial.C (t : R) :
      MvPolynomial (Fin 2) R)).totalDegree ≤ i := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ t ∈ Finset.range i, (MvPolynomial.X v - MvPolynomial.C (t : R) :
        MvPolynomial (Fin 2) R).totalDegree ≤ ∑ t ∈ Finset.range i, 1 := by
        refine Finset.sum_le_sum (fun t _ => (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_)
        show (MvPolynomial.monomial (Finsupp.single v 1) (1 : R)).totalDegree ≤ 1
        refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
        simp
    _ = i := by simp

theorem part2 (f g : R⟦X⟧) (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (n : ℕ) :
    ∃ P : MvPolynomial (Fin 2) R, P.totalDegree ≤ n ∧
      ∀ k l : ℕ, coeff n (f ^ k * g ^ l) = MvPolynomial.eval ![(k : R), (l : R)] P := by
  set F := f - 1 with hFdef
  set G := g - 1 with hGdef
  have hF : constantCoeff F = 0 := by rw [hFdef, map_sub, hf, map_one, sub_self]
  have hG : constantCoeff G = 0 := by rw [hGdef, map_sub, hg, map_one, sub_self]
  let term : ℕ → ℕ → MvPolynomial (Fin 2) R := fun i j =>
    if i + j ≤ n then
      MvPolynomial.C (coeff n (F ^ i * G ^ j) * invFact i * invFact j) *
        ((∏ t ∈ Finset.range i, (MvPolynomial.X 0 - MvPolynomial.C (t : R))) *
          (∏ t ∈ Finset.range j, (MvPolynomial.X 1 - MvPolynomial.C (t : R))))
    else 0
  refine ⟨∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), term i j, ?_, fun k l => ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le (fun i _ => ?_))
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le (fun j _ => ?_))
    simp only [term]
    split_ifs with hij
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := totalDegree_prod_le (R := R) 0 i
      have h2 := totalDegree_prod_le (R := R) 1 j
      omega
    · simp
  · set T : ℕ → ℕ → R := fun i j =>
      coeff n (F ^ i * G ^ j) * (((k.choose i : ℕ) : R) * ((l.choose j : ℕ) : R)) with hT
    have hTz : ∀ i j, n < i + j → T i j = 0 := by
      intro i j h; simp only [hT, coeff_vanish F G hF hG n i j h, zero_mul]
    have hlhs : coeff n (f ^ k * g ^ l) =
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1), T i j := by
      rw [expand f k, expand g l, Finset.sum_mul_sum, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have : F ^ i * C ((k.choose i : ℕ) : R) * (G ^ j * C ((l.choose j : ℕ) : R)) =
          (F ^ i * G ^ j) * C (((k.choose i : ℕ) : R) * ((l.choose j : ℕ) : R)) := by
        rw [map_mul]; ring
      rw [this, coeff_mul_C]
    have hrhs : MvPolynomial.eval ![(k : R), (l : R)]
        (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), term i j) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), T i j := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [term]
      split_ifs with hij
      · simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod, map_sub,
          MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        simp only [hT]
        rw [← invFact_mul k i, ← invFact_mul l j]
        ring
      · rw [map_zero, hTz i j (by omega)]
    rw [hlhs, hrhs, ext2 T (k + 1) (l + 1) (n + k + l + 1) (n + k + l + 1) (by omega) (by omega),
      ext2 T (n + 1) (n + 1) (n + k + l + 1) (n + k + l + 1) (by omega) (by omega)]
    · intro i j h
      exact hTz i j (by omega)
    · intro i j h
      rcases h with h | h
      · simp only [hT, Nat.choose_eq_zero_of_lt (show k < i by omega)]; simp
      · simp only [hT, Nat.choose_eq_zero_of_lt (show l < j by omega)]; simp

theorem final : ∀ (R : Type*) [CommRing R] [Algebra ℚ R],
    (∀ f : PowerSeries R, PowerSeries.constantCoeff f = 1 → ∀ n : ℕ,
      ∃ P : Polynomial R, P.natDegree ≤ n ∧
        ∀ k : ℕ, PowerSeries.coeff n (f ^ k) = P.eval (k : R)) ∧
    (∀ f g : PowerSeries R, PowerSeries.constantCoeff f = 1 → PowerSeries.constantCoeff g = 1 →
      ∀ n : ℕ, ∃ P : MvPolynomial (Fin 2) R, P.totalDegree ≤ n ∧
        ∀ k l : ℕ, PowerSeries.coeff n (f ^ k * g ^ l) =
          MvPolynomial.eval ![(k : R), (l : R)] P) :=
  fun _ _ _ => ⟨fun f hf n => part1 f hf n, fun f g hf hg n => part2 f g hf hg n⟩

end OMA.P_arxiv_2308_09074

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_09074.main :=
  OMA.P_arxiv_2308_09074.final
