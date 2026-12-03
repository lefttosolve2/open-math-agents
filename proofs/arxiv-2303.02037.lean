import OMAStatements.S_arxiv_2303_02037
import Mathlib

open OMA.S_arxiv_2303_02037

namespace OMA.P_arxiv_2303_02037

open MvPolynomial Matrix

variable {k : Type} [CommRing k] {n : ℕ}

noncomputable def lin : Option (Fin n) → MvPolynomial (Fin n) k
  | none => 1
  | some i => X i

lemma lin_deg (o : Option (Fin n)) : (lin o : MvPolynomial (Fin n) k).totalDegree ≤ 1 := by
  cases o with
  | none => simp [lin]
  | some i =>
    simp only [lin]
    rw [X]
    refine (totalDegree_monomial_le _ _).trans ?_
    simp

lemma mono_dec (d : ℕ) (v : Fin n →₀ ℕ) (a : k) (hv : (v.sum fun _ e => e) ≤ d + 1) :
    ∃ c : Option (Fin n) → MvPolynomial (Fin n) k, (∀ o, (c o).totalDegree ≤ d) ∧
      monomial v a = ∑ o, c o * lin o := by
  classical
  by_cases h0 : v = 0
  · subst h0
    refine ⟨fun o => if o = none then C a else 0, ?_, ?_⟩
    · intro o; dsimp only; split_ifs <;> simp
    · rw [Fintype.sum_option]; simp [lin]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; exact h0 (Finsupp.ext fun j => not_not.mp fun hj => h ⟨j, hj⟩)
    have hle : Finsupp.single i 1 ≤ v := by
      rw [Finsupp.single_le_iff]; omega
    have hcan := tsub_add_cancel_of_le hle
    refine ⟨fun o => if o = some i then monomial (v - Finsupp.single i 1) a else 0, ?_, ?_⟩
    · intro o
      dsimp only
      split_ifs
      · refine (totalDegree_monomial_le _ _).trans ?_
        have hs : ((v - Finsupp.single i 1).sum fun _ e => e) + 1 = v.sum fun _ e => e := by
          conv_rhs => rw [← hcan]
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
          simp
        simp only [Function.id_def]
        omega
      · simp
    · rw [Fintype.sum_option]
      simp only [reduceCtorEq, if_false, zero_mul, zero_add, Option.some.injEq, lin, ite_mul]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      rw [X, monomial_mul, hcan, mul_one]

lemma dec (d : ℕ) (p : MvPolynomial (Fin n) k) (hp : p.totalDegree ≤ d + 1) :
    ∃ c : Option (Fin n) → MvPolynomial (Fin n) k, (∀ o, (c o).totalDegree ≤ d) ∧
      p = ∑ o, c o * lin o := by
  classical
  rw [p.as_sum]
  apply Finset.sum_induction _ (fun q => ∃ c : Option (Fin n) → MvPolynomial (Fin n) k,
    (∀ o, (c o).totalDegree ≤ d) ∧ q = ∑ o, c o * lin o)
  · rintro q r ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    refine ⟨c + c', fun o => (totalDegree_add _ _).trans (max_le (hc o) (hc' o)), ?_⟩
    rw [← Finset.sum_add_distrib]; simp [add_mul]
  · exact ⟨0, fun o => by simp, by simp⟩
  · intro v hv
    exact mono_dec d v _ ((le_totalDegree hv).trans hp)

lemma key (d : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι (MvPolynomial (Fin n) k)),
    (∀ i j, (N i j).totalDegree ≤ d + 1) →
    ∃ (m : ℕ) (N' : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) k)),
      (∀ i j, (N' i j).totalDegree ≤ 1) ∧ N'.det = N.det := by
  induction d with
  | zero =>
    intro ι _ _ N hN
    refine ⟨Fintype.card ι, reindex (Fintype.equivFin ι) (Fintype.equivFin ι) N, ?_,
      det_reindex_self _ _⟩
    intro i j; simpa using hN _ _
  | succ d ih =>
    intro ι _ _ N hN
    choose c hc hNc using fun i j => dec (d+1) (N i j) (hN i j)
    let A : Matrix ι (ι × Option (Fin n)) (MvPolynomial (Fin n) k) := Matrix.of fun i jo => c i jo.1 jo.2
    let B : Matrix (ι × Option (Fin n)) ι (MvPolynomial (Fin n) k) :=
      Matrix.of fun jo l => if jo.1 = l then lin jo.2 else 0
    have hAB : A * B = N := by
      refine Matrix.ext fun i l => ?_
      simp only [Matrix.mul_apply, A, B, of_apply]
      rw [Fintype.sum_prod_type]
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (by simp)]
      simp only [if_true]
      exact (hNc i l).symm
    let M := fromBlocks (1 : Matrix (ι × Option (Fin n)) (ι × Option (Fin n)) _) B (-A) 0
    have hM : M.det = N.det := by
      simp only [M, det_fromBlocks_one₁₁, Matrix.neg_mul, sub_neg_eq_add, zero_add, hAB]
    obtain ⟨m, N', h1, h2⟩ := ih _ M (by
      rintro (i | i) (j | j)
      · simp only [M, fromBlocks_apply₁₁, one_apply]
        split_ifs <;> simp
      · simp only [M, fromBlocks_apply₁₂, B, of_apply]
        split_ifs
        · exact (lin_deg _).trans (by omega)
        · simp
      · simp only [M, fromBlocks_apply₂₁, Matrix.neg_apply, totalDegree_neg, A, of_apply]
        exact hc _ _ _
      · simp [M])
    exact ⟨m, N', h1, h2.trans hM⟩

end OMA.P_arxiv_2303_02037

open MvPolynomial Matrix OMA.P_arxiv_2303_02037 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02037.main := by
  intro k _ n P
  obtain ⟨m, N', h1, h2⟩ := key (P.totalDegree) (Fin 1) (Matrix.of fun _ _ => P) (fun _ _ => Nat.le_succ _)
  refine ⟨m, N', fun i j => ?_, by rw [h2, det_unique, of_apply]⟩
  obtain ⟨c, hc, he⟩ := dec 0 (N' i j) (h1 i j)
  have hC : ∀ o, c o = C (coeff 0 (c o)) := fun o =>
    totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (hc o))
  refine ⟨coeff 0 (c none), fun l => coeff 0 (c (some l)), ?_⟩
  rw [he, Fintype.sum_option]
  simp only [lin, mul_one]
  congr 1
  · exact hC none
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hC (some l)]

