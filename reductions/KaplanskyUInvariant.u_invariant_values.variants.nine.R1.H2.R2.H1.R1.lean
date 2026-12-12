import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R2

-- Credit: @billylubanski
-- Generic hyperplane construction for Izhboldin, Fields of u-invariant 9,
-- Lemma 7.9. The independent variables are the coordinates of the normal.
namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R2_H1_R1
open QuadraticMap

def H1 : Prop :=
  let E (F : Type) [Field F] (a : Fin 9 → F) : Prop :=
    (∀ x : Fin 9 → F, (∑ i, a i * x i ^ 2) = 0 → x = 0) ∧
    (∀ c : F, c ≠ 0 → ∀ u : Fin 4 → F, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F),
        ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, a i * x i ^ 2) ∧
    ∀ p q : F, p ≠ 0 → q ≠ 0 → IsEmpty (CliffordAlgebra.even (weightedSumSquares F a) ≃ₐ[F]
      Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F p 0 q))
  ∀ (K : Type) [Field K] [NeZero (2 : K)] [Countable K] (a : Fin 9 → K), E K a →
    let R := MvPolynomial (Fin 10) K
    let F := FractionRing R
    let f : K →+* F := (algebraMap R F).comp MvPolynomial.C
    E F (f ∘ a)

def H2 : Prop :=
  let W (F : Type) [Field F] (a d : Fin 9 → F) : Prop :=
    ∃ (c : F) (m r s : ℕ) (u : Fin m → Fin 4 → F) (v : Fin m → F),
      c ≠ 0 ∧ (∀ k j, u k j ≠ 0) ∧ (∀ k, v k ≠ 0) ∧
      ((weightedSumSquares F (Sum.elim d (fun i => -c * a i))).prod
        (weightedSumSquares F (fun p : Fin r × Bool => if p.2 then (1 : F) else -1))).Equivalent
      ((weightedSumSquares F (fun p : Fin m × (Fin 4 → Bool) =>
        v p.1 * ∏ j : Fin 4, if p.2 j then u p.1 j else 1)).prod
        (weightedSumSquares F (fun p : Fin s × Bool => if p.2 then (1 : F) else -1)))
  ∀ (K : Type) [Field K] [NeZero (2 : K)] [Countable K] (a : Fin 9 → K)
    (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
    let R := MvPolynomial (Fin 10) K
    let F := FractionRing R
    let ι := algebraMap R F
    let f : K →+* F := ι.comp MvPolynomial.C
    let x := fun j => ι (MvPolynomial.X j)
    let P := fun r : ℕ => ∑ j : Fin 10, if j.val < r then f (b j) * x j ^ 2 else 0
    let d := fun i : Fin 9 => f (b i.succ) * P i.succ.val * P (i.succ.val+1)
    ¬ W F (f ∘ a) d

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/reductions/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R3.lean#L338-L355 (via LTS Wiki)
lemma countable_polynomial (R : Type*) [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  let g : Polynomial R → List R :=
    fun p => (List.range (p.natDegree + 1)).map (fun k => p.coeff k)
  have hg : Function.Injective g := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length h
      simpa [g] using this
    ext k
    by_cases hk : k < p.natDegree + 1
    · have hk' : k < q.natDegree + 1 := by omega
      have hget := congrArg (fun l : List R => l[k]?) h
      simpa [g, hk, hk'] using hget
    · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, hq0]
  exact hg.countable

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/reductions/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R3.lean#L357-L364 (via LTS Wiki)
lemma countable_mvPolynomial_fin : ∀ (n : ℕ) (K : Type*) [CommSemiring K] [Countable K],
    Countable (MvPolynomial (Fin n) K)
  | 0, K, _, _ => (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toEquiv.injective.countable
  | n + 1, K, _, _ => by
      have _ : Countable (MvPolynomial (Fin n) K) := countable_mvPolynomial_fin n K
      have _ : Countable (Polynomial (MvPolynomial (Fin n) K)) :=
        countable_polynomial (MvPolynomial (Fin n) K)
      exact (MvPolynomial.finSuccEquiv K n).toEquiv.injective.countable

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/reductions/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R3.lean#L366-L375 (via LTS Wiki)
lemma countable_fractionRing (R : Type*) [CommRing R] [IsDomain R] [Countable R] :
    Countable (FractionRing R) := by
  let f : R × nonZeroDivisors R → FractionRing R :=
    fun p => IsLocalization.mk' (FractionRing R) p.1 p.2
  have hf : Function.Surjective f := fun z => by
    obtain ⟨p, hp⟩ := IsLocalization.surj (nonZeroDivisors R) z
    refine ⟨p, ?_⟩
    dsimp [f]
    rw [IsLocalization.mk'_eq_iff_eq_mul, hp]
  exact hf.countable

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/reductions/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R3.lean#L648-L662 (via LTS Wiki)
lemma anisotropic_ten_coeff_ne_zero {K : Type*} [Field K] (b : Fin 10 → K)
    (hb : ∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) :
    ∀ j : Fin 10, b j ≠ 0 := by
  classical
  intro j₀ hj₀
  let e : Fin 10 → K := Pi.single j₀ 1
  have hsum : (∑ j : Fin 10, b j * e j ^ 2) = 0 := by
    rw [Finset.sum_eq_single j₀]
    · simp [e, hj₀]
    · intro j _ hne
      simp [e, Pi.single_eq_of_ne hne]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  have h0 : e j₀ = 0 := congrFun (hb e hsum) j₀
  simp [e] at h0

lemma orthogonal_columns {F : Type} [Field F] (b x : Fin 10 → F) :
    let P := fun r : ℕ => ∑ j : Fin 10, if j.val < r then b j * x j ^ 2 else 0
    let d := fun i : Fin 9 => b i.succ * P i.succ.val * P (i.succ.val+1)
    ∃ M : Fin 10 → Fin 9 → F, ∀ i k, (∑ j, b j * M j i * M j k) =
      if i = k then d i else 0 := by
  intro P d
  let a := fun i : Fin 9 => -(b i.succ * x i.succ)
  let M := fun (j : Fin 10) (i : Fin 9) =>
    if j < i.succ then x j * a i else if j = i.succ then P j.val else 0
  have step (r : Fin 10) : P (r.val+1) = P r.val + b r * x r ^ 2 := by
    dsimp only [P]
    have he : b r * x r ^ 2 = ∑ j : Fin 10, if j = r then b j * x j ^ 2 else 0 :=
      (Fintype.sum_ite_eq' r (fun j => b j * x j ^ 2)).symm
    conv_rhs => rhs; rw [he]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> first | omega | ring
  have identity (i : Fin 9) (y : Fin 10 → F) :
      (∑ j, b j * M j i * y j) =
      (∑ j : Fin 10, if j < i.succ then b j * x j * y j else 0) * a i +
        b i.succ * P i.succ.val * y i.succ := by
    have he : b i.succ * P i.succ.val * y i.succ =
        ∑ j : Fin 10, if j = i.succ then b j * P j.val * y j else 0 :=
      (Fintype.sum_ite_eq' i.succ (fun j => b j * P j.val * y j)).symm
    conv_rhs => rhs; rw [he]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [M]
    split_ifs <;> first | omega | ring
  have pair (i k : Fin 9) (h : i ≤ k) :
      (∑ j, b j * M j i * M j k) =
      P i.succ.val * a k * a i + b i.succ * P i.succ.val * M i.succ k := by
    rw [identity i (fun j => M j k)]
    have eq : (∑ j : Fin 10, if j < i.succ then b j * x j * M j k else 0) =
        P i.succ.val * a k := by
      dsimp only [P]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j < i.succ
      · have hk : j < k.succ := lt_of_lt_of_le hj (Fin.succ_le_succ_iff.mpr h)
        rw [if_pos hj, if_pos (show j.val < i.succ.val from hj)]
        dsimp only [M]
        rw [if_pos hk]
        ring
      · rw [if_neg hj, if_neg (show ¬ j.val < i.succ.val from hj), zero_mul]
    rw [eq]
  have off (i k : Fin 9) (h : i < k) : (∑ j, b j * M j i * M j k) = 0 := by
    rw [pair i k h.le]
    have eq : M i.succ k = x i.succ * a k := if_pos (Fin.succ_lt_succ_iff.mpr h)
    rw [eq]
    dsimp only [a]
    ring
  refine ⟨M,?_⟩
  intro i k
  split_ifs with h
  · subst k
    rw [pair i i le_rfl]
    have eq : M i.succ i = P i.succ.val := by simp [M]
    rw [eq]
    dsimp only [d,a]
    rw [step]
    ring
  · rcases lt_or_gt_of_ne h with h | h
    · exact off i k h
    · rw [← off k i h]
      exact Finset.sum_congr rfl fun j _ => by ring

lemma prefix_nonzero {K : Type} [Field K] (b : Fin 10 → K) (hb : b 0 ≠ 0)
    (r : ℕ) (hr : 0 < r) :
    let R := MvPolynomial (Fin 10) K
    let F := FractionRing R
    let ι := algebraMap R F
    let f : K →+* F := ι.comp MvPolynomial.C
    let x := fun j => ι (MvPolynomial.X j)
    (∑ j : Fin 10, if j.val < r then f (b j) * x j ^ 2 else 0) ≠ 0 := by
  intro R F ι f x h
  let q : MvPolynomial (Fin 10) K := ∑ j : Fin 10, if j.val < r then
    MvPolynomial.C (b j) * MvPolynomial.X j ^ 2 else 0
  have hq : ι q = 0 := by
    simpa only [q, map_sum, apply_ite ι, map_mul, map_pow,
      map_zero, f, x, RingHom.comp_apply] using h
  have hq0 : q = 0 := (IsFractionRing.injective R F) (hq.trans (map_zero ι).symm)
  let y : Fin 10 → K := fun i => if i = 0 then 1 else 0
  have he : MvPolynomial.eval y q = b 0 := by
    dsimp only [q]
    rw [map_sum, Finset.sum_eq_single 0]
    · simp [y,hr]
    · intro j _ hj
      split_ifs <;> simp [y,hj]
    · simp
  rw [hq0,map_zero] at he
  exact hb he.symm


theorem main : H1 → H2 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R2.H1 := by
  intro hE hW K _ _ _ a ha b hb _
  let R := MvPolynomial (Fin 10) K
  let F := FractionRing R
  let ι := algebraMap R F
  let f : K →+* F := ι.comp MvPolynomial.C
  let x := fun j => ι (MvPolynomial.X j)
  let P := fun r : ℕ => ∑ j : Fin 10, if j.val < r then f (b j) * x j ^ 2 else 0
  let d := fun i : Fin 9 => f (b i.succ) * P i.succ.val * P (i.succ.val+1)
  have hP : ∀ r : ℕ, 0 < r → P r ≠ 0 :=
    prefix_nonzero b (anisotropic_ten_coeff_ne_zero b hb 0)
  have hR : Countable R := countable_mvPolynomial_fin 10 K
  have hF : Countable F := countable_fractionRing R
  obtain ⟨M,hM⟩ := orthogonal_columns (f ∘ b) x
  refine ⟨F,inferInstance,hF,f,d,M,?_,hM,hE K a ha,hW K a b hb⟩
  intro i
  have hi := anisotropic_ten_coeff_ne_zero b hb i.succ
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero_iff f f.injective).mpr hi)
    (hP _ (Nat.succ_pos i.val))) (hP _ (Nat.succ_pos _))

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R2_H1_R1
