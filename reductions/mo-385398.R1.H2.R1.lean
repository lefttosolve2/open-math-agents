import OMAReductions.R_mo_385398_R1

/-!
# Binomial expansion for the odd Vandermonde sum

The integer coefficient here involves only binomial factors and permutation signs.
The alternating monomial argument is from Max Alekseyev's answer to
https://mathoverflow.net/questions/385398. The sorted-exponents lemma below is
reused from the existing reduction mo-385398.R1.

Credit: @ihor-sokoliuk

Two permutations p and q give the original column exponents and resulting
monomial exponents. At each row the power h taken from the predecessor is
forced by their suffix sums. The first problem is to regroup that signed
expansion by its unused sets A,B. The second is to rule out cancellation
in a recurrence on pairs of finite sets, with no permutation or determinant.
In both problems F is iterated once per row, starting with weight one at
the empty pair. Each rank counts smaller unused entries and hence the
inversions initiated by taking a or b at this step.
-/

namespace OMA.R_mo_385398_R1_H2_R1

open Finset MvPolynomial OMA.S_mo_385398

private theorem exponents_are_perm {n : ℕ} (s : Fin n → ℕ)
    (hinj : Function.Injective s)
    (hsum : (∑ i : Fin n, s i) ≤ ∑ i : Fin n, (i : ℕ)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, s i = (σ i : ℕ) := by
  classical
  let values : Finset ℕ := Finset.univ.image s
  have hcard : values.card = n := by
    simp [values, Finset.card_image_of_injective _ hinj]
  let sorted := values.orderEmbOfFin hcard
  have lower : ∀ k (hk : k < n), k ≤ sorted ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      have hs : sorted ⟨k, hkn⟩ < sorted ⟨k+1, hk⟩ :=
        sorted.strictMono (by exact Nat.lt_succ_self k)
      have hi := ih hkn
      omega
  have hsorted_sum : (∑ i : Fin n, sorted i) = ∑ i : Fin n, s i := by
    have h₁ : (∑ i : Fin n, sorted i) = ∑ v ∈ values, v := by
      have hi := Finset.sum_image (f := id) (s := (Finset.univ : Finset (Fin n)))
        (g := (sorted : Fin n → ℕ)) sorted.injective.injOn
      rw [Finset.image_orderEmbOfFin_univ] at hi
      exact hi.symm
    exact h₁.trans (Finset.sum_image hinj.injOn)
  have hsorted (i : Fin n) : sorted i = (i : ℕ) := by
    by_contra hne
    have hlt : (∑ j : Fin n, (j : ℕ)) < ∑ j : Fin n, sorted j :=
      Finset.sum_lt_sum (fun j _ => lower j j.isLt)
        ⟨i, Finset.mem_univ _, by
          have hi := lower i i.isLt
          change (i : ℕ) ≤ sorted i at hi
          omega⟩
    rw [hsorted_sum] at hlt
    omega
  have hbound (i : Fin n) : s i < n := by
    have hm : s i ∈ values := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    let j := (values.orderIsoOfFin hcard).symm ⟨s i, hm⟩
    have hj : sorted j = s i := by
      change ((values.orderIsoOfFin hcard) j : ℕ) = s i
      exact congrArg Subtype.val ((values.orderIsoOfFin hcard).apply_symm_apply ⟨s i, hm⟩)
    rw [← hj, hsorted]
    exact j.isLt
  let f : Fin n → Fin n := fun i => ⟨s i, hbound i⟩
  have hf : Function.Injective f := fun i j h => hinj (congrArg Fin.val h)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun _ => rfl⟩

/-- Regroup the forced-carry binomial expansion by remaining sets. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k →
  let d := 2*k+1
  let rank := fun (A : Finset ℕ) (a : ℕ) => (A.filter (· < a)).card
  let F : ℕ → Finset ℕ → Finset ℕ → ℤ :=
    Nat.rec (motive := fun _ => Finset ℕ → Finset ℕ → ℤ)
      (fun _ _ => 1)
      (fun _ f A B =>
        let u := ∑ a ∈ A, a
        let v := ∑ b ∈ B, b
        let h := u - v
        if u < v then 0 else
          ∑ a ∈ A, ∑ b ∈ B,
            if h ≤ a ∧ a ≤ b + h then
              (-1 : ℤ) ^ (h + rank A a + rank B b) * (a.choose h : ℤ) *
                f (A.erase a) (B.erase b)
            else 0)
  (∑ p : Equiv.Perm (Fin d), (p.sign : ℤ) * ∑ q : Equiv.Perm (Fin d),
    let h := fun i : Fin d => (∑ j ∈ Ici i, (p j : ℕ)) - ∑ j ∈ Ici i, (q j : ℕ)
    let t : Fin d → ℕ := Fin.snoc (α := fun _ => ℕ) (fun i : Fin (2*k) => h i.succ) 0
    if h ∈ Fintype.piFinset (fun i => range ((p i : ℕ) + 1)) then
      ((0 : ℤ) ^ h 0 * ∏ i, (-1 : ℤ) ^ h i * ((p i : ℕ).choose (h i) : ℤ)) *
        (if ∀ i, (p i : ℕ) - h i + t i = (q i : ℕ) then (q.sign : ℤ) else 0)
    else 0) = F d (range d) (range d)

/-- Noncancellation of the signed two-set recurrence in odd dimensions. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k →
  let d := 2*k+1
  let rank := fun (A : Finset ℕ) (a : ℕ) => (A.filter (· < a)).card
  let F : ℕ → Finset ℕ → Finset ℕ → ℤ :=
    Nat.rec (motive := fun _ => Finset ℕ → Finset ℕ → ℤ)
      (fun _ _ => 1)
      (fun _ f A B =>
        let u := ∑ a ∈ A, a
        let v := ∑ b ∈ B, b
        let h := u - v
        if u < v then 0 else
          ∑ a ∈ A, ∑ b ∈ B,
            if h ≤ a ∧ a ≤ b + h then
              (-1 : ℤ) ^ (h + rank A a + rank B b) * (a.choose h : ℤ) *
                f (A.erase a) (B.erase b)
            else 0)
  F d (range d) (range d) ≠ 0

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_mo_385398_R1.H2 := by
  classical
  intro h₁ h₂ k hk
  let n := 2*k
  let prev {R : Type} [Zero R] (x : Fin (n+1) → R) : Fin (n+1) → R :=
    Fin.cons (α := fun _ => R) 0 (fun i : Fin n => x i.castSucc)

  let nextH (h : Fin (n+1) → ℕ) : Fin (n+1) → ℕ :=
    Fin.snoc (α := fun _ => ℕ) (fun i : Fin n => h i.succ) 0

  let exps (p : Equiv.Perm (Fin (n+1))) (h : Fin (n+1) → ℕ) (i : Fin (n+1)) : ℕ :=
    ((p i : ℕ) - h i) + nextH h i

  let choices (p : Equiv.Perm (Fin (n+1))) : Finset (Fin (n+1) → ℕ) :=
    Fintype.piFinset fun i => range ((p i : ℕ) + 1)

  let wt (p : Equiv.Perm (Fin (n+1))) (h : Fin (n+1) → ℕ) : ℤ :=
    (0 : ℤ) ^ h 0 * ∏ i, (-1 : ℤ) ^ h i * ((p i : ℕ).choose (h i) : ℤ)

  let score {d : ℕ} (s : Fin d → ℕ) : ℤ :=
    ∑ q : Equiv.Perm (Fin d), if ∀ i, s i = (q i : ℕ) then (q.sign : ℤ) else 0

  let coeffSum : ℤ :=
    ∑ p : Equiv.Perm (Fin (n+1)), (p.sign : ℤ) * ∑ h ∈ choices p, wt p h * score (exps p h)

  have prev_prod {R : Type} [CommRing R] (x : Fin (n+1) → R) (h : Fin (n+1) → ℕ) :
      (∏ i, prev x i ^ h i) = (0 : R) ^ h 0 * ∏ i, x i ^ nextH h i := by
    rw [Fin.prod_univ_succ (fun i => prev x i ^ h i),
        Fin.prod_univ_castSucc (fun i => x i ^ nextH h i)]
    simp [prev, nextH]

  have expand {R : Type} [CommRing R] (x : Fin (n+1) → R) (p : Equiv.Perm (Fin (n+1))) :
      (∏ i, (x i - prev x i) ^ (p i : ℕ)) =
      ∑ h ∈ choices p, (wt p h : R) * ∏ i, x i ^ exps p h i := by
    have term (i : Fin (n+1)) : (x i - prev x i) ^ (p i : ℕ) =
        ∑ j ∈ range ((p i : ℕ) + 1), ((-1 : R) ^ j * ((p i : ℕ).choose j : R)) *
          (prev x i ^ j * x i ^ ((p i : ℕ) - j)) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      apply sum_congr rfl
      intro j _
      rw [neg_pow]
      ring
    simp_rw [term]
    unfold choices
    rw [prod_univ_sum]
    apply sum_congr rfl
    intro h _
    simp only [prod_mul_distrib, prev_prod, wt, exps, pow_add]
    push_cast
    ring

  have exps_sum (p : Equiv.Perm (Fin (n+1))) (h : Fin (n+1) → ℕ) (hh : h ∈ choices p) :
      (∑ i, exps p h i) ≤ ∑ i : Fin (n+1), (i : ℕ) := by
    have hle : ∀ i, h i ≤ (p i : ℕ) := by
      simpa only [choices, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff] using hh
    have hn : (∑ i, nextH h i) ≤ ∑ i, h i := by
      rw [Fin.sum_univ_castSucc (nextH h), Fin.sum_univ_succ h]
      simp [nextH]
    simp only [exps, sum_add_distrib]
    refine (Nat.add_le_add_left hn _).trans ?_
    rw [← sum_add_distrib]
    simp_rw [Nat.sub_add_cancel (hle _)]
    exact (Equiv.sum_comp p (fun i : Fin (n+1) => (i : ℕ))).le

  have alt_powers {d : ℕ} (s : Fin d → ℕ)
      (hs : (∑ i, s i) ≤ ∑ i : Fin d, (i : ℕ)) :
      (∑ σ : Equiv.Perm (Fin d), (σ.sign : ℤ) * ∏ i, (X (σ i) : MvPolynomial (Fin d) ℚ) ^ s i) =
        (score s : MvPolynomial (Fin d) ℚ) * (Matrix.vandermonde (fun i : Fin d => (X i : MvPolynomial (Fin d) ℚ))).det := by
    have hdet : (∑ σ : Equiv.Perm (Fin d), (σ.sign : ℤ) * ∏ i, (X (σ i) : MvPolynomial (Fin d) ℚ) ^ s i) =
        (Matrix.of fun i j : Fin d => (X i : MvPolynomial (Fin d) ℚ) ^ s j).det := by
      simp [Matrix.det_apply']
    rw [hdet]
    by_cases hinj : Function.Injective s
    · obtain ⟨q, hq⟩ := exponents_are_perm s hinj hs
      have hscore : score s = (q.sign : ℤ) := by
        unfold score
        rw [sum_eq_single q]
        · simp [hq]
        · intro r _ hne
          apply if_neg
          intro hr
          apply hne
          exact Equiv.ext fun i => Fin.ext ((hr i).symm.trans (hq i))
        · simp
      have hm : (Matrix.of fun i j : Fin d => (X i : MvPolynomial (Fin d) ℚ) ^ s j) =
          (Matrix.vandermonde (fun i : Fin d => (X i : MvPolynomial (Fin d) ℚ))).submatrix id q := by
        ext i j
        simp [Matrix.vandermonde_apply, hq]
      rw [hscore, hm, Matrix.det_permute']
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin d, s i = s j ∧ i ≠ j := by
        by_contra! hc
        exact hinj (fun _ _ h => hc _ _ h)
      have hscore : score s = 0 := by
        apply sum_eq_zero
        intro q _
        apply if_neg
        intro hq
        exact hne (q.injective (Fin.ext ((hq i).symm.trans (hij.trans (hq j)))))
      rw [hscore, Int.cast_zero, zero_mul]
      exact Matrix.det_zero_of_column_eq hne (by intro l; simp [hij])

  let xx (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) : MvPolynomial (Fin (n+1)) ℚ := X (σ i)

  have diffs_prev (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
      diffs (n+1) σ i = xx σ i - prev (xx σ) i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [OMA.S_mo_385398.diffs, xx, prev]
    · simp [OMA.S_mo_385398.diffs, xx, prev]
      rfl

  have det_coeff (σ : Equiv.Perm (Fin (n+1))) :
      (Matrix.vandermonde (diffs (n+1) σ)).det =
      ∑ p : Equiv.Perm (Fin (n+1)), (p.sign : ℤ) *
        ∑ h ∈ choices p, (wt p h : MvPolynomial (Fin (n+1)) ℚ) * ∏ i, xx σ i ^ exps p h i := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply sum_congr rfl
    intro p _
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, diffs_prev, expand]

  have D_coeff : D (n+1) =
      (coeffSum : MvPolynomial (Fin (n+1)) ℚ) * (Matrix.vandermonde (fun i : Fin (n+1) => (X i : MvPolynomial (Fin (n+1)) ℚ))).det := by
    unfold D coeffSum
    simp_rw [det_coeff, Finset.mul_sum]
    push_cast
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro h hh
    rw [mul_assoc, mul_assoc, ← alt_powers _ (exps_sum p h hh), Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro σ _
    unfold xx
    ring

  let carry (p q : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) : ℕ :=
    (∑ j ∈ Ici i, (p j : ℕ)) - ∑ j ∈ Ici i, (q j : ℕ)

  have carry_unique (p q : Equiv.Perm (Fin (n+1))) (h : Fin (n+1) → ℕ)
      (hh : h ∈ choices p) (hq : ∀ i, exps p h i = (q i : ℕ)) : h = carry p q := by
    have hle : ∀ i, h i ≤ (p i : ℕ) := by
      simpa only [choices, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff] using hh
    have balance (i : Fin (n+1)) :
        h i + (∑ j ∈ Ici i, (q j : ℕ)) = ∑ j ∈ Ici i, (p j : ℕ) := by
      induction i using Fin.reverseInduction with
      | last =>
        have hl : Ici (Fin.last n) = {Fin.last n} := by
          ext j
          rw [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]
          omega
        rw [hl, sum_singleton, sum_singleton, ← hq]
        simp only [exps, nextH, Fin.snoc_last, add_zero]
        exact Nat.add_sub_of_le (hle _)
      | cast i ih =>
        have hs : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
          ext j
          rw [mem_Ici, mem_insert, mem_Ici, Fin.le_def, Fin.ext_iff, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
          omega
        have hn : i.castSucc ∉ Ici i.succ := by rw [mem_Ici, Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
        rw [hs, sum_insert hn, sum_insert hn, ← hq i.castSucc]
        simp only [exps, nextH, Fin.snoc_castSucc]
        rw [← add_assoc, ← add_assoc, Nat.add_sub_of_le (hle i.castSucc), add_assoc, ih]
    funext i
    unfold carry
    rw [← balance, Nat.add_sub_cancel]

  let pairSum : ℤ :=
    ∑ p : Equiv.Perm (Fin (n+1)), (p.sign : ℤ) * ∑ q : Equiv.Perm (Fin (n+1)),
      if carry p q ∈ choices p then
        wt p (carry p q) * (if ∀ i, exps p (carry p q) i = (q i : ℕ) then (q.sign : ℤ) else 0)
      else 0

  have coeffSum_eq_pairSum : coeffSum = pairSum := by
    unfold coeffSum pairSum score
    simp_rw [Finset.mul_sum]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    by_cases hm : carry p q ∈ choices p
    · rw [if_pos hm, sum_eq_single_of_mem (carry p q) hm]
      intro h hh hne
      rw [if_neg (fun he => hne (carry_unique p q h hh he))]
      simp
    · rw [if_neg hm, mul_zero]
      apply sum_eq_zero
      intro h hh
      rw [if_neg (fun he => hm (carry_unique p q h hh he ▸ hh))]
      simp
  apply (OMA.R_mo_385398_R1.nonzero_iff _).mp
  change D (n+1) ≠ 0
  rw [D_coeff, coeffSum_eq_pairSum]
  have hv : (Matrix.vandermonde (fun i : Fin (n+1) =>
      (X i : MvPolynomial (Fin (n+1)) ℚ))).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr MvPolynomial.X_injective
  apply mul_ne_zero _ hv
  exact_mod_cast (show pairSum ≠ 0 from ne_of_eq_of_ne (h₁ k hk) (h₂ k hk))

end OMA.R_mo_385398_R1_H2_R1
