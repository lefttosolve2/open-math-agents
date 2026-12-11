import OMAStatements.S_mo_442960

namespace OMA.P_mo_442960

open Polynomial PowerSeries OMA.S_mo_442960

/-! ### Basic Iterated Derivative & Truncation Lemmas -/

private lemma iter_deriv_zero {R : Type*} [CommRing R] (k : ℕ) :
    (Polynomial.derivative (R := R))^[k] (0 : R[X]) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Polynomial.derivative_zero, ih]

private lemma iter_deriv_eq_zero_of_lt {R : Type*} [CommRing R]
    (p : R[X]) (k : ℕ) (hk : p.natDegree < k) :
    (Polynomial.derivative (R := R))^[k] p = 0 := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C, iter_deriv_zero]
    · exact ih (Polynomial.derivative p) (by
        have hdeg := Polynomial.natDegree_derivative_lt h0
        omega)

private lemma iter_deriv_add {R : Type*} [CommRing R] (k : ℕ) (p q : R[X]) :
    (Polynomial.derivative (R := R))^[k] (p + q) =
      (Polynomial.derivative (R := R))^[k] p + (Polynomial.derivative (R := R))^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private lemma iter_deriv_smul {R : Type*} [CommRing R] (k : ℕ) (c : R) (p : R[X]) :
    (Polynomial.derivative (R := R))^[k] (c • p) =
      c • (Polynomial.derivative (R := R))^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

private lemma iter_deriv_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (k : ℕ) :
    (Polynomial.derivative (R := R))^[k] (∑ i ∈ s, f i) =
      ∑ i ∈ s, (Polynomial.derivative (R := R))^[k] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, iter_deriv_add, ih]

private lemma natDegree_iter_deriv_le {R : Type*} [CommRing R] (k : ℕ) (p : R[X]) :
    ((Polynomial.derivative (R := R))^[k] p).natDegree ≤ p.natDegree := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ 1)).trans ih

private lemma shefferOp_eq_sum_range {R : Type*} [CommRing R] (F : R⟦X⟧) (p : R[X])
    (N : ℕ) (hN : p.natDegree + 1 ≤ N) :
    shefferOp F p =
      ∑ k ∈ Finset.range N,
        (PowerSeries.coeff k F) • ((Polynomial.derivative (R := R))^[k] p) := by
  change ∑ k ∈ Finset.range (p.natDegree + 1),
      (PowerSeries.coeff k F) • ((Polynomial.derivative (R := R))^[k] p) = _
  refine Finset.sum_subset (Finset.range_mono hN) ?_
  intro k _ hk
  have hlt : p.natDegree < k := by
    simp only [Finset.mem_range, not_lt] at hk
    omega
  rw [iter_deriv_eq_zero_of_lt p k hlt, smul_zero]

private lemma natDegree_shefferOp_le {R : Type*} [CommRing R] (F : R⟦X⟧) (p : R[X]) :
    (shefferOp F p).natDegree ≤ p.natDegree := by
  change (∑ k ∈ Finset.range (p.natDegree + 1),
      (PowerSeries.coeff k F) • ((Polynomial.derivative (R := R))^[k] p)).natDegree ≤ p.natDegree
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k _ => ?_⟩
  exact (Polynomial.natDegree_smul_le _ _).trans (natDegree_iter_deriv_le k p)

/-! ### Part 1: Algebra Homomorphism & Shift-Invariance -/

private lemma shefferOp_one {R : Type*} [CommRing R] :
    shefferOp (1 : R⟦X⟧) = LinearMap.id := by
  apply LinearMap.ext
  intro p
  rw [shefferOp_eq_sum_range (1 : R⟦X⟧) p (p.natDegree + 1) le_rfl, Finset.sum_range_succ']
  have hzero : ∑ k ∈ Finset.range p.natDegree,
      (PowerSeries.coeff (k + 1) (1 : R⟦X⟧)) • ((Polynomial.derivative (R := R))^[k + 1] p) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k), zero_smul]
  rw [hzero, zero_add, PowerSeries.coeff_one, if_pos rfl, one_smul]
  rfl

private lemma shefferOp_mul {R : Type*} [CommRing R] (F G : R⟦X⟧) :
    shefferOp (F * G) = shefferOp F ∘ₗ shefferOp G := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply]
  set N := p.natDegree + 1
  have hFG : shefferOp (F * G) p =
      ∑ k ∈ Finset.range N,
        (PowerSeries.coeff k (F * G)) • ((Polynomial.derivative (R := R))^[k] p) :=
    shefferOp_eq_sum_range (F * G) p N le_rfl
  have hGdeg : (shefferOp G p).natDegree + 1 ≤ N :=
    Nat.add_le_add_right (natDegree_shefferOp_le G p) 1
  have hcomp : shefferOp F (shefferOp G p) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (PowerSeries.coeff i F * PowerSeries.coeff j G) •
          ((Polynomial.derivative (R := R))^[i + j] p) := by
    rw [shefferOp_eq_sum_range F (shefferOp G p) N hGdeg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [shefferOp_eq_sum_range G p N le_rfl, iter_deriv_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iter_deriv_smul, smul_smul, ← Function.iterate_add_apply]
  rw [hFG, hcomp]
  have hprod :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (PowerSeries.coeff i F * PowerSeries.coeff j G) •
          ((Polynomial.derivative (R := R))^[i + j] p)) =
      ∑ x ∈ Finset.range N ×ˢ Finset.range N,
        (PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G) •
          ((Polynomial.derivative (R := R))^[x.1 + x.2] p) :=
    (Finset.sum_product (Finset.range N) (Finset.range N) (fun x : ℕ × ℕ => (PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G) • ((Polynomial.derivative (R := R))^[x.1 + x.2] p))).symm
  rw [hprod]
  let S : Finset (ℕ × ℕ) := (Finset.range N).biUnion Finset.antidiagonal
  have hS_sub : S ⊆ Finset.range N ×ˢ Finset.range N := by
    intro x hx
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal] at hx
    rcases hx with ⟨k, hk, hsum⟩
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have hS_eq :
      ∑ x ∈ S, (PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G) •
          ((Polynomial.derivative (R := R))^[x.1 + x.2] p) =
      ∑ x ∈ Finset.range N ×ˢ Finset.range N,
        (PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G) •
          ((Polynomial.derivative (R := R))^[x.1 + x.2] p) := by
    refine Finset.sum_subset hS_sub fun x _ hxS => ?_
    have hge : p.natDegree < x.1 + x.2 := by
      by_contra hle
      apply hxS
      simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨x.1 + x.2, by omega, rfl⟩
    rw [iter_deriv_eq_zero_of_lt p (x.1 + x.2) hge, smul_zero]
  rw [← hS_eq]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) Finset.antidiagonal := by
    intro a _ b _ hab
    change Disjoint (Finset.antidiagonal a) (Finset.antidiagonal b)
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [Finset.mem_antidiagonal] at hxa hxb
    exact hab (hxa.symm.trans hxb)
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_antidiagonal.mp hx]

private lemma shefferOp_comm_deriv {R : Type*} [CommRing R] (F : R⟦X⟧) :
    shefferOp F ∘ₗ Polynomial.derivative (R := R) =
      Polynomial.derivative (R := R) ∘ₗ shefferOp F := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply]
  set N := p.natDegree + 1
  have hdp : (Polynomial.derivative p).natDegree + 1 ≤ N :=
    Nat.add_le_add_right ((Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ 1)) 1
  rw [shefferOp_eq_sum_range F (Polynomial.derivative p) N hdp,
    shefferOp_eq_sum_range F p N le_rfl, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

/-! ### Part 2: Graves–Pincherle–Lie Derivative & Grothendieck Order Bound -/

private lemma iter_deriv_X_mul {R : Type*} [CommRing R] (k : ℕ) (p : R[X]) :
    (Polynomial.derivative (R := R))^[k + 1] (Polynomial.X * p) =
      Polynomial.X * ((Polynomial.derivative (R := R))^[k + 1] p) +
        ((k + 1 : ℕ) : R) • ((Polynomial.derivative (R := R))^[k] p) := by
  induction k with
  | zero =>
    simp [Polynomial.derivative_mul, Polynomial.derivative_X, add_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, map_smul]
    simp only [← Function.iterate_succ_apply']
    rw [add_comm ((Polynomial.derivative (R := R))^[k + 1] p), add_assoc]
    congr 1
    rw [show ((k + 1 + 1 : ℕ) : R) = ((k + 1 : ℕ) : R) + 1 from Nat.cast_succ (k + 1),
      add_smul, one_smul, add_comm]

private lemma shefferOp_comm_mulLeft_X {R : Type*} [CommRing R] (F : R⟦X⟧) :
    shefferOp F ∘ₗ LinearMap.mulLeft R (Polynomial.X : R[X]) -
        LinearMap.mulLeft R (Polynomial.X : R[X]) ∘ₗ shefferOp F =
      shefferOp (PowerSeries.derivative R F) := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  set N := p.natDegree + 1
  have hXp : (Polynomial.X * p).natDegree + 1 ≤ N + 1 := by
    have h := Polynomial.natDegree_mul_le (p := (Polynomial.X : R[X])) (q := p)
    have hX : (Polynomial.X : R[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
    omega
  rw [shefferOp_eq_sum_range F (Polynomial.X * p) (N + 1) hXp,
    shefferOp_eq_sum_range F p (N + 1) (Nat.le_succ N),
    shefferOp_eq_sum_range (PowerSeries.derivative R F) p N le_rfl]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  have h0 : (PowerSeries.coeff 0 F) • ((Polynomial.derivative (R := R))^[0] (Polynomial.X * p)) -
      Polynomial.X * ((PowerSeries.coeff 0 F) • ((Polynomial.derivative (R := R))^[0] p)) = 0 := by
    simp [Algebra.mul_smul_comm]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iter_deriv_X_mul, smul_add, Algebra.mul_smul_comm, add_sub_cancel_left,
    PowerSeries.coeff_derivative, smul_smul, Nat.cast_add, Nat.cast_one, mul_comm]

private lemma isGrothendieckDiffOp_zero {R : Type*} [CommRing R]
    {A : Type*} [CommRing A] [Algebra R A] (n : ℕ) :
    IsGrothendieckDiffOp n (0 : A →ₗ[R] A) := by
  induction n with
  | zero =>
    intro a
    ext b
    simp
  | succ n ih =>
    intro a
    have h0 : (0 : A →ₗ[R] A) ∘ₗ LinearMap.mulLeft R a -
        LinearMap.mulLeft R a ∘ₗ (0 : A →ₗ[R] A) = 0 := by
      ext b
      simp
    rw [h0]
    exact ih

private lemma isGrothendieckDiffOp_succ {R : Type*} [CommRing R]
    {A : Type*} [CommRing A] [Algebra R A] {n : ℕ} {D : A →ₗ[R] A}
    (hD : IsGrothendieckDiffOp n D) :
    IsGrothendieckDiffOp (n + 1) D := by
  induction n generalizing D with
  | zero =>
    intro a
    have h0 : D ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ D = 0 :=
      sub_eq_zero.mpr (hD a)
    rw [h0]
    exact isGrothendieckDiffOp_zero 0
  | succ n ih =>
    intro a
    exact ih (hD a)

private lemma isGrothendieckDiffOp_mono {R : Type*} [CommRing R]
    {A : Type*} [CommRing A] [Algebra R A] {m n : ℕ} (hmn : m ≤ n) {D : A →ₗ[R] A}
    (hD : IsGrothendieckDiffOp m D) :
    IsGrothendieckDiffOp n D := by
  induction hmn with
  | refl => exact hD
  | step _ ih => exact isGrothendieckDiffOp_succ ih

private lemma isGrothendieckDiffOp_add {R : Type*} [CommRing R]
    {A : Type*} [CommRing A] [Algebra R A] {n : ℕ} {D₁ D₂ : A →ₗ[R] A}
    (h₁ : IsGrothendieckDiffOp n D₁) (h₂ : IsGrothendieckDiffOp n D₂) :
    IsGrothendieckDiffOp n (D₁ + D₂) := by
  induction n generalizing D₁ D₂ with
  | zero =>
    intro a
    ext b
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulLeft_apply]
    have e₁ := congrArg (fun f : A →ₗ[R] A => f b) (h₁ a)
    have e₂ := congrArg (fun f : A →ₗ[R] A => f b) (h₂ a)
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at e₁ e₂
    rw [e₁, e₂, mul_add]
  | succ n ih =>
    intro a
    have hcomm : (D₁ + D₂) ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ (D₁ + D₂) =
        (D₁ ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ D₁) +
          (D₂ ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ D₂) := by
      ext b
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.mulLeft_apply]
      ring
    rw [hcomm]
    exact ih (h₁ a) (h₂ a)

private lemma isGrothendieckDiffOp_smul {R : Type*} [CommRing R]
    {A : Type*} [CommRing A] [Algebra R A] {n : ℕ} (c : R) {D : A →ₗ[R] A}
    (hD : IsGrothendieckDiffOp n D) :
    IsGrothendieckDiffOp n (c • D) := by
  induction n generalizing D with
  | zero =>
    intro a
    ext b
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply]
    have e := congrArg (fun f : A →ₗ[R] A => f b) (hD a)
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at e
    rw [e, Algebra.mul_smul_comm]
  | succ n ih =>
    intro a
    have hcomm : (c • D) ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ (c • D) =
        c • (D ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ D) := by
      ext b
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.mulLeft_apply, smul_sub, Algebra.mul_smul_comm]
    rw [hcomm]
    exact ih (hD a)

private lemma isGrothendieckDiffOp_sum {R : Type*} [CommRing R]
    {A : Type*} [CommRing A] [Algebra R A] {ι : Type*} (s : Finset ι)
    (f : ι → (A →ₗ[R] A)) (n : ℕ) (hf : ∀ i ∈ s, IsGrothendieckDiffOp n (f i)) :
    IsGrothendieckDiffOp n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isGrothendieckDiffOp_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isGrothendieckDiffOp_add
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isGrothendieckDiffOp_comp {R : Type*} [CommRing R]
    {A : Type*} [CommRing A] [Algebra R A] :
    ∀ (s m n : ℕ), m + n = s → ∀ {D₁ D₂ : A →ₗ[R] A},
      IsGrothendieckDiffOp m D₁ → IsGrothendieckDiffOp n D₂ →
        IsGrothendieckDiffOp (m + n) (D₁ ∘ₗ D₂) := by
  intro s
  induction s with
  | zero =>
    intro m n hmn D₁ D₂ h₁ h₂
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn
    intro a
    ext b
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    have e₂ := congrArg (fun f : A →ₗ[R] A => f b) (h₂ a)
    have e₁ := congrArg (fun f : A →ₗ[R] A => f (D₂ b)) (h₁ a)
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at e₁ e₂
    rw [e₂, e₁]
  | succ s ih =>
    intro m n hmn D₁ D₂ h₁ h₂
    have hcomm : ∀ a : A,
        (D₁ ∘ₗ D₂) ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ (D₁ ∘ₗ D₂) =
        (D₁ ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ D₁) ∘ₗ D₂ +
          D₁ ∘ₗ (D₂ ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ D₂) := by
      intro a
      ext b
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.mulLeft_apply, map_sub, sub_add_sub_cancel']
    cases m with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        rw [Nat.zero_add]
        intro a
        rw [hcomm a]
        have hleft : D₁ ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ D₁ = 0 :=
          sub_eq_zero.mpr (h₁ a)
        rw [hleft, LinearMap.zero_comp, zero_add]
        simpa [Nat.zero_add] using ih 0 n (by omega) h₁ (h₂ a)
    | succ m =>
      cases n with
      | zero =>
        rw [Nat.add_zero]
        intro a
        rw [hcomm a]
        have hright : D₂ ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ D₂ = 0 :=
          sub_eq_zero.mpr (h₂ a)
        rw [hright, LinearMap.comp_zero, add_zero]
        simpa [Nat.add_zero] using ih m 0 (by omega) (h₁ a) h₂
      | succ n =>
        rw [Nat.succ_add]
        intro a
        rw [hcomm a]
        have hA : IsGrothendieckDiffOp (m + (n + 1))
            ((D₁ ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ D₁) ∘ₗ D₂) :=
          ih m (n + 1) (by omega) (h₁ a) h₂
        have hB : IsGrothendieckDiffOp ((m + 1) + n)
            (D₁ ∘ₗ (D₂ ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ D₂)) :=
          ih (m + 1) n (by omega) h₁ (h₂ a)
        have hB' : IsGrothendieckDiffOp (m + (n + 1))
            (D₁ ∘ₗ (D₂ ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ D₂)) := by
          have heq : (m + 1) + n = m + (n + 1) := by omega
          rwa [heq] at hB
        exact isGrothendieckDiffOp_add hA hB'

private lemma isGrothendieckDiffOp_deriv {R : Type*} [CommRing R] :
    IsGrothendieckDiffOp 1 (Polynomial.derivative (R := R)) := by
  intro a b
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    Polynomial.derivative_mul]
  ring

private lemma isGrothendieckDiffOp_iter_deriv {R : Type*} [CommRing R] (k : ℕ) :
    IsGrothendieckDiffOp k ((Polynomial.derivative (R := R)) ^ k) := by
  induction k with
  | zero =>
    intro a
    apply LinearMap.ext
    intro p
    simp
  | succ k ih =>
    rw [pow_succ']
    have hcomp := isGrothendieckDiffOp_comp (1 + k) 1 k rfl isGrothendieckDiffOp_deriv ih
    rwa [add_comm] at hcomp

private lemma pow_deriv_apply {R : Type*} [CommRing R] (k : ℕ) (p : R[X]) :
    ((Polynomial.derivative (R := R)) ^ k) p = (Polynomial.derivative (R := R))^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']

private lemma isGrothendieckDiffOp_shefferOp_poly {R : Type*} [CommRing R]
    (n : ℕ) (P : R[X]) (hP : P.natDegree ≤ n) :
    IsGrothendieckDiffOp n (shefferOp (P : R⟦X⟧)) := by
  have heq : shefferOp (P : R⟦X⟧) =
      ∑ k ∈ Finset.range (n + 1), (P.coeff k) • ((Polynomial.derivative (R := R)) ^ k) := by
    apply LinearMap.ext
    intro p
    set N := max (n + 1) (p.natDegree + 1)
    rw [shefferOp_eq_sum_range (P : R⟦X⟧) p N (le_max_right _ _)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, pow_deriv_apply, Polynomial.coeff_coe]
    symm
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) ?_
    intro k _ hk
    have hlt : P.natDegree < k := by
      simp only [Finset.mem_range, not_lt] at hk
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_smul]
  rw [heq]
  refine isGrothendieckDiffOp_sum _ _ n fun k hk => ?_
  have hkn : k ≤ n := by
    simp only [Finset.mem_range] at hk
    omega
  exact isGrothendieckDiffOp_smul (P.coeff k)
    (isGrothendieckDiffOp_mono hkn (isGrothendieckDiffOp_iter_deriv k))

/-! ### Part 3: Strict Appell–Sheffer Sequences & Umbral Inversion -/

private theorem part3 {R : Type*} [CommRing R] (A : R⟦X⟧) (hA : PowerSeries.constantCoeff A = 1) :
    let Ainv : R⟦X⟧ := PowerSeries.invOfUnit A 1
    let L : R[X] →ₗ[R] R[X] := Polynomial.derivative (R := R)
    let R_op : R[X] →ₗ[R] R[X] :=
      shefferOp A ∘ₗ LinearMap.mulLeft R (Polynomial.X : R[X]) ∘ₗ shefferOp Ainv
    (∀ n : ℕ, L (shefferOp A (Polynomial.X ^ (n + 1))) =
      ((n + 1 : ℕ) : R) • shefferOp A (Polynomial.X ^ n)) ∧
    L (shefferOp A 1) = 0 ∧
    (∀ n : ℕ, R_op (shefferOp A (Polynomial.X ^ n)) =
      shefferOp A (Polynomial.X ^ (n + 1))) ∧
    R_op = LinearMap.mulLeft R (Polynomial.X : R[X]) +
      shefferOp (PowerSeries.derivative R A * Ainv) ∧
    (∀ h : R⟦X⟧,
      shefferOp h ∘ₗ R_op - R_op ∘ₗ shefferOp h =
        shefferOp (PowerSeries.derivative R h)) ∧
    shefferOp A ∘ₗ shefferOp Ainv = LinearMap.id ∧
    shefferOp Ainv ∘ₗ shefferOp A = LinearMap.id := by
  intro Ainv L R_op
  have hmul_right : A * Ainv = 1 := PowerSeries.mul_invOfUnit A 1 (by simpa using hA)
  have hmul_left : Ainv * A = 1 := PowerSeries.invOfUnit_mul A 1 (by simpa using hA)
  have hcomp_right : shefferOp A ∘ₗ shefferOp Ainv = LinearMap.id := by
    rw [← shefferOp_mul, hmul_right, shefferOp_one]
  have hcomp_left : shefferOp Ainv ∘ₗ shefferOp A = LinearMap.id := by
    rw [← shefferOp_mul, hmul_left, shefferOp_one]
  have hR_eq : R_op = LinearMap.mulLeft R (Polynomial.X : R[X]) +
      shefferOp (PowerSeries.derivative R A * Ainv) := by
    have hpinch : shefferOp A ∘ₗ LinearMap.mulLeft R (Polynomial.X : R[X]) =
        LinearMap.mulLeft R (Polynomial.X : R[X]) ∘ₗ shefferOp A +
          shefferOp (PowerSeries.derivative R A) :=
      eq_add_of_sub_eq' (shefferOp_comm_mulLeft_X A)
    calc R_op
        = (shefferOp A ∘ₗ LinearMap.mulLeft R (Polynomial.X : R[X])) ∘ₗ shefferOp Ainv := rfl
      _ = (LinearMap.mulLeft R (Polynomial.X : R[X]) ∘ₗ shefferOp A +
            shefferOp (PowerSeries.derivative R A)) ∘ₗ shefferOp Ainv := by rw [hpinch]
      _ = LinearMap.mulLeft R (Polynomial.X : R[X]) ∘ₗ (shefferOp A ∘ₗ shefferOp Ainv) +
            (shefferOp (PowerSeries.derivative R A) ∘ₗ shefferOp Ainv) := by
          rw [LinearMap.add_comp, LinearMap.comp_assoc]
      _ = LinearMap.mulLeft R (Polynomial.X : R[X]) +
            shefferOp (PowerSeries.derivative R A * Ainv) := by
          rw [hcomp_right, LinearMap.comp_id, ← shefferOp_mul]
  refine ⟨?_, ?_, ?_, hR_eq, ?_, hcomp_right, hcomp_left⟩
  · intro n
    have hcomm := congrArg (fun f : R[X] →ₗ[R] R[X] => f (Polynomial.X ^ (n + 1)))
      (shefferOp_comm_deriv A).symm
    simp only [LinearMap.comp_apply] at hcomm
    rw [show L (shefferOp A (Polynomial.X ^ (n + 1))) =
        shefferOp A (Polynomial.derivative (Polynomial.X ^ (n + 1))) from hcomm]
    rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel, ← Polynomial.smul_eq_C_mul, map_smul]
  · have hcomm := congrArg (fun f : R[X] →ₗ[R] R[X] => f (1 : R[X]))
      (shefferOp_comm_deriv A).symm
    simp only [LinearMap.comp_apply] at hcomm
    rw [show L (shefferOp A 1) = shefferOp A (Polynomial.derivative (1 : R[X])) from hcomm,
      Polynomial.derivative_one, map_zero]
  · intro n
    have h1 : R_op (shefferOp A (Polynomial.X ^ n)) =
        shefferOp A (Polynomial.X * ((shefferOp Ainv ∘ₗ shefferOp A) (Polynomial.X ^ n))) := by
      simp only [R_op, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [h1, hcomp_left, LinearMap.id_apply, ← pow_succ']
  · intro h
    rw [hR_eq, LinearMap.comp_add, LinearMap.add_comp]
    have hcomm_op : shefferOp h ∘ₗ shefferOp (PowerSeries.derivative R A * Ainv) =
        shefferOp (PowerSeries.derivative R A * Ainv) ∘ₗ shefferOp h := by
      rw [← shefferOp_mul, ← shefferOp_mul, mul_comm]
    rw [hcomm_op, add_sub_add_right_eq_sub, shefferOp_comm_mulLeft_X]

end OMA.P_mo_442960

theorem OMA.solution : type_of% @OMA.S_mo_442960.main := fun _ _ =>
  ⟨⟨OMA.P_mo_442960.shefferOp_one,
    OMA.P_mo_442960.shefferOp_mul,
    OMA.P_mo_442960.shefferOp_comm_deriv⟩,
   ⟨OMA.P_mo_442960.shefferOp_comm_mulLeft_X,
    OMA.P_mo_442960.isGrothendieckDiffOp_shefferOp_poly⟩,
   fun A hA => OMA.P_mo_442960.part3 A hA⟩
