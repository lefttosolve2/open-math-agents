import OMAStatements.S_mo_440976

/-!
# Proof of `mo-440976`: Multiplicative Invariants of Non-Reduced Root Systems (`BC_n`)

1. **Part 1 (`P(BC_n) = ℤⁿ ⊊ P(B_n)`)**: Evaluates the coroot divisibility condition directly on
   the short, medium, and doubled roots `±e_i, ±e_i ± e_j, ±2e_i`.
2. **Part 2 (Bourbaki multiplicative invariant theorem for `BC_n`)**:
   - Proves the `W(BC_n)`-orbit characterization of `fundOrbitSum R n k` and its invariance.
   - Proves that `evalFund` is a ring homomorphism (`polyOne`, `+`, `polyMul`) into `R[ℤⁿ]^{W(BC_n)}`.
   - Uses the lexicographic order on `Fin n → ℤ` together with the unique dominant leading weight
     `domWeight e = ∑ k, e_k ω_k` of each `evalMonomial R e` to prove both injectivity and
     surjectivity onto `IsWeylInvariant` over any commutative ring `R` via finite-box `Nat`
     induction.
3. **Part 3 (Richardson sublattice obstruction on `L_even ⊊ P(BC_3)`)**: Uses the parity
   characterization `InEvenSublattice (evalFund p) ↔ ∀ e, p e ≠ 0 → 2 ∣ (e 0 + e 2)` and
   lex-maximum monomial degree counting in `K[T_0, T_1, T_2]` to prove `w² = u v`, `w ∤ u`,
   `w ∤ v`, and irreducibility of `w` in `K[L_even]^{W(BC_3)}`.
-/

namespace OMA.P_mo_440976

open OMA.S_mo_440976

universe u

section Part1

private lemma sum_mul_stdIntVec (n : ℕ) (v : Fin n → ℤ) (i : Fin n) :
    ∑ j : Fin n, v j * stdIntVec n i j = v i := by
  simp only [stdIntVec, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

private lemma sum_stdIntVec_sq (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, stdIntVec n i j * stdIntVec n i j = 1 := by
  rw [sum_mul_stdIntVec]
  simp [stdIntVec]

private lemma sum_stdIntVec_mul_ne (n : ℕ) {i k : Fin n} (hne : i ≠ k) :
    ∑ j : Fin n, stdIntVec n i j * stdIntVec n k j = 0 := by
  rw [sum_mul_stdIntVec]
  simp [stdIntVec, hne.symm]

private lemma part1_weight_lattice (n : ℕ) (hn : 1 ≤ n) :
    (∀ v : Fin n → ℤ, IsHalfIntegralWeight n (IsRootBC n) v ↔ ∀ i, 2 ∣ v i) ∧
    IsHalfIntegralWeight n (IsRootB n) (fun _ => 1) ∧
    ¬ IsHalfIntegralWeight n (IsRootBC n) (fun _ => 1) := by
  have hiff : ∀ v : Fin n → ℤ, IsHalfIntegralWeight n (IsRootBC n) v ↔ ∀ i, 2 ∣ v i := by
    intro v
    constructor
    · intro hv i
      let α : Fin n → ℤ := fun j => 2 * stdIntVec n i j
      have hα : IsRootBC n α := Or.inr ⟨i, false, rfl⟩
      have hdvd := hv α hα
      have hnorm : ∑ j : Fin n, α j * α j = 4 := by
        have h1 : ∀ j : Fin n, α j * α j = 4 * (stdIntVec n i j * stdIntVec n i j) := by
          intro j; dsimp only [α]; rw [mul_mul_mul_comm]; rfl
        simp_rw [h1, ← Finset.mul_sum, sum_stdIntVec_sq]
        simp
      have hdot : ∑ j : Fin n, v j * α j = 2 * v i := by
        have h1 : ∀ j : Fin n, v j * α j = 2 * (v j * stdIntVec n i j) := by
          intro j; dsimp only [α]; rw [mul_left_comm]
        simp_rw [h1, ← Finset.mul_sum, sum_mul_stdIntVec]
      rw [hnorm, hdot] at hdvd
      rcases hdvd with ⟨q, hq⟩
      exact ⟨q, by omega⟩
    · intro heven α hα
      rcases hα with (⟨i, s, rfl⟩ | ⟨i, k, s₁, s₂, hne, rfl⟩) | ⟨i, s, rfl⟩
      · have hnorm : ∑ j : Fin n,
            (if s then -stdIntVec n i j else stdIntVec n i j) *
            (if s then -stdIntVec n i j else stdIntVec n i j) = 1 := by
          cases s
          · simpa using sum_stdIntVec_sq n i
          · simp only [↓reduceIte, neg_mul_neg]
            exact sum_stdIntVec_sq n i
        rw [hnorm]
        exact one_dvd _
      · have hnorm : ∑ j : Fin n,
            ((if s₁ then -stdIntVec n i j else stdIntVec n i j) +
             (if s₂ then -stdIntVec n k j else stdIntVec n k j)) *
            ((if s₁ then -stdIntVec n i j else stdIntVec n i j) +
             (if s₂ then -stdIntVec n k j else stdIntVec n k j)) = 2 := by
          have hterm : ∀ j : Fin n,
              ((if s₁ then -stdIntVec n i j else stdIntVec n i j) +
               (if s₂ then -stdIntVec n k j else stdIntVec n k j)) *
              ((if s₁ then -stdIntVec n i j else stdIntVec n i j) +
               (if s₂ then -stdIntVec n k j else stdIntVec n k j)) =
              stdIntVec n i j * stdIntVec n i j + stdIntVec n k j * stdIntVec n k j +
              2 * ((if s₁ then -stdIntVec n i j else stdIntVec n i j) *
                   (if s₂ then -stdIntVec n k j else stdIntVec n k j)) := by
            intro j
            set a := if s₁ then -stdIntVec n i j else stdIntVec n i j
            set b := if s₂ then -stdIntVec n k j else stdIntVec n k j
            have ha2 : a * a = stdIntVec n i j * stdIntVec n i j := by cases s₁ <;> simp [a]
            have hb2 : b * b = stdIntVec n k j * stdIntVec n k j := by cases s₂ <;> simp [b]
            rw [← ha2, ← hb2, add_mul, mul_add, mul_add, two_mul, mul_comm b a]; omega
          simp_rw [hterm, Finset.sum_add_distrib, sum_stdIntVec_sq]
          have hcross : ∑ j : Fin n,
              (if s₁ then -stdIntVec n i j else stdIntVec n i j) *
              (if s₂ then -stdIntVec n k j else stdIntVec n k j) = 0 := by
            cases s₁ <;> cases s₂ <;>
              simp [Finset.sum_neg_distrib, sum_stdIntVec_mul_ne n hne]
          rw [← Finset.mul_sum, hcross]
          simp
        rw [hnorm]
        have hdot : ∑ j : Fin n, v j *
            ((if s₁ then -stdIntVec n i j else stdIntVec n i j) +
             (if s₂ then -stdIntVec n k j else stdIntVec n k j)) =
            (if s₁ then -v i else v i) + (if s₂ then -v k else v k) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · cases s₁ <;> simp [Finset.sum_neg_distrib, sum_mul_stdIntVec]
          · cases s₂ <;> simp [Finset.sum_neg_distrib, sum_mul_stdIntVec]
        rw [hdot]
        rcases heven i with ⟨qi, hqi⟩
        rcases heven k with ⟨qk, hqk⟩
        cases s₁ <;> cases s₂ <;> simp only [↓reduceIte, Bool.false_eq_true]
        · exact ⟨qi + qk, by omega⟩
        · exact ⟨qi - qk, by omega⟩
        · exact ⟨-qi + qk, by omega⟩
        · exact ⟨-qi - qk, by omega⟩
      · have hnorm : ∑ j : Fin n,
            (if s then -(2 * stdIntVec n i j) else 2 * stdIntVec n i j) *
            (if s then -(2 * stdIntVec n i j) else 2 * stdIntVec n i j) = 4 := by
          have h1 : ∀ j : Fin n,
              (if s then -(2 * stdIntVec n i j) else 2 * stdIntVec n i j) *
              (if s then -(2 * stdIntVec n i j) else 2 * stdIntVec n i j) =
              4 * (stdIntVec n i j * stdIntVec n i j) := by
            intro j; cases s <;> simp only [↓reduceIte, Bool.false_eq_true, neg_mul_neg] <;> rw [mul_mul_mul_comm] <;> rfl
          simp_rw [h1, ← Finset.mul_sum, sum_stdIntVec_sq]
          simp
        rw [hnorm]
        have hdot : ∑ j : Fin n, v j *
            (if s then -(2 * stdIntVec n i j) else 2 * stdIntVec n i j) =
            if s then -(2 * v i) else 2 * v i := by
          cases s
          · have h1 : ∀ j : Fin n, v j * (2 * stdIntVec n i j) = 2 * (v j * stdIntVec n i j) :=
              fun j => by rw [mul_left_comm]
            simp only [Bool.false_eq_true, ↓reduceIte]
            simp_rw [h1, ← Finset.mul_sum, sum_mul_stdIntVec]
          · have h1 : ∀ j : Fin n, v j * -(2 * stdIntVec n i j) = -2 * (v j * stdIntVec n i j) :=
              fun j => by rw [mul_neg, neg_mul, mul_left_comm]
            simp only [↓reduceIte]
            simp_rw [h1, ← Finset.mul_sum, sum_mul_stdIntVec]
            rw [neg_mul]
        rw [hdot]
        rcases heven i with ⟨qi, hqi⟩
        cases s <;> simp only [↓reduceIte, Bool.false_eq_true]
        · exact ⟨qi, by omega⟩
        · exact ⟨-qi, by omega⟩
  refine ⟨hiff, ?_, ?_⟩
  · intro α hα
    rcases hα with ⟨i, s, rfl⟩ | ⟨i, k, s₁, s₂, hne, rfl⟩
    · have hnorm : ∑ j : Fin n,
          (if s then -stdIntVec n i j else stdIntVec n i j) *
          (if s then -stdIntVec n i j else stdIntVec n i j) = 1 := by
        cases s
        · simpa using sum_stdIntVec_sq n i
        · simp only [↓reduceIte, neg_mul_neg]
          exact sum_stdIntVec_sq n i
      rw [hnorm]
      exact one_dvd _
    · have hnorm : ∑ j : Fin n,
          ((if s₁ then -stdIntVec n i j else stdIntVec n i j) +
           (if s₂ then -stdIntVec n k j else stdIntVec n k j)) *
          ((if s₁ then -stdIntVec n i j else stdIntVec n i j) +
           (if s₂ then -stdIntVec n k j else stdIntVec n k j)) = 2 := by
        have hterm : ∀ j : Fin n,
            ((if s₁ then -stdIntVec n i j else stdIntVec n i j) +
             (if s₂ then -stdIntVec n k j else stdIntVec n k j)) *
            ((if s₁ then -stdIntVec n i j else stdIntVec n i j) +
             (if s₂ then -stdIntVec n k j else stdIntVec n k j)) =
            stdIntVec n i j * stdIntVec n i j + stdIntVec n k j * stdIntVec n k j +
            2 * ((if s₁ then -stdIntVec n i j else stdIntVec n i j) *
                 (if s₂ then -stdIntVec n k j else stdIntVec n k j)) := by
          intro j
          set a := if s₁ then -stdIntVec n i j else stdIntVec n i j
          set b := if s₂ then -stdIntVec n k j else stdIntVec n k j
          have ha2 : a * a = stdIntVec n i j * stdIntVec n i j := by cases s₁ <;> simp [a]
          have hb2 : b * b = stdIntVec n k j * stdIntVec n k j := by cases s₂ <;> simp [b]
          rw [← ha2, ← hb2, add_mul, mul_add, mul_add, two_mul, mul_comm b a]; omega
        simp_rw [hterm, Finset.sum_add_distrib, sum_stdIntVec_sq]
        have hcross : ∑ j : Fin n,
            (if s₁ then -stdIntVec n i j else stdIntVec n i j) *
            (if s₂ then -stdIntVec n k j else stdIntVec n k j) = 0 := by
          cases s₁ <;> cases s₂ <;>
            simp [Finset.sum_neg_distrib, sum_stdIntVec_mul_ne n hne]
        rw [← Finset.mul_sum, hcross]
        simp
      rw [hnorm]
      have hdot : ∑ j : Fin n, (1 : ℤ) *
          ((if s₁ then -stdIntVec n i j else stdIntVec n i j) +
           (if s₂ then -stdIntVec n k j else stdIntVec n k j)) =
          (if s₁ then -(1 : ℤ) else 1) + (if s₂ then -(1 : ℤ) else 1) := by
        simp_rw [one_mul, Finset.sum_add_distrib]
        congr 1
        · cases s₁
          · simpa using sum_mul_stdIntVec n (fun _ => 1) i
          · simp [Finset.sum_neg_distrib]
            simpa using sum_mul_stdIntVec n (fun _ => 1) i
        · cases s₂
          · simpa using sum_mul_stdIntVec n (fun _ => 1) k
          · simp [Finset.sum_neg_distrib]
            simpa using sum_mul_stdIntVec n (fun _ => 1) k
      rw [hdot]
      cases s₁ <;> cases s₂ <;> decide
  · intro h
    have h0 := (hiff (fun _ => 1)).mp h ⟨0, by omega⟩
    rcases h0 with ⟨q, hq⟩
    omega

end Part1

section LaurentAlgebra

private lemma laurentMul_single {R : Type u} [CommRing R] {n : ℕ}
    (μ ν : Fin n → ℤ) (a b : R) :
    laurentMul (Finsupp.single μ a) (Finsupp.single ν b) =
      Finsupp.single (μ + ν) (a * b) := by
  unfold laurentMul
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]
    simp
  · simp

private lemma laurentMul_zero_left {R : Type u} [CommRing R] {n : ℕ}
    (g : (Fin n → ℤ) →₀ R) : laurentMul 0 g = 0 := by
  unfold laurentMul
  exact Finsupp.sum_zero_index

private lemma laurentMul_zero_right {R : Type u} [CommRing R] {n : ℕ}
    (f : (Fin n → ℤ) →₀ R) : laurentMul f 0 = 0 := by
  unfold laurentMul
  simp [Finsupp.sum_zero_index]

private lemma laurentMul_add_left {R : Type u} [CommRing R] {n : ℕ}
    (f₁ f₂ g : (Fin n → ℤ) →₀ R) :
    laurentMul (f₁ + f₂) g = laurentMul f₁ g + laurentMul f₂ g := by
  unfold laurentMul
  rw [Finsupp.sum_add_index']
  · intro μ; simp
  · intro μ a₁ a₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun ν _ => ?_
    rw [add_mul, Finsupp.single_add]

private lemma laurentMul_add_right {R : Type u} [CommRing R] {n : ℕ}
    (f g₁ g₂ : (Fin n → ℤ) →₀ R) :
    laurentMul f (g₁ + g₂) = laurentMul f g₁ + laurentMul f g₂ := by
  unfold laurentMul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [Finsupp.sum_add_index']
  · intro ν; simp
  · intro ν b₁ b₂; rw [mul_add, Finsupp.single_add]

private lemma laurentMul_sub_left {R : Type u} [CommRing R] {n : ℕ}
    (f₁ f₂ g : (Fin n → ℤ) →₀ R) :
    laurentMul (f₁ - f₂) g = laurentMul f₁ g - laurentMul f₂ g := by
  apply eq_sub_of_add_eq
  rw [← laurentMul_add_left, sub_add_cancel]

private lemma laurentMul_one_left {R : Type u} [CommRing R] {n : ℕ}
    (f : (Fin n → ℤ) →₀ R) : laurentMul laurentOne f = f := by
  induction f using Finsupp.induction_linear with
  | zero => exact laurentMul_zero_right _
  | add f₁ f₂ ih₁ ih₂ => rw [laurentMul_add_right, ih₁, ih₂]
  | single μ a =>
    unfold laurentOne
    rw [laurentMul_single, zero_add, one_mul]

private lemma laurentMul_one_right {R : Type u} [CommRing R] {n : ℕ}
    (f : (Fin n → ℤ) →₀ R) : laurentMul f laurentOne = f := by
  induction f using Finsupp.induction_linear with
  | zero => exact laurentMul_zero_left _
  | add f₁ f₂ ih₁ ih₂ => rw [laurentMul_add_left, ih₁, ih₂]
  | single μ a =>
    unfold laurentOne
    rw [laurentMul_single, add_zero, mul_one]

private lemma laurentMul_comm {R : Type u} [CommRing R] {n : ℕ}
    (f g : (Fin n → ℤ) →₀ R) : laurentMul f g = laurentMul g f := by
  induction f using Finsupp.induction_linear with
  | zero => rw [laurentMul_zero_left, laurentMul_zero_right]
  | add f₁ f₂ ih₁ ih₂ => rw [laurentMul_add_left, laurentMul_add_right, ih₁, ih₂]
  | single μ a =>
    induction g using Finsupp.induction_linear with
    | zero => rw [laurentMul_zero_right, laurentMul_zero_left]
    | add g₁ g₂ ih₁ ih₂ => rw [laurentMul_add_right, laurentMul_add_left, ih₁, ih₂]
    | single ν b => rw [laurentMul_single, laurentMul_single, add_comm, mul_comm]

private lemma laurentMul_assoc {R : Type u} [CommRing R] {n : ℕ}
    (f g h : (Fin n → ℤ) →₀ R) :
    laurentMul (laurentMul f g) h = laurentMul f (laurentMul g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [laurentMul_zero_left]
  | add f₁ f₂ ih₁ ih₂ => simp [laurentMul_add_left, ih₁, ih₂]
  | single μ a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [laurentMul_zero_left, laurentMul_zero_right]
    | add g₁ g₂ ih₁ ih₂ => simp [laurentMul_add_left, laurentMul_add_right, ih₁, ih₂]
    | single ν b =>
      induction h using Finsupp.induction_linear with
      | zero => simp [laurentMul_zero_right]
      | add h₁ h₂ ih₁ ih₂ => simp [laurentMul_add_right, ih₁, ih₂]
      | single τ c => simp [laurentMul_single, add_assoc, mul_assoc]

private lemma laurentPow_add {R : Type u} [CommRing R] {n : ℕ}
    (f : (Fin n → ℤ) →₀ R) (a b : ℕ) :
    laurentPow f (a + b) = laurentMul (laurentPow f a) (laurentPow f b) := by
  induction b with
  | zero => simp [laurentPow, laurentMul_one_right]
  | succ b ih =>
    rw [← Nat.add_assoc, laurentPow, ih, laurentPow, laurentMul_assoc]

private lemma laurentMul_apply {R : Type u} [CommRing R] {n : ℕ}
    (f g : (Fin n → ℤ) →₀ R) (τ : Fin n → ℤ) :
    laurentMul f g τ =
      f.sum fun μ a => g.sum fun ν b => if μ + ν = τ then a * b else 0 := by
  unfold laurentMul
  rw [Finsupp.sum_apply]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [Finsupp.sum_apply]
  refine Finsupp.sum_congr fun ν _ => ?_
  simp [Finsupp.single_apply]

private lemma polyMul_single {R : Type u} [CommRing R] {n : ℕ}
    (e₁ e₂ : Fin n → ℕ) (a b : R) :
    polyMul (Finsupp.single e₁ a) (Finsupp.single e₂ b) =
      Finsupp.single (e₁ + e₂) (a * b) := by
  unfold polyMul
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]
    simp
  · simp

private lemma polyMul_zero_left {R : Type u} [CommRing R] {n : ℕ}
    (q : (Fin n → ℕ) →₀ R) : polyMul 0 q = 0 := by
  unfold polyMul
  exact Finsupp.sum_zero_index

private lemma polyMul_zero_right {R : Type u} [CommRing R] {n : ℕ}
    (p : (Fin n → ℕ) →₀ R) : polyMul p 0 = 0 := by
  unfold polyMul
  simp [Finsupp.sum_zero_index]

private lemma polyMul_add_left {R : Type u} [CommRing R] {n : ℕ}
    (p₁ p₂ q : (Fin n → ℕ) →₀ R) :
    polyMul (p₁ + p₂) q = polyMul p₁ q + polyMul p₂ q := by
  unfold polyMul
  rw [Finsupp.sum_add_index']
  · intro e; simp
  · intro e a₁ a₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun e₂ _ => ?_
    rw [add_mul, Finsupp.single_add]

private lemma polyMul_add_right {R : Type u} [CommRing R] {n : ℕ}
    (p q₁ q₂ : (Fin n → ℕ) →₀ R) :
    polyMul p (q₁ + q₂) = polyMul p q₁ + polyMul p q₂ := by
  unfold polyMul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun e₁ _ => ?_
  rw [Finsupp.sum_add_index']
  · intro e₂; simp
  · intro e₂ b₁ b₂; rw [mul_add, Finsupp.single_add]

private lemma polyMul_apply {R : Type u} [CommRing R] {n : ℕ}
    (p q : (Fin n → ℕ) →₀ R) (e : Fin n → ℕ) :
    polyMul p q e =
      p.sum fun e₁ a => q.sum fun e₂ b => if e₁ + e₂ = e then a * b else 0 := by
  unfold polyMul
  rw [Finsupp.sum_apply]
  refine Finsupp.sum_congr fun e₁ _ => ?_
  rw [Finsupp.sum_apply]
  refine Finsupp.sum_congr fun e₂ _ => ?_
  simp [Finsupp.single_apply]

/-- Evaluation of a monomial `T^e` at the fundamental orbit sums `m_{ω_0}, …, m_{ω_{n-1}}`. -/
private noncomputable def evalMonomial (R : Type u) [CommRing R] {n : ℕ}
    (e : Fin n → ℕ) : (Fin n → ℤ) →₀ R :=
  (List.finRange n).foldl
    (fun acc k => laurentMul acc (laurentPow (fundOrbitSum R n k) (e k)))
    laurentOne

private lemma foldl_laurentMul_init {R : Type u} [CommRing R] {n : ℕ} {α : Type*}
    (g : α → (Fin n → ℤ) →₀ R) (l : List α) (init : (Fin n → ℤ) →₀ R) :
    l.foldl (fun acc k => laurentMul acc (g k)) init =
      laurentMul init (l.foldl (fun acc k => laurentMul acc (g k)) laurentOne) := by
  induction l generalizing init with
  | nil => simp [laurentMul_one_right]
  | cons x xs ih =>
    simp only [List.foldl_cons, laurentMul_one_left]
    rw [ih (laurentMul init (g x)), ih (g x), laurentMul_assoc]

private lemma evalMonomial_zero (R : Type u) [CommRing R] {n : ℕ} :
    evalMonomial R (n := n) 0 = laurentOne := by
  unfold evalMonomial
  suffices ∀ l : List (Fin n),
      l.foldl (fun acc k => laurentMul acc (laurentPow (fundOrbitSum R n k) 0)) laurentOne =
        laurentOne from this (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, laurentPow, laurentMul_one_right]
    exact ih

private lemma evalMonomial_add (R : Type u) [CommRing R] {n : ℕ}
    (e₁ e₂ : Fin n → ℕ) :
    evalMonomial R (e₁ + e₂) = laurentMul (evalMonomial R e₁) (evalMonomial R e₂) := by
  unfold evalMonomial
  suffices ∀ l : List (Fin n),
      l.foldl (fun acc k => laurentMul acc (laurentPow (fundOrbitSum R n k) ((e₁ + e₂) k)))
        laurentOne =
      laurentMul
        (l.foldl (fun acc k => laurentMul acc (laurentPow (fundOrbitSum R n k) (e₁ k))) laurentOne)
        (l.foldl (fun acc k => laurentMul acc (laurentPow (fundOrbitSum R n k) (e₂ k))) laurentOne)
    from this (List.finRange n)
  intro l
  induction l with
  | nil => simp [laurentMul_one_left]
  | cons x xs ih =>
    simp only [List.foldl_cons, laurentMul_one_left]
    rw [foldl_laurentMul_init, foldl_laurentMul_init (fun k => laurentPow (fundOrbitSum R n k) (e₁ k)),
      foldl_laurentMul_init (fun k => laurentPow (fundOrbitSum R n k) (e₂ k)), ih,
      Pi.add_apply, laurentPow_add]
    rw [laurentMul_assoc, laurentMul_assoc]
    congr 1
    rw [← laurentMul_assoc, laurentMul_comm (laurentPow (fundOrbitSum R n x) (e₂ x)),
      laurentMul_assoc]

private lemma evalFund_single {R : Type u} [CommRing R] {n : ℕ} (e : Fin n → ℕ) (a : R) :
    evalFund (Finsupp.single e a) = laurentMul (Finsupp.single 0 a) (evalMonomial R e) := by
  unfold evalFund evalMonomial
  rw [Finsupp.sum_single_index]
  rw [Finsupp.single_zero, laurentMul_zero_left]

private lemma evalFund_zero {R : Type u} [CommRing R] {n : ℕ} :
    evalFund (R := R) (n := n) 0 = 0 := by
  unfold evalFund
  exact Finsupp.sum_zero_index

private lemma evalFund_add {R : Type u} [CommRing R] {n : ℕ}
    (p q : (Fin n → ℕ) →₀ R) :
    evalFund (p + q) = evalFund p + evalFund q := by
  unfold evalFund
  rw [Finsupp.sum_add_index']
  · intro e; rw [Finsupp.single_zero, laurentMul_zero_left]
  · intro e a₁ a₂; rw [Finsupp.single_add, laurentMul_add_left]

private lemma evalFund_sub {R : Type u} [CommRing R] {n : ℕ}
    (p q : (Fin n → ℕ) →₀ R) :
    evalFund (p - q) = evalFund p - evalFund q := by
  apply eq_sub_of_add_eq
  rw [← evalFund_add, sub_add_cancel]

private lemma evalFund_one {R : Type u} [CommRing R] {n : ℕ} :
    evalFund (R := R) (n := n) polyOne = laurentOne := by
  unfold polyOne
  rw [evalFund_single, evalMonomial_zero, laurentMul_one_right]
  rfl

private lemma evalFund_mul {R : Type u} [CommRing R] {n : ℕ}
    (p q : (Fin n → ℕ) →₀ R) :
    evalFund (polyMul p q) = laurentMul (evalFund p) (evalFund q) := by
  induction p using Finsupp.induction_linear with
  | zero => rw [polyMul_zero_left, evalFund_zero, laurentMul_zero_left]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [polyMul_add_left, evalFund_add, evalFund_add, laurentMul_add_left, ih₁, ih₂]
  | single e₁ a =>
    induction q using Finsupp.induction_linear with
    | zero => rw [polyMul_zero_right, evalFund_zero, laurentMul_zero_right]
    | add q₁ q₂ ih₁ ih₂ =>
      rw [polyMul_add_right, evalFund_add, evalFund_add, laurentMul_add_right, ih₁, ih₂]
    | single e₂ b =>
      rw [polyMul_single, evalFund_single, evalFund_single, evalFund_single, evalMonomial_add]
      rw [laurentMul_assoc, ← laurentMul_assoc (evalMonomial R e₁),
        laurentMul_comm (evalMonomial R e₁) (Finsupp.single 0 b),
        laurentMul_assoc (Finsupp.single 0 b), ← laurentMul_assoc (Finsupp.single 0 a),
        laurentMul_single, zero_add]

end LaurentAlgebra

section WeylGroupAndOrbits

private def signedPermInv {n : ℕ} (w : SignedPerm n) : SignedPerm n where
  sign i := w.sign (w.perm i)
  perm := w.perm.symm

private lemma weylActWeight_inv_left {n : ℕ} (w : SignedPerm n) (μ : Fin n → ℤ) :
    weylActWeight (signedPermInv w) (weylActWeight w μ) = μ := by
  funext i
  dsimp only [weylActWeight, signedPermInv, Equiv.symm_symm]
  cases w.sign (w.perm i) <;> simp

private lemma weylActWeight_inv_right {n : ℕ} (w : SignedPerm n) (μ : Fin n → ℤ) :
    weylActWeight w (weylActWeight (signedPermInv w) μ) = μ := by
  funext i
  simp only [weylActWeight, signedPermInv, Equiv.symm_symm, Equiv.apply_symm_apply]
  cases w.sign i <;> simp

private lemma weylActWeight_add {n : ℕ} (w : SignedPerm n) (μ ν : Fin n → ℤ) :
    weylActWeight w (μ + ν) = weylActWeight w μ + weylActWeight w ν := by
  funext i
  dsimp only [weylActWeight, Pi.add_apply]
  cases w.sign i
  · simp
  · simp; omega

private lemma weylActWeight_zero {n : ℕ} (w : SignedPerm n) :
    weylActWeight w 0 = 0 := by
  funext i
  dsimp only [weylActWeight, Pi.zero_apply]
  cases w.sign i <;> simp

private lemma weylAct_apply {R : Type u} [CommRing R] {n : ℕ}
    (w : SignedPerm n) (f : (Fin n → ℤ) →₀ R) (μ : Fin n → ℤ) :
    weylAct w f μ = f (weylActWeight (signedPermInv w) μ) := by
  unfold weylAct
  rw [Finsupp.sum_apply]
  by_cases hmem : weylActWeight (signedPermInv w) μ ∈ f.support
  · rw [Finsupp.sum, Finset.sum_eq_single (weylActWeight (signedPermInv w) μ)]
    · rw [weylActWeight_inv_right, Finsupp.single_eq_same]
    · intro ν _ hne
      rw [Finsupp.single_apply, if_neg]
      intro heq
      apply hne
      rw [← heq, weylActWeight_inv_left]
    · intro h; exact (h hmem).elim
  · rw [Finsupp.notMem_support_iff.mp hmem]
    apply Finset.sum_eq_zero
    intro ν hν
    dsimp only
    rw [Finsupp.single_apply, if_neg]
    intro heq
    apply hmem
    rw [← heq, weylActWeight_inv_left]
    exact hν

private lemma isWeylInvariant_iff {R : Type u} [CommRing R] {n : ℕ}
    (f : (Fin n → ℤ) →₀ R) :
    IsWeylInvariant f ↔ ∀ (w : SignedPerm n) (μ : Fin n → ℤ), f (weylActWeight w μ) = f μ := by
  constructor
  · intro hf w μ
    have h := congrArg (fun g => g (weylActWeight w μ)) (hf w)
    rw [weylAct_apply, weylActWeight_inv_left] at h
    exact h.symm
  · intro h w
    ext μ
    rw [weylAct_apply, h (signedPermInv w) μ]

private lemma weylAct_zero {R : Type u} [CommRing R] {n : ℕ} (w : SignedPerm n) :
    weylAct (R := R) w 0 = 0 := by
  ext μ; rw [weylAct_apply]; rfl

private lemma weylAct_add {R : Type u} [CommRing R] {n : ℕ}
    (w : SignedPerm n) (f g : (Fin n → ℤ) →₀ R) :
    weylAct w (f + g) = weylAct w f + weylAct w g := by
  ext μ; simp [weylAct_apply]

private lemma weylAct_sub {R : Type u} [CommRing R] {n : ℕ}
    (w : SignedPerm n) (f g : (Fin n → ℤ) →₀ R) :
    weylAct w (f - g) = weylAct w f - weylAct w g := by
  ext μ; simp [weylAct_apply]

private lemma weylAct_single {R : Type u} [CommRing R] {n : ℕ}
    (w : SignedPerm n) (μ : Fin n → ℤ) (a : R) :
    weylAct w (Finsupp.single μ a) = Finsupp.single (weylActWeight w μ) a := by
  unfold weylAct
  rw [Finsupp.sum_single_index]
  simp

private lemma weylAct_one {R : Type u} [CommRing R] {n : ℕ} (w : SignedPerm n) :
    weylAct (R := R) w laurentOne = laurentOne := by
  unfold laurentOne
  rw [weylAct_single, weylActWeight_zero]

private lemma weylAct_mul {R : Type u} [CommRing R] {n : ℕ}
    (w : SignedPerm n) (f g : (Fin n → ℤ) →₀ R) :
    weylAct w (laurentMul f g) = laurentMul (weylAct w f) (weylAct w g) := by
  induction f using Finsupp.induction_linear with
  | zero => rw [laurentMul_zero_left, weylAct_zero, laurentMul_zero_left]
  | add f₁ f₂ ih₁ ih₂ => rw [laurentMul_add_left, weylAct_add, weylAct_add, laurentMul_add_left, ih₁, ih₂]
  | single μ a =>
    induction g using Finsupp.induction_linear with
    | zero => rw [laurentMul_zero_right, weylAct_zero, laurentMul_zero_right]
    | add g₁ g₂ ih₁ ih₂ => rw [laurentMul_add_right, weylAct_add, weylAct_add, laurentMul_add_right, ih₁, ih₂]
    | single ν b =>
      rw [laurentMul_single, weylAct_single, weylAct_single, weylAct_single, laurentMul_single,
        weylActWeight_add]

private lemma weylAct_pow {R : Type u} [CommRing R] {n : ℕ}
    (w : SignedPerm n) (f : (Fin n → ℤ) →₀ R) (k : ℕ) :
    weylAct w (laurentPow f k) = laurentPow (weylAct w f) k := by
  induction k with
  | zero => exact weylAct_one w
  | succ k ih => rw [laurentPow, laurentPow, weylAct_mul, ih]

private lemma isWeylInvariant_mul {R : Type u} [CommRing R] {n : ℕ}
    {f g : (Fin n → ℤ) →₀ R} (hf : IsWeylInvariant f) (hg : IsWeylInvariant g) :
    IsWeylInvariant (laurentMul f g) := fun w => by
  rw [weylAct_mul, hf w, hg w]

private lemma isWeylInvariant_sub {R : Type u} [CommRing R] {n : ℕ}
    {f g : (Fin n → ℤ) →₀ R} (hf : IsWeylInvariant f) (hg : IsWeylInvariant g) :
    IsWeylInvariant (f - g) := fun w => by
  rw [weylAct_sub, hf w, hg w]

private lemma isWeylInvariant_single_zero {R : Type u} [CommRing R] {n : ℕ} (a : R) :
    IsWeylInvariant (Finsupp.single (0 : Fin n → ℤ) a) := fun w => by
  rw [weylAct_single, weylActWeight_zero]

/-- Two subsets of `Fin n` with equal cardinality are linked by a permutation `σ ∈ S_n`. -/
private lemma exists_perm_image_eq {n : ℕ} :
    ∀ (m : ℕ) (A B : Finset (Fin n)), A.card = B.card → (A \ B).card = m →
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, σ i ∈ B ↔ i ∈ A
  | 0, A, B, hcard, hdiff => by
    have hsub : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
    have heq : A = B := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    subst heq
    exact ⟨Equiv.refl _, fun _ => Iff.rfl⟩
  | m + 1, A, B, hcard, hdiff => by
    have hneA : (A \ B).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hneA
    have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
    have haB : a ∉ B := (Finset.mem_sdiff.mp ha).2
    have hneB : (B \ A).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hAB : B = A := Finset.eq_of_subset_of_card_le hempty (le_of_eq hcard)
      exact haB (hAB ▸ haA)
    obtain ⟨b, hb⟩ := hneB
    have hbB : b ∈ B := (Finset.mem_sdiff.mp hb).1
    have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
    have hab : a ≠ b := fun h => haB (h ▸ hbB)
    let τ : Equiv.Perm (Fin n) := Equiv.swap a b
    let A' : Finset (Fin n) := A.map τ.toEmbedding
    have hA'card : A'.card = B.card := by rw [Finset.card_map, hcard]
    have hA'sdiff : A' \ B = (A \ B).erase a := by
      ext x
      simp only [A', Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_erase]
      constructor
      · rintro ⟨⟨y, hyA, rfl⟩, hxB⟩
        by_cases hya : y = a
        · subst hya; simp [τ, Equiv.swap_apply_left, hbB] at hxB
        · by_cases hyb : y = b
          · subst hyb; exact (hbA hyA).elim
          · have hτy : τ y = y := Equiv.swap_apply_of_ne_of_ne hya hyb
            rw [hτy] at hxB ⊢
            exact ⟨hya, hyA, hxB⟩
      · rintro ⟨hxa, hxA, hxB⟩
        have hxb : x ≠ b := fun h => hbA (h ▸ hxA)
        refine ⟨⟨x, hxA, ?_⟩, hxB⟩
        exact Equiv.swap_apply_of_ne_of_ne hxa hxb
    have hdiff' : (A' \ B).card = m := by
      rw [hA'sdiff, Finset.card_erase_of_mem ha, hdiff]
      omega
    obtain ⟨σ', hσ'⟩ := exists_perm_image_eq m A' B hA'card hdiff'
    refine ⟨τ.trans σ', fun i => ?_⟩
    change σ' (τ i) ∈ B ↔ i ∈ A
    rw [hσ']
    simp only [A', Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, hyA, hy⟩ => (τ.injective hy) ▸ hyA, fun hi => ⟨i, hi, rfl⟩⟩

private def InFundOrbit (n : ℕ) (k : Fin n) (μ : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, μ i = 0 ∨ μ i = 1 ∨ μ i = -1) ∧
  (Finset.univ.filter (fun i : Fin n => μ i ≠ 0)).card = k.val + 1

private instance decidableInFundOrbit (n : ℕ) (k : Fin n) (μ : Fin n → ℤ) :
    Decidable (InFundOrbit n k μ) := by
  unfold InFundOrbit
  infer_instance

private lemma exists_weyl_fundWeight_iff {n : ℕ} (k : Fin n) (μ : Fin n → ℤ) :
    (∃ w : SignedPerm n, weylActWeight w (fundWeight n k) = μ) ↔ InFundOrbit n k μ := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only [weylActWeight, fundWeight]
      by_cases h : (w.perm.symm i).val ≤ k.val <;> cases w.sign i <;> simp [h]
    · have hcard_fund : (Finset.univ.filter (fun i : Fin n => fundWeight n k i ≠ 0)).card =
          k.val + 1 := by
        have hfilt : Finset.univ.filter (fun i : Fin n => fundWeight n k i ≠ 0) =
            Finset.univ.filter (fun i : Fin n => i.val ≤ k.val) := by
          ext i; simp [fundWeight]
        rw [hfilt]
        have heq : (Finset.univ.filter (fun i : Fin n => i.val ≤ k.val)).card =
            (Finset.univ : Finset (Fin (k.val + 1))).card := by
          refine Finset.card_bij (fun i hi => ⟨i.val, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
          · intro b _
            have hblt : b.val < n := by have := b.isLt; have := k.isLt; omega
            refine ⟨⟨b.val, hblt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := b.isLt; omega⟩,
              Fin.ext rfl⟩
        rw [heq, Finset.card_univ, Fintype.card_fin]
      rw [← hcard_fund]
      refine Finset.card_bij (fun i _ => w.perm.symm i) ?_ ?_ ?_
      · intro i hi
        have hne := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [weylActWeight] at hne
        cases hs : w.sign i <;> simp [hs] at hne ⊢ <;> exact hne
      · intro a _ b _ h; exact w.perm.symm.injective h
      · intro j hj
        have hne := (Finset.mem_filter.mp hj).2
        refine ⟨w.perm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, w.perm.symm_apply_apply j⟩
        dsimp only [weylActWeight]
        rw [w.perm.symm_apply_apply]
        cases w.sign (w.perm j) <;> simp [hne]
  · rintro ⟨hvals, hcard⟩
    let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val ≤ k.val)
    let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => μ i ≠ 0)
    have hAcard : A.card = k.val + 1 := by
      have heq : A.card = (Finset.univ : Finset (Fin (k.val + 1))).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val, by
          have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
        · intro b _
          have hblt : b.val < n := by have := b.isLt; have := k.isLt; omega
          refine ⟨⟨b.val, hblt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := b.isLt; omega⟩,
            Fin.ext rfl⟩
      rw [heq, Finset.card_univ, Fintype.card_fin]
    obtain ⟨σ, hσ⟩ := exists_perm_image_eq (A \ B).card A B (hAcard.trans hcard.symm) rfl
    refine ⟨⟨fun i => decide (μ i = -1), σ⟩, ?_⟩
    funext i
    dsimp only [weylActWeight, fundWeight]
    have hmem : (σ.symm i).val ≤ k.val ↔ μ i ≠ 0 := by
      have h1 := hσ (σ.symm i)
      rw [σ.apply_symm_apply] at h1
      simpa only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] using h1.symm
    rcases hvals i with h0 | h1 | hm1
    · have hnot : ¬ (σ.symm i).val ≤ k.val := fun h => (hmem.mp h) h0
      simp [hnot, h0]
    · have hle : (σ.symm i).val ≤ k.val := hmem.mpr (by omega)
      simp [hle, h1]
    · have hle : (σ.symm i).val ≤ k.val := hmem.mpr (by omega)
      simp [hle, hm1]

private lemma decodeSign_injective : Function.Injective decodeSign := by
  intro a b h
  rcases a with ⟨_ | _ | _ | ha⟩ <;> rcases b with ⟨_ | _ | _ | hb⟩ <;>
    first | rfl | omega | (dsimp [decodeSign] at h; omega)

private lemma fundOrbitSum_apply {R : Type u} [CommRing R] {n : ℕ}
    (k : Fin n) (μ : Fin n → ℤ) :
    fundOrbitSum R n k μ = if InFundOrbit n k μ then 1 else 0 := by
  unfold fundOrbitSum
  rw [Finsupp.finsetSum_apply]
  by_cases hμ : InFundOrbit n k μ
  · rw [if_pos hμ]
    let c₀ : Fin n → Fin 3 := fun i =>
      if μ i = 1 then ⟨1, by omega⟩
      else if μ i = -1 then ⟨2, by omega⟩
      else ⟨0, by omega⟩
    have hc₀_dec : (fun i => decodeSign (c₀ i)) = μ := by
      funext i
      rcases hμ.1 i with h0 | h1 | hm1
      · simp [c₀, decodeSign, h0]
      · simp [c₀, decodeSign, h1]
      · simp [c₀, decodeSign, hm1]
    have hc₀_mem : c₀ ∈ Finset.univ.filter (fun c : Fin n → Fin 3 =>
        (Finset.univ.filter (fun i : Fin n => c i ≠ 0)).card = k.val + 1) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hμ.2]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hμ.1 i with h0 | h1 | hm1
      · simp [c₀, h0]
      · simp [c₀, h1]
      · simp [c₀, hm1]
    rw [Finset.sum_eq_single c₀]
    · rw [hc₀_dec, Finsupp.single_eq_same]
    · intro c _ hne
      rw [Finsupp.single_apply, if_neg]
      intro heq
      apply hne
      funext i
      apply decodeSign_injective
      have h1 := congrFun heq i
      have h2 := congrFun hc₀_dec i
      exact h1.trans h2.symm
    · intro h; exact (h hc₀_mem).elim
  · rw [if_neg hμ]
    apply Finset.sum_eq_zero
    intro c hc
    rw [Finsupp.single_apply, if_neg]
    intro heq
    apply hμ
    subst heq
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only
      rcases c i with ⟨val, hval⟩
      match val, hval with
      | 0, _ => simp [decodeSign]
      | 1, _ => simp [decodeSign]
      | 2, _ => simp [decodeSign]
      | _ + 3, hval => omega
    · have hcard := (Finset.mem_filter.mp hc).2
      rw [← hcard]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases c i with ⟨val, hval⟩
      match val, hval with
      | 0, _ => simp [decodeSign]
      | 1, _ => simp [decodeSign]
      | 2, _ => simp [decodeSign]
      | _ + 3, hval => omega

private lemma fundOrbitSum_isWeylInvariant {R : Type u} [CommRing R] {n : ℕ} (k : Fin n) :
    IsWeylInvariant (fundOrbitSum R n k) := by
  rw [isWeylInvariant_iff]
  intro w μ
  rw [fundOrbitSum_apply, fundOrbitSum_apply]
  have hiff : InFundOrbit n k (weylActWeight w μ) ↔ InFundOrbit n k μ := by
    rw [← exists_weyl_fundWeight_iff, ← exists_weyl_fundWeight_iff]
    constructor
    · rintro ⟨w', hw'⟩
      refine ⟨⟨fun i => xor ((signedPermInv w).sign i) (w'.sign ((signedPermInv w).perm.symm i)), w'.perm.trans (signedPermInv w).perm⟩, ?_⟩
      have hcomp : ∀ ν, weylActWeight
          ⟨fun i => xor ((signedPermInv w).sign i) (w'.sign ((signedPermInv w).perm.symm i)), w'.perm.trans (signedPermInv w).perm⟩ ν =
          weylActWeight (signedPermInv w) (weylActWeight w' ν) := by
        intro ν; funext i
        dsimp only [weylActWeight, Equiv.symm_trans_apply]
        by_cases h1 : (signedPermInv w).sign i = true <;> by_cases h2 : w'.sign ((signedPermInv w).perm.symm i) = true <;> simp [h1, h2]
      rw [hcomp, hw', weylActWeight_inv_left]
    · rintro ⟨w', hw'⟩
      refine ⟨⟨fun i => xor (w.sign i) (w'.sign (w.perm.symm i)), w'.perm.trans w.perm⟩, ?_⟩
      have hcomp : ∀ ν, weylActWeight
          ⟨fun i => xor (w.sign i) (w'.sign (w.perm.symm i)), w'.perm.trans w.perm⟩ ν =
          weylActWeight w (weylActWeight w' ν) := by
        intro ν; funext i
        dsimp only [weylActWeight, Equiv.symm_trans_apply]
        by_cases h1 : w.sign i = true <;> by_cases h2 : w'.sign (w.perm.symm i) = true <;> simp [h1, h2]
      rw [hcomp, hw']
  simp [hiff]

private lemma evalMonomial_isWeylInvariant {R : Type u} [CommRing R] {n : ℕ} (e : Fin n → ℕ) :
    IsWeylInvariant (evalMonomial R e) := by
  unfold evalMonomial
  suffices ∀ l : List (Fin n),
      IsWeylInvariant (l.foldl
        (fun acc k => laurentMul acc (laurentPow (fundOrbitSum R n k) (e k))) laurentOne)
    from this (List.finRange n)
  intro l
  induction l with
  | nil => exact fun w => weylAct_one w
  | cons x xs ih =>
    simp only [List.foldl_cons, laurentMul_one_left]
    rw [foldl_laurentMul_init]
    exact isWeylInvariant_mul (fun w => by rw [weylAct_pow, fundOrbitSum_isWeylInvariant x w]) ih

private lemma evalFund_isWeylInvariant {R : Type u} [CommRing R] {n : ℕ}
    (p : (Fin n → ℕ) →₀ R) : IsWeylInvariant (evalFund p) := by
  induction p using Finsupp.induction_linear with
  | zero => rw [evalFund_zero]; exact fun w => weylAct_zero w
  | add p₁ p₂ ih₁ ih₂ =>
    rw [evalFund_add]
    exact fun w => by rw [weylAct_add, ih₁ w, ih₂ w]
  | single e a =>
    rw [evalFund_single]
    exact isWeylInvariant_mul (isWeylInvariant_single_zero a) (evalMonomial_isWeylInvariant e)

end WeylGroupAndOrbits

section LexOrderAndLeadingWeight

/-- Strict lexicographic order on `Fin n → ℤ`. -/
private def lexLt {n : ℕ} (μ ν : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j.val < i.val → μ j = ν j) ∧ μ i < ν i

private def lexLe {n : ℕ} (μ ν : Fin n → ℤ) : Prop :=
  μ = ν ∨ lexLt μ ν

private lemma lexLt_irrefl {n : ℕ} (μ : Fin n → ℤ) : ¬ lexLt μ μ := by
  rintro ⟨i, _, hlt⟩
  exact lt_irrefl _ hlt

private lemma lexLt_asymm {n : ℕ} {μ ν : Fin n → ℤ} (h : lexLt μ ν) : ¬ lexLt ν μ := by
  rintro ⟨j, hj_eq, hj_lt⟩
  rcases h with ⟨i, hi_eq, hi_lt⟩
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · have := hj_eq i hij; omega
  · have : i = j := Fin.ext hij; subst this; omega
  · have := hi_eq j hji; omega

private lemma lexLt_trans {n : ℕ} {μ ν τ : Fin n → ℤ}
    (h1 : lexLt μ ν) (h2 : lexLt ν τ) : lexLt μ τ := by
  rcases h1 with ⟨i, hi_eq, hi_lt⟩
  rcases h2 with ⟨j, hj_eq, hj_lt⟩
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · exact ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k (lt_trans hk hij)),
      lt_of_lt_of_eq hi_lt (hj_eq i hij)⟩
  · have : i = j := Fin.ext hij; subst this
    exact ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k hk), lt_trans hi_lt hj_lt⟩
  · exact ⟨j, fun k hk => (hi_eq k (lt_trans hk hji)).trans (hj_eq k hk),
      lt_of_eq_of_lt (hi_eq j hji) hj_lt⟩

private lemma lexLt_trichotomy {n : ℕ} (μ ν : Fin n → ℤ) :
    lexLt μ ν ∨ μ = ν ∨ lexLt ν μ := by
  by_cases heq : μ = ν
  · exact Or.inr (Or.inl heq)
  · have hex : ∃ k : ℕ, ∃ hk : k < n, μ ⟨k, hk⟩ ≠ ν ⟨k, hk⟩ := by
      by_contra h
      apply heq
      funext i
      by_contra hne
      exact h ⟨i.val, i.isLt, hne⟩
    classical
    let k := Nat.find hex
    have hk : ∃ hk : k < n, μ ⟨k, hk⟩ ≠ ν ⟨k, hk⟩ := Nat.find_spec hex
    obtain ⟨hk_lt, hne⟩ := hk
    have hprev : ∀ j : Fin n, j.val < k → μ j = ν j := by
      intro j hj
      by_contra hne'
      exact Nat.find_min hex hj ⟨j.isLt, hne'⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨⟨k, hk_lt⟩, hprev, hlt⟩
    · exact Or.inr (Or.inr ⟨⟨k, hk_lt⟩, fun j hj => (hprev j hj).symm, hgt⟩)

private lemma lexLe_add {n : ℕ} {μ₁ ν₁ μ₂ ν₂ : Fin n → ℤ}
    (h1 : lexLe μ₁ ν₁) (h2 : lexLe μ₂ ν₂) :
    lexLe (μ₁ + μ₂) (ν₁ + ν₂) := by
  rcases h1 with rfl | ⟨i, hi_eq, hi_lt⟩
  · rcases h2 with rfl | ⟨j, hj_eq, hj_lt⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, fun k hk => by simp [hj_eq k hk], by simp [hj_lt]⟩
  · rcases h2 with rfl | ⟨j, hj_eq, hj_lt⟩
    · exact Or.inr ⟨i, fun k hk => by simp [hi_eq k hk], by simp [hi_lt]⟩
    · rcases lt_trichotomy i.val j.val with hij | hij | hji
      · exact Or.inr ⟨i, fun k hk => by simp [hi_eq k hk, hj_eq k (lt_trans hk hij)],
          by simp [hj_eq i hij, hi_lt]⟩
      · have : i = j := Fin.ext hij; subst this
        exact Or.inr ⟨i, fun k hk => by simp [hi_eq k hk, hj_eq k hk],
          by simp only [Pi.add_apply]; omega⟩
      · exact Or.inr ⟨j, fun k hk => by simp [hi_eq k (lt_trans hk hji), hj_eq k hk],
          by simp [hi_eq j hji, hj_lt]⟩

private lemma lexLe_add_eq_iff {n : ℕ} {μ₁ ν₁ μ₂ ν₂ : Fin n → ℤ}
    (h1 : lexLe μ₁ ν₁) (h2 : lexLe μ₂ ν₂) (heq : μ₁ + μ₂ = ν₁ + ν₂) :
    μ₁ = ν₁ ∧ μ₂ = ν₂ := by
  rcases h1 with rfl | h1lt
  · exact ⟨rfl, add_left_cancel heq⟩
  · rcases h2 with rfl | h2lt
    · exact ⟨add_right_cancel heq, rfl⟩
    · exfalso
      have hlt : lexLt (μ₁ + μ₂) (ν₁ + ν₂) := by
        rcases h1lt with ⟨i, hi_eq, hi_lt⟩
        rcases h2lt with ⟨j, hj_eq, hj_lt⟩
        rcases lt_trichotomy i.val j.val with hij | hij | hji
        · exact ⟨i, fun k hk => by simp [hi_eq k hk, hj_eq k (lt_trans hk hij)],
            by simp [hj_eq i hij, hi_lt]⟩
        · have : i = j := Fin.ext hij; subst this
          exact ⟨i, fun k hk => by simp [hi_eq k hk, hj_eq k hk],
            by simp only [Pi.add_apply]; omega⟩
        · exact ⟨j, fun k hk => by simp [hi_eq k (lt_trans hk hji), hj_eq k hk],
            by simp [hi_eq j hji, hj_lt]⟩
      rw [heq] at hlt
      exact lexLt_irrefl _ hlt

private lemma exists_lexMax_finset {n : ℕ} {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (key : α → Fin n → ℤ) :
    ∃ a ∈ S, ∀ b ∈ S, lexLe (key b) (key a) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | insert x s hx ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmax⟩ := ih hs
      rcases lexLt_trichotomy (key x) (key a) with hlt | heq | hgt
      · refine ⟨a, Finset.mem_insert_of_mem ha, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact Or.inr hlt
        · exact hmax b hbs
      · refine ⟨x, Finset.mem_insert_self x s, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact Or.inl rfl
        · rw [heq]; exact hmax b hbs
      · refine ⟨x, Finset.mem_insert_self x s, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact Or.inl rfl
        · rcases hmax b hbs with hba | hba
          · rw [hba]; exact Or.inr hgt
          · exact Or.inr (lexLt_trans hba hgt)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨x, Finset.mem_singleton_self x, fun b hb => by
        rw [Finset.mem_singleton.mp hb]; exact Or.inl rfl⟩

/-- L1 norm `∑ i, |μ i|` on `Fin n → ℤ`. -/
private def l1Norm {n : ℕ} (μ : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (μ i).natAbs

private lemma nat_sum_le_sum {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℕ) (h : ∀ a ∈ s, f a ≤ g a) : ∑ a ∈ s, f a ≤ ∑ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.add_le_add (h a (Finset.mem_insert_self a s'))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

private lemma int_sum_nonneg_finset {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℤ) (h : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ ∑ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s')
    have h2 := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    omega

private lemma l1Norm_add_le {n : ℕ} (μ ν : Fin n → ℤ) :
    l1Norm (μ + ν) ≤ l1Norm μ + l1Norm ν := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  exact nat_sum_le_sum Finset.univ _ _ (fun i _ => Int.natAbs_add_le (μ i) (ν i))

/-- A Laurent polynomial `f` has monic leading weight `wt₀` with L1 bound `l1Norm wt₀` if
    `f wt₀ = 1` and every `μ` with `f μ ≠ 0` satisfies `μ ≤ₗ wt₀` and `l1Norm μ ≤ l1Norm wt₀`. -/
private def HasMonicLead {R : Type u} [CommRing R] {n : ℕ}
    (f : (Fin n → ℤ) →₀ R) (wt₀ : Fin n → ℤ) : Prop :=
  f wt₀ = 1 ∧ ∀ μ : Fin n → ℤ, f μ ≠ 0 → lexLe μ wt₀ ∧ l1Norm μ ≤ l1Norm wt₀

private lemma hasMonicLead_one {R : Type u} [CommRing R] {n : ℕ} :
    HasMonicLead (laurentOne (R := R) (n := n)) 0 := by
  refine ⟨by simp [laurentOne], fun μ hμ => ?_⟩
  have h0 : μ = 0 := by
    by_contra hne
    exact hμ (by rw [laurentOne, Finsupp.single_eq_of_ne hne])
  subst h0
  exact ⟨Or.inl rfl, le_refl _⟩

private lemma hasMonicLead_mul {R : Type u} [CommRing R] {n : ℕ}
    {f g : (Fin n → ℤ) →₀ R} {wt₁ wt₂ : Fin n → ℤ}
    (hf : HasMonicLead f wt₁) (hg : HasMonicLead g wt₂)
    (hnonneg : l1Norm (wt₁ + wt₂) = l1Norm wt₁ + l1Norm wt₂) :
    HasMonicLead (laurentMul f g) (wt₁ + wt₂) := by
  refine ⟨?_, ?_⟩
  · rw [laurentMul_apply]
    have hsum : ∀ μ ∈ f.support,
        (g.sum fun ν b => if μ + ν = wt₁ + wt₂ then f μ * b else 0) =
        if μ = wt₁ then f wt₁ * g wt₂ else 0 := by
      intro μ hμ
      have hμ_le := (hf.2 μ (Finsupp.mem_support_iff.mp hμ)).1
      by_cases hμ1 : μ = wt₁
      · subst hμ1
        rw [if_pos rfl]
        by_cases hg2 : wt₂ ∈ g.support
        · rw [Finsupp.sum, Finset.sum_eq_single wt₂]
          · simp
          · intro ν _ hne
            rw [if_neg]; intro heq; exact hne (add_left_cancel heq)
          · intro h; exact (h hg2).elim
        · have hg0 : g wt₂ = 0 := Finsupp.notMem_support_iff.mp hg2
          rw [hg0, mul_zero]
          apply Finset.sum_eq_zero
          intro ν hν
          dsimp only
          rw [if_neg]; intro heq
          have hν2 : ν = wt₂ := add_left_cancel heq
          exact hg2 (hν2 ▸ hν)
      · rw [if_neg hμ1]
        apply Finset.sum_eq_zero
        intro ν hν
        dsimp only
        rw [if_neg]; intro heq
        have hν_le := (hg.2 ν (Finsupp.mem_support_iff.mp hν)).1
        exact hμ1 (lexLe_add_eq_iff hμ_le hν_le heq).1
    rw [Finsupp.sum, Finset.sum_congr rfl hsum]
    by_cases hf1 : wt₁ ∈ f.support
    · rw [Finset.sum_ite_eq' f.support wt₁, if_pos hf1, hf.1, hg.1, mul_one]
    · have h01 : (1 : R) = 0 := by
        rw [← hf.1]
        exact Finsupp.notMem_support_iff.mp hf1
      rw [Finset.sum_ite_eq' f.support wt₁, if_neg hf1, h01]
  · intro τ hτ
    rw [laurentMul_apply] at hτ
    have hex : ∃ μ ∈ f.support, ∃ ν ∈ g.support, μ + ν = τ := by
      by_contra hall
      apply hτ
      apply Finset.sum_eq_zero
      intro μ hμ
      apply Finset.sum_eq_zero
      intro ν hν
      dsimp only
      rw [if_neg]
      intro heq
      exact hall ⟨μ, hμ, ν, hν, heq⟩
    obtain ⟨μ, hμ, ν, hν, rfl⟩ := hex
    have h1 := hf.2 μ (Finsupp.mem_support_iff.mp hμ)
    have h2 := hg.2 ν (Finsupp.mem_support_iff.mp hν)
    exact ⟨lexLe_add h1.1 h2.1,
      le_trans (l1Norm_add_le μ ν) (by rw [hnonneg]; exact Nat.add_le_add h1.2 h2.2)⟩

private lemma l1Norm_add_nonneg {n : ℕ} {μ ν : Fin n → ℤ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ i, 0 ≤ ν i) :
    l1Norm (μ + ν) = l1Norm μ + l1Norm ν := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi1 := hμ i
  have hi2 := hν i
  simp only [Pi.add_apply]
  omega

private lemma hasMonicLead_fundOrbitSum {R : Type u} [CommRing R] {n : ℕ} (k : Fin n) :
    HasMonicLead (fundOrbitSum R n k) (fundWeight n k) := by
  refine ⟨?_, ?_⟩
  · rw [fundOrbitSum_apply, if_pos]
    exact (exists_weyl_fundWeight_iff k (fundWeight n k)).mp
      ⟨⟨fun _ => false, Equiv.refl _⟩, by funext i; simp [weylActWeight]⟩
  · intro μ hμ
    rw [fundOrbitSum_apply] at hμ
    have horb : InFundOrbit n k μ := by
      by_contra hnot
      rw [if_neg hnot] at hμ
      exact hμ rfl
    refine ⟨?_, ?_⟩
    · by_cases heq : μ = fundWeight n k
      · exact Or.inl heq
      · right
        have hex : ∃ j : ℕ, ∃ hj : j < n, μ ⟨j, hj⟩ ≠ fundWeight n k ⟨j, hj⟩ := by
          by_contra hall
          apply heq; funext i; by_contra hne; exact hall ⟨i.val, i.isLt, hne⟩
        classical
        let j := Nat.find hex
        obtain ⟨hj_lt, hj_ne⟩ := Nat.find_spec hex
        have hprev : ∀ r : Fin n, r.val < j → μ r = fundWeight n k r := by
          intro r hr; by_contra hne; exact Nat.find_min hex hr ⟨r.isLt, hne⟩
        have hj_le_k : j ≤ k.val := by
          by_contra hgt
          have hsub : Finset.univ.filter (fun i : Fin n => i.val ≤ k.val) ⊆
              Finset.univ.filter (fun i : Fin n => μ i ≠ 0) := by
            intro r hr
            have hrk : r.val ≤ k.val := (Finset.mem_filter.mp hr).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hprev r (by omega)]
            simp [fundWeight, hrk]
          have hcardA : (Finset.univ.filter (fun i : Fin n => i.val ≤ k.val)).card = k.val + 1 := by
            have heq' : (Finset.univ.filter (fun i : Fin n => i.val ≤ k.val)).card =
                (Finset.univ : Finset (Fin (k.val + 1))).card := by
              refine Finset.card_bij (fun i hi => ⟨i.val, by
                have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
              · intro b _
                have hblt : b.val < n := by have := b.isLt; have := k.isLt; omega
                refine ⟨⟨b.val, hblt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := b.isLt; omega⟩,
                  Fin.ext rfl⟩
            rw [heq', Finset.card_univ, Fintype.card_fin]
          have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [horb.2, hcardA])
          have hj_not : (⟨j, hj_lt⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => μ i ≠ 0) := by
            rw [← hEq]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          have hj0 : μ ⟨j, hj_lt⟩ = 0 := by
            by_contra hne0
            exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩)
          have hfw0 : fundWeight n k ⟨j, hj_lt⟩ = 0 := by
            simp only [fundWeight]
            rw [if_neg (by omega)]
          exact hj_ne (hj0.trans hfw0.symm)
        refine ⟨⟨j, hj_lt⟩, hprev, ?_⟩
        have hfw1 : fundWeight n k ⟨j, hj_lt⟩ = 1 := by simp [fundWeight, hj_le_k]
        rw [hfw1] at hj_ne ⊢
        rcases horb.1 ⟨j, hj_lt⟩ with h0 | h1 | hm1
        · omega
        · exact (hj_ne h1).elim
        · omega
    · have hl1_μ : l1Norm μ = k.val + 1 := by
        unfold l1Norm
        rw [← horb.2, Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin n => μ i ≠ 0)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ μ i ≠ 0), (μ i).natAbs = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have h0 : μ i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
          simp [h0]
        rw [hzero, add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        have hne := (Finset.mem_filter.mp hi).2
        rcases horb.1 i with h0 | h1 | hm1
        · exact (hne h0).elim
        · simp [h1]
        · simp [hm1]
      have hl1_fw : l1Norm (fundWeight n k) = k.val + 1 := by
        have hfw_orb := (exists_weyl_fundWeight_iff k (fundWeight n k)).mp
          ⟨⟨fun _ => false, Equiv.refl _⟩, by funext i; simp [weylActWeight]⟩
        unfold l1Norm
        rw [← hfw_orb.2, Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin n => fundWeight n k i ≠ 0)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ fundWeight n k i ≠ 0),
            (fundWeight n k i).natAbs = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have h0 : fundWeight n k i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
          simp [h0]
        rw [hzero, add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        have hne := (Finset.mem_filter.mp hi).2
        rcases hfw_orb.1 i with h0 | h1 | hm1
        · exact (hne h0).elim
        · simp [h1]
        · simp [hm1]
      omega

/-- Dominant weight `domWeight e = ∑ k, e_k ω_k ∈ ℤⁿ` corresponding to exponent `e : Fin n → ℕ`. -/
private def domWeight {n : ℕ} (e : Fin n → ℕ) : Fin n → ℤ :=
  fun i => ∑ k : Fin n, if i.val ≤ k.val then (e k : ℤ) else 0

private lemma domWeight_nonneg {n : ℕ} (e : Fin n → ℕ) (i : Fin n) :
    0 ≤ domWeight e i := by
  unfold domWeight
  exact int_sum_nonneg_finset Finset.univ _ (fun k _ => by split_ifs <;> omega)

private lemma domWeight_zero {n : ℕ} : domWeight (n := n) 0 = 0 := by
  funext i; simp [domWeight]

private lemma domWeight_add {n : ℕ} (e₁ e₂ : Fin n → ℕ) :
    domWeight (e₁ + e₂) = domWeight e₁ + domWeight e₂ := by
  funext i
  simp only [domWeight, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- Inverse map from dominant weights `wt ∈ P^+(BC_n)` to exponents `Fin n → ℕ`. -/
private def domExp {n : ℕ} (wt : Fin n → ℤ) : Fin n → ℕ :=
  fun k =>
    if h : k.val + 1 < n then (wt k - wt ⟨k.val + 1, h⟩).toNat
    else (wt k).toNat

private lemma domExp_domWeight {n : ℕ} (e : Fin n → ℕ) : domExp (domWeight e) = e := by
  funext k
  dsimp only [domExp, domWeight]
  by_cases h : k.val + 1 < n
  · rw [dif_pos h, ← Finset.sum_sub_distrib]
    have hsum : (∑ r : Fin n, ((if k.val ≤ r.val then (e r : ℤ) else 0) -
        (if k.val + 1 ≤ r.val then (e r : ℤ) else 0))) = (e k : ℤ) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hne
        have hval : r.val ≠ k.val := fun hv => hne (Fin.ext hv)
        by_cases hle : k.val ≤ r.val
        · have hle' : k.val + 1 ≤ r.val := by omega
          simp [hle, hle']
        · have hle' : ¬ k.val + 1 ≤ r.val := by omega
          simp [hle, hle']
      · intro hm; exact (hm (Finset.mem_univ k)).elim
    rw [hsum]
    exact Int.toNat_natCast (e k)
  · rw [dif_neg h]
    have hsum : (∑ r : Fin n, if k.val ≤ r.val then (e r : ℤ) else 0) = (e k : ℤ) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hne
        have hlt : ¬ k.val ≤ r.val := by
          have hr := r.isLt
          have hval : r.val ≠ k.val := fun hv => hne (Fin.ext hv)
          omega
        simp [hlt]
      · intro hm; exact (hm (Finset.mem_univ k)).elim
    rw [hsum]
    exact Int.toNat_natCast (e k)

private lemma domWeight_injective {n : ℕ} : Function.Injective (domWeight (n := n)) :=
  Function.LeftInverse.injective domExp_domWeight

private def IsDominant {n : ℕ} (wt : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, 0 ≤ wt i) ∧ (∀ i j : Fin n, i.val ≤ j.val → wt j ≤ wt i)

private lemma domWeight_domExp {n : ℕ} {wt : Fin n → ℤ} (hdom : IsDominant wt) :
    domWeight (domExp wt) = wt := by
  funext i
  dsimp only [domWeight, domExp]
  have hrec : ∀ (m : ℕ) (hm : m < n),
      (∑ k : Fin n, if n - 1 - m ≤ k.val then
          ((if h : k.val + 1 < n then (wt k - wt ⟨k.val + 1, h⟩).toNat else (wt k).toNat) : ℤ)
        else 0) = wt ⟨n - 1 - m, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      let last : Fin n := ⟨n - 1 - 0, by omega⟩
      rw [Finset.sum_eq_single last]
      · have hnot : ¬ last.val + 1 < n := by dsimp [last]; omega
        simp only [last, le_refl, ↓reduceIte, hnot, ↓reduceDIte]
        exact Int.toNat_of_nonneg (hdom.1 _)
      · intro k _ hne
        have hnot : ¬ n - 1 - 0 ≤ k.val := by
          have hk := k.isLt
          have hval : k.val ≠ n - 1 - 0 := fun hv => hne (Fin.ext hv)
          omega
        rw [if_neg hnot]
      · intro h; exact (h (Finset.mem_univ last)).elim
    | succ m ih =>
      intro hm
      let cur : Fin n := ⟨n - 1 - (m + 1), by omega⟩
      have hcur_lt : cur.val + 1 < n := by dsimp [cur]; omega
      have hsplit : ∀ k : Fin n,
          (if n - 1 - (m + 1) ≤ k.val then
            ((if h : k.val + 1 < n then (wt k - wt ⟨k.val + 1, h⟩).toNat else (wt k).toNat) : ℤ)
           else 0) =
          (if k = cur then
            ((if h : k.val + 1 < n then (wt k - wt ⟨k.val + 1, h⟩).toNat else (wt k).toNat) : ℤ)
           else 0) +
          (if n - 1 - m ≤ k.val then
            ((if h : k.val + 1 < n then (wt k - wt ⟨k.val + 1, h⟩).toNat else (wt k).toNat) : ℤ)
           else 0) := by
        intro k
        by_cases hkc : k = cur
        · subst hkc
          have h1 : n - 1 - (m + 1) ≤ cur.val := le_refl _
          have h2 : ¬ n - 1 - m ≤ cur.val := by dsimp [cur]; omega
          simp [h1, h2]
        · have hval : k.val ≠ n - 1 - (m + 1) := fun hv => hkc (Fin.ext hv)
          by_cases h1 : n - 1 - (m + 1) ≤ k.val
          · have h2 : n - 1 - m ≤ k.val := by omega
            simp [hkc, h1, h2]
          · have h2 : ¬ n - 1 - m ≤ k.val := by omega
            simp [hkc, h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [ih (by omega), Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, hcur_lt, ↓reduceDIte]
      have hnonneg : 0 ≤ wt cur - wt ⟨cur.val + 1, hcur_lt⟩ := by
        have := hdom.2 cur ⟨cur.val + 1, hcur_lt⟩ (by dsimp [cur]; omega)
        omega
      rw [Int.toNat_of_nonneg hnonneg]
      have hnext : (⟨cur.val + 1, hcur_lt⟩ : Fin n) = ⟨n - 1 - m, by omega⟩ :=
        Fin.ext (by dsimp [cur]; omega)
      rw [hnext, sub_add_cancel]
  have hi := hrec (n - 1 - i.val) (by omega)
  have heq1 : n - 1 - (n - 1 - i.val) = i.val := by have := i.isLt; omega
  have heq2 : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := Fin.ext heq1
  rw [heq2] at hi
  rw [← hi]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [heq1]
  split_ifs <;> rfl

private lemma hasMonicLead_pow {R : Type u} [CommRing R] {n : ℕ}
    {f : (Fin n → ℤ) →₀ R} {wt₀ : Fin n → ℤ}
    (hf : HasMonicLead f wt₀) (hnonneg : ∀ i, 0 ≤ wt₀ i) (m : ℕ) :
    HasMonicLead (laurentPow f m) (fun i => (m : ℤ) * wt₀ i) := by
  induction m with
  | zero =>
    simp only [laurentPow, Nat.cast_zero, zero_mul]
    exact hasMonicLead_one (R := R) (n := n)
  | succ m ih =>
    have hmul := hasMonicLead_mul ih hf (l1Norm_add_nonneg
      (fun i => Int.mul_nonneg (Int.natCast_nonneg m) (hnonneg i)) hnonneg)
    have heq : (fun i => (m : ℤ) * wt₀ i) + wt₀ = fun i => ((m + 1 : ℕ) : ℤ) * wt₀ i := by
      funext i; simp [Pi.add_apply, add_mul]
    rw [heq] at hmul
    exact hmul

private lemma hasMonicLead_evalMonomial {R : Type u} [CommRing R] {n : ℕ} (e : Fin n → ℕ) :
    HasMonicLead (evalMonomial R e) (domWeight e) := by
  unfold evalMonomial
  suffices ∀ (l : List (Fin n)), l.Nodup →
      HasMonicLead
        (l.foldl (fun acc k => laurentMul acc (laurentPow (fundOrbitSum R n k) (e k))) laurentOne)
        (fun i => ∑ k ∈ l.toFinset, if i.val ≤ k.val then (e k : ℤ) else 0) by
    have h := this (List.finRange n) (List.nodup_finRange n)
    have hfin : (List.finRange n).toFinset = Finset.univ := by
      ext k; simp
    rw [hfin] at h
    exact h
  have int_sum_nonneg : ∀ (s : Finset (Fin n)) (g : Fin n → ℤ),
      (∀ k ∈ s, 0 ≤ g k) → 0 ≤ ∑ k ∈ s, g k := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ihs =>
      rw [Finset.sum_insert ha]
      have h1 := hg a (Finset.mem_insert_self a s')
      have h2 := ihs (fun k hk => hg k (Finset.mem_insert_of_mem hk))
      omega
  intro l
  induction l with
  | nil =>
    intro _
    simp only [List.foldl_nil, List.toFinset_nil, Finset.sum_empty]
    exact hasMonicLead_one (R := R) (n := n)
  | cons x xs ih =>
    intro hnodup
    rw [List.nodup_cons] at hnodup
    simp only [List.foldl_cons, laurentMul_one_left]
    rw [foldl_laurentMul_init]
    have h1 := hasMonicLead_pow (hasMonicLead_fundOrbitSum (R := R) x)
      (fun i => by dsimp [fundWeight]; split_ifs <;> omega) (e x)
    have h2 := ih hnodup.2
    have hnonneg1 : ∀ i : Fin n, 0 ≤ (e x : ℤ) * fundWeight n x i := fun i => by
      dsimp [fundWeight]; split_ifs <;> omega
    have hnonneg2 : ∀ i : Fin n, 0 ≤ ∑ k ∈ xs.toFinset, if i.val ≤ k.val then (e k : ℤ) else 0 :=
      fun i => int_sum_nonneg _ _ (fun k _ => by split_ifs <;> omega)
    have hmul := hasMonicLead_mul h1 h2 (l1Norm_add_nonneg hnonneg1 hnonneg2)
    have heq : (fun i => (e x : ℤ) * fundWeight n x i) +
        (fun i => ∑ k ∈ xs.toFinset, if i.val ≤ k.val then (e k : ℤ) else 0) =
        fun i => ∑ k ∈ (x :: xs).toFinset, if i.val ≤ k.val then (e k : ℤ) else 0 := by
      funext i
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnodup.1)]
      dsimp only [Pi.add_apply, fundWeight]
      split_ifs <;> simp
    rw [heq] at hmul
    exact hmul

/-- Injectivity of `evalFund` over any commutative ring `R`. -/
private lemma evalFund_injective {R : Type u} [CommRing R] {n : ℕ}
    (p q : (Fin n → ℕ) →₀ R) (h : evalFund p = evalFund q) : p = q := by
  suffices ∀ r : (Fin n → ℕ) →₀ R, evalFund r = 0 → r = 0 by
    exact sub_eq_zero.mp (this (p - q) (by rw [evalFund_sub, h, sub_self]))
  intro r hr
  by_contra hne
  have hsupp : r.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨e₀, he₀, hmax⟩ := exists_lexMax_finset r.support hsupp domWeight
  have heval := congrArg (fun f => f (domWeight e₀)) hr
  rw [Finsupp.zero_apply] at heval
  unfold evalFund at heval
  rw [Finsupp.sum_apply] at heval
  have hsingle : ∀ e ∈ r.support,
      laurentMul (Finsupp.single 0 (r e)) (evalMonomial R e) (domWeight e₀) =
      if e = e₀ then r e₀ else 0 := by
    intro e he
    have hlead := hasMonicLead_evalMonomial (R := R) e
    have hmul_val : laurentMul (Finsupp.single 0 (r e)) (evalMonomial R e) (domWeight e₀) =
        r e * evalMonomial R e (domWeight e₀) := by
      rw [laurentMul_apply]
      by_cases hre : r e = 0
      · simp [hre]
      · rw [Finsupp.sum_single_index (by simp)]
        by_cases hmem : domWeight e₀ ∈ (evalMonomial R e).support
        · rw [Finsupp.sum, Finset.sum_eq_single (domWeight e₀)]
          · simp
          · intro ν _ hne'; rw [zero_add, if_neg hne']
          · intro h'; exact (h' hmem).elim
        · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
          apply Finset.sum_eq_zero
          intro ν hν
          dsimp only
          rw [zero_add, if_neg]
          intro heq'; exact hmem (heq' ▸ hν)
    rw [hmul_val]
    by_cases hee : e = e₀
    · subst hee
      rw [if_pos rfl, hlead.1, mul_one]
    · rw [if_neg hee]
      have h0 : evalMonomial R e (domWeight e₀) = 0 := by
        by_contra hnz
        have hle := (hlead.2 (domWeight e₀) hnz).1
        rcases hmax e he with heq' | hlt'
        · exact hee (domWeight_injective heq')
        · rcases hle with heq'' | hlt''
          · exact hee (domWeight_injective heq''.symm)
          · exact lexLt_asymm hlt' hlt''
      rw [h0, mul_zero]
  rw [Finsupp.sum] at heval
  change ∑ a ∈ r.support, laurentMul (Finsupp.single 0 (r a)) (evalMonomial R a) (domWeight e₀) = 0 at heval
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq', if_pos he₀] at heval
  exact (Finsupp.mem_support_iff.mp he₀) heval

/-- The lex-maximum weight in the support of a nonzero `W(BC_n)`-invariant element is dominant. -/
private lemma lexMax_isDominant {R : Type u} [CommRing R] {n : ℕ}
    {f : (Fin n → ℤ) →₀ R} (hinv : IsWeylInvariant f)
    {wt₀ : Fin n → ℤ} (hwt₀ : wt₀ ∈ f.support)
    (hmax : ∀ μ ∈ f.support, lexLe μ wt₀) : IsDominant wt₀ := by
  have hinv_pt := (isWeylInvariant_iff f).mp hinv
  refine ⟨?_, ?_⟩
  · intro i
    by_contra hlt
    push Not at hlt
    let w : SignedPerm n := ⟨fun j => decide (j = i), Equiv.refl _⟩
    have hw_mem : weylActWeight w wt₀ ∈ f.support := by
      rw [Finsupp.mem_support_iff, hinv_pt w wt₀]
      exact Finsupp.mem_support_iff.mp hwt₀
    have hw_gt : lexLt wt₀ (weylActWeight w wt₀) := by
      refine ⟨i, fun j hj => ?_, ?_⟩
      · have hne : j ≠ i := fun h => by subst h; omega
        simp [w, weylActWeight, hne]
      · simp only [w, weylActWeight, Equiv.refl_symm, Equiv.refl_apply, decide_true, ↓reduceIte]
        omega
    rcases hmax _ hw_mem with heq | hlt'
    · rw [heq] at hw_gt; exact lexLt_irrefl _ hw_gt
    · exact lexLt_asymm hw_gt hlt'
  · intro i j hij
    by_cases hEq : i = j
    · subst hEq; exact le_refl _
    · have hij_lt : i.val < j.val := by
        have : i.val ≠ j.val := fun h => hEq (Fin.ext h)
        omega
      by_contra hlt
      push Not at hlt
      let w : SignedPerm n := ⟨fun _ => false, Equiv.swap i j⟩
      have hw_mem : weylActWeight w wt₀ ∈ f.support := by
        rw [Finsupp.mem_support_iff, hinv_pt w wt₀]
        exact Finsupp.mem_support_iff.mp hwt₀
      have hw_gt : lexLt wt₀ (weylActWeight w wt₀) := by
        refine ⟨i, fun r hr => ?_, ?_⟩
        · have hri : r ≠ i := fun h => by subst h; omega
          have hrj : r ≠ j := fun h => by subst h; omega
          simp [w, weylActWeight, Equiv.swap_apply_of_ne_of_ne hri hrj]
        · simp [w, weylActWeight, Equiv.swap_apply_left, hlt]
      rcases hmax _ hw_mem with heq | hlt'
      · rw [heq] at hw_gt; exact lexLt_irrefl _ hw_gt
      · exact lexLt_asymm hw_gt hlt'

/-- Finite box of integer weights with `l1Norm μ ≤ M`. -/
private def weightBox (n M : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset (fun _ : Fin n =>
    (Finset.range (2 * M + 1)).image (fun t : ℕ => (t : ℤ) - (M : ℤ)))).filter
    (fun μ => l1Norm μ ≤ M)

private lemma nat_le_sum_of_mem {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) {a : α} (ha : a ∈ s) : f a ≤ ∑ x ∈ s, f x := by
  rw [← Finset.add_sum_erase s f ha]
  omega

private lemma mem_weightBox {n M : ℕ} {μ : Fin n → ℤ} (h : l1Norm μ ≤ M) :
    μ ∈ weightBox n M := by
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, h⟩
  have hi : (μ i).natAbs ≤ l1Norm μ :=
    nat_le_sum_of_mem Finset.univ (fun j => (μ j).natAbs) (Finset.mem_univ i)
  have hle : (μ i).natAbs ≤ M := le_trans hi h
  refine Finset.mem_image.mpr ⟨(μ i + (M : ℤ)).toNat, Finset.mem_range.mpr ?_, ?_⟩ <;> omega

/-- Surjectivity of `evalFund` onto `IsWeylInvariant` over any commutative ring `R`. -/
private lemma evalFund_surjective {R : Type u} [CommRing R] {n : ℕ}
    (f : (Fin n → ℤ) →₀ R) (hinv : IsWeylInvariant f) :
    ∃ p : (Fin n → ℕ) →₀ R, evalFund p = f := by
  classical
  by_cases hf0 : f = 0
  · subst hf0; exact ⟨0, evalFund_zero⟩
  let M : ℕ := f.support.sup l1Norm
  have hM : ∀ μ ∈ f.support, l1Norm μ ≤ M := fun μ hμ => Finset.le_sup hμ
  suffices ∀ (k : ℕ) (g : (Fin n → ℤ) →₀ R),
      IsWeylInvariant g →
      (∀ μ ∈ g.support, l1Norm μ ≤ M) →
      (∀ wt₀ ∈ g.support, (∀ μ ∈ g.support, lexLe μ wt₀) →
        ((weightBox n M).filter (fun μ => lexLe μ wt₀)).card ≤ k) →
      ∃ p : (Fin n → ℕ) →₀ R, evalFund p = g by
    exact this (weightBox n M).card f hinv hM (fun _ _ _ => Finset.card_filter_le _ _)
  intro k
  induction k with
  | zero =>
    intro g _ hgM hcard
    by_cases hg0 : g = 0
    · subst hg0; exact ⟨0, evalFund_zero⟩
    · obtain ⟨wt₀, hwt₀, hmax⟩ := exists_lexMax_finset g.support
        (Finsupp.support_nonempty_iff.mpr hg0) id
      have hmem : wt₀ ∈ (weightBox n M).filter (fun μ => lexLe μ wt₀) :=
        Finset.mem_filter.mpr ⟨mem_weightBox (hgM wt₀ hwt₀), Or.inl rfl⟩
      have hpos := Finset.card_pos.mpr ⟨wt₀, hmem⟩
      have hle0 := hcard wt₀ hwt₀ hmax
      omega
  | succ k ih =>
    intro g hginv hgM hcard
    by_cases hg0 : g = 0
    · subst hg0; exact ⟨0, evalFund_zero⟩
    obtain ⟨wt₀, hwt₀, hmax⟩ := exists_lexMax_finset g.support
      (Finsupp.support_nonempty_iff.mpr hg0) id
    have hdom : IsDominant wt₀ := lexMax_isDominant hginv hwt₀ hmax
    let e₀ : Fin n → ℕ := domExp wt₀
    have he₀_wt : domWeight e₀ = wt₀ := domWeight_domExp hdom
    let term : (Fin n → ℤ) →₀ R := evalFund (Finsupp.single e₀ (g wt₀))
    let g' : (Fin n → ℤ) →₀ R := g - term
    have hterm_inv : IsWeylInvariant term := evalFund_isWeylInvariant _
    have hg'_inv : IsWeylInvariant g' := isWeylInvariant_sub hginv hterm_inv
    have hlead := hasMonicLead_evalMonomial (R := R) e₀
    rw [he₀_wt] at hlead
    have hterm_val : ∀ μ : Fin n → ℤ, term μ = g wt₀ * evalMonomial R e₀ μ := by
      intro μ
      dsimp only [term]
      rw [evalFund_single, laurentMul_apply]
      by_cases hgl : g wt₀ = 0
      · simp [hgl]
      · rw [Finsupp.sum_single_index (by simp)]
        by_cases hmem : μ ∈ (evalMonomial R e₀).support
        · rw [Finsupp.sum, Finset.sum_eq_single μ]
          · simp
          · intro ν _ hne'; rw [zero_add, if_neg hne']
          · intro h'; exact (h' hmem).elim
        · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
          apply Finset.sum_eq_zero
          intro ν hν
          dsimp only
          rw [zero_add, if_neg]
          intro heq'; exact hmem (heq' ▸ hν)
    have hg'_lt : ∀ μ ∈ g'.support, lexLt μ wt₀ ∧ l1Norm μ ≤ M := by
      intro μ hμ
      have hnz : g μ - term μ ≠ 0 := Finsupp.mem_support_iff.mp hμ
      have hne_wt₀ : μ ≠ wt₀ := by
        intro heq; subst heq
        apply hnz
        rw [hterm_val, hlead.1, mul_one, sub_self]
      have hor : g μ ≠ 0 ∨ term μ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hnz (by rw [hall.1, hall.2, sub_self])
      rcases hor with hgμ | htμ
      · have hle := hmax μ (Finsupp.mem_support_iff.mpr hgμ)
        rcases hle with heq | hlt
        · exact (hne_wt₀ heq).elim
        · exact ⟨hlt, hgM μ (Finsupp.mem_support_iff.mpr hgμ)⟩
      · rw [hterm_val] at htμ
        have hmon : evalMonomial R e₀ μ ≠ 0 := fun h0 => htμ (by rw [h0, mul_zero])
        have h2 := hlead.2 μ hmon
        rcases h2.1 with heq | hlt
        · exact (hne_wt₀ heq).elim
        · exact ⟨hlt, le_trans h2.2 (hgM wt₀ hwt₀)⟩
    have hg'_card : ∀ wt₁ ∈ g'.support, (∀ μ ∈ g'.support, lexLe μ wt₁) →
        ((weightBox n M).filter (fun μ => lexLe μ wt₁)).card ≤ k := by
      intro wt₁ hwt₁ _
      have hwt₁_lt : lexLt wt₁ wt₀ := (hg'_lt wt₁ hwt₁).1
      have hssub : (weightBox n M).filter (fun μ => lexLe μ wt₁) ⊂
          (weightBox n M).filter (fun μ => lexLe μ wt₀) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro μ hμ
          rcases Finset.mem_filter.mp hμ with ⟨hbox, hle⟩
          refine Finset.mem_filter.mpr ⟨hbox, ?_⟩
          rcases hle with rfl | hlt
          · exact Or.inr hwt₁_lt
          · exact Or.inr (lexLt_trans hlt hwt₁_lt)
        · intro heq
          have hwt₀_in : wt₀ ∈ (weightBox n M).filter (fun μ => lexLe μ wt₀) :=
            Finset.mem_filter.mpr ⟨mem_weightBox (hgM wt₀ hwt₀), Or.inl rfl⟩
          rw [← heq] at hwt₀_in
          rcases (Finset.mem_filter.mp hwt₀_in).2 with heq' | hlt'
          · rw [heq'] at hwt₁_lt; exact lexLt_irrefl _ hwt₁_lt
          · exact lexLt_asymm hwt₁_lt hlt'
      have hlt_card := Finset.card_lt_card hssub
      have hle_succ := hcard wt₀ hwt₀ hmax
      omega
    obtain ⟨p', hp'⟩ := ih g' hg'_inv (fun μ hμ => (hg'_lt μ hμ).2) hg'_card
    refine ⟨p' + Finsupp.single e₀ (g wt₀), ?_⟩
    rw [evalFund_add, hp']
    exact sub_add_cancel g term

end LexOrderAndLeadingWeight

section Part3

private lemma even_parity_evalMonomial {K : Type u} [Field K] (e : Fin 3 → ℕ)
    (μ : Fin 3 → ℤ) (hμ : evalMonomial K e μ ≠ 0) :
    2 ∣ ((∑ i : Fin 3, μ i) - (e 0 + e 2 : ℤ)) := by
  have hprod : ∀ {f g : (Fin 3 → ℤ) →₀ K} {pf pg : ℤ},
      (∀ ν, f ν ≠ 0 → 2 ∣ ((∑ i : Fin 3, ν i) - pf)) →
      (∀ ν, g ν ≠ 0 → 2 ∣ ((∑ i : Fin 3, ν i) - pg)) →
      ∀ τ, laurentMul f g τ ≠ 0 → 2 ∣ ((∑ i : Fin 3, τ i) - (pf + pg)) := by
    intro f g pf pg hf hg τ hτ
    rw [laurentMul_apply] at hτ
    have hex : ∃ ν₁ ∈ f.support, ∃ ν₂ ∈ g.support, ν₁ + ν₂ = τ := by
      by_contra hall; apply hτ
      apply Finset.sum_eq_zero; intro ν₁ hν₁
      apply Finset.sum_eq_zero; intro ν₂ hν₂
      dsimp only; rw [if_neg]; intro heq; exact hall ⟨ν₁, hν₁, ν₂, hν₂, heq⟩
    obtain ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩ := hex
    rcases hf ν₁ (Finsupp.mem_support_iff.mp hν₁) with ⟨q₁, hq₁⟩
    rcases hg ν₂ (Finsupp.mem_support_iff.mp hν₂) with ⟨q₂, hq₂⟩
    refine ⟨q₁ + q₂, ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    omega
  have hpow : ∀ {f : (Fin 3 → ℤ) →₀ K} {pf : ℤ} (m : ℕ),
      (∀ ν, f ν ≠ 0 → 2 ∣ ((∑ i : Fin 3, ν i) - pf)) →
      ∀ τ, laurentPow f m τ ≠ 0 → 2 ∣ ((∑ i : Fin 3, τ i) - (m : ℤ) * pf) := by
    intro f pf m hf
    induction m with
    | zero =>
      intro τ hτ
      have h0 : τ = 0 := by
        by_contra hne
        exact hτ (by rw [laurentPow, laurentOne, Finsupp.single_eq_of_ne hne])
      subst h0; simp
    | succ m ih =>
      intro τ hτ
      have h := hprod ih hf τ hτ
      have heq : (m : ℤ) * pf + pf = ((m + 1 : ℕ) : ℤ) * pf := by push_cast; rw [add_mul, one_mul]
      rwa [heq] at h
  have hgen : ∀ (k : Fin 3) (ν : Fin 3 → ℤ),
      fundOrbitSum K 3 k ν ≠ 0 → 2 ∣ ((∑ i : Fin 3, ν i) - ((k.val + 1 : ℕ) : ℤ)) := by
    intro k ν hν
    rw [fundOrbitSum_apply] at hν
    have horb : InFundOrbit 3 k ν := by
      by_contra hnot; rw [if_neg hnot] at hν; exact hν rfl
    have hu3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    have hsum_eq : ∑ i : Fin 3, ν i = ν 0 + ν 1 + ν 2 := by
      rw [hu3]; simp [add_assoc]
    rw [hsum_eq]
    have hcard_eq : (Finset.univ.filter (fun i : Fin 3 => ν i ≠ 0)).card =
        (if ν 0 ≠ 0 then 1 else 0) + (if ν 1 ≠ 0 then 1 else 0) + (if ν 2 ≠ 0 then 1 else 0) := by
      rw [Finset.card_filter, hu3]; simp [add_assoc]
    have hc := horb.2
    rw [hcard_eq] at hc
    rcases horb.1 0 with h0 | h0 | h0 <;>
    rcases horb.1 1 with h1 | h1 | h1 <;>
    rcases horb.1 2 with h2 | h2 | h2 <;>
    simp only [h0, h1, h2, ne_eq, not_true_eq_false, ↓reduceIte,
      Int.reduceNeg, one_ne_zero, not_false_eq_true, neg_eq_zero] at hc ⊢ <;>
    omega
  have h0 := hpow (e 0) (hgen 0)
  have h1 := hpow (e 1) (hgen 1)
  have h2 := hpow (e 2) (hgen 2)
  have h01 := hprod h0 h1
  have h012 := hprod h01 h2
  have heval_eq : evalMonomial K e =
      laurentMul
        (laurentMul (laurentPow (fundOrbitSum K 3 0) (e 0))
                    (laurentPow (fundOrbitSum K 3 1) (e 1)))
        (laurentPow (fundOrbitSum K 3 2) (e 2)) := by
    unfold evalMonomial
    have hfr : List.finRange 3 = [0, 1, 2] := by decide
    rw [hfr]
    simp [List.foldl, laurentMul_one_left]
  rw [heval_eq] at hμ
  rcases h012 μ hμ with ⟨q, hq⟩
  refine ⟨q + (e 1 : ℤ) + (e 2 : ℤ), ?_⟩
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hq
  push_cast at hq ⊢
  omega

private lemma inEvenSublattice_evalFund_iff {K : Type u} [Field K]
    (p : (Fin 3 → ℕ) →₀ K) :
    InEvenSublattice (evalFund p) ↔ ∀ e : Fin 3 → ℕ, p e ≠ 0 → 2 ∣ (e 0 + e 2) := by
  constructor
  · intro heven e hpe
    by_contra hodd
    let S_odd : Finset (Fin 3 → ℕ) := p.support.filter (fun e' => ¬ 2 ∣ (e' 0 + e' 2))
    have hS_ne : S_odd.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hpe, hodd⟩⟩
    obtain ⟨e₀, he₀, hmax⟩ := exists_lexMax_finset S_odd hS_ne domWeight
    have he₀_supp : e₀ ∈ p.support := (Finset.mem_filter.mp he₀).1
    have he₀_odd : ¬ 2 ∣ (e₀ 0 + e₀ 2) := (Finset.mem_filter.mp he₀).2
    have hsum3 : ∀ f : Fin 3 → ℤ, ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
      intro f
      have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      rw [hu]; simp [add_assoc]
    have hsum_dom : ∑ i : Fin 3, domWeight e₀ i = (e₀ 0 : ℤ) + 2 * (e₀ 1 : ℤ) + 3 * (e₀ 2 : ℤ) := by
      simp only [hsum3, domWeight]
      simp
      omega
    have hdom_odd : ¬ 2 ∣ (∑ i : Fin 3, domWeight e₀ i) := by
      rw [hsum_dom]
      intro hdvd
      apply he₀_odd
      rcases hdvd with ⟨q, hq⟩
      exact ⟨(q - e₀ 1 - e₀ 2).toNat, by omega⟩
    have heval : evalFund p (domWeight e₀) = p e₀ := by
      unfold evalFund
      rw [Finsupp.sum_apply]
      have hterm : ∀ e' ∈ p.support,
          laurentMul (Finsupp.single 0 (p e')) (evalMonomial K e') (domWeight e₀) =
          if e' = e₀ then p e₀ else 0 := by
        intro e' he'
        have hmul_val : laurentMul (Finsupp.single 0 (p e')) (evalMonomial K e') (domWeight e₀) =
            p e' * evalMonomial K e' (domWeight e₀) := by
          rw [laurentMul_apply]
          by_cases hp' : p e' = 0
          · simp [hp']
          · rw [Finsupp.sum_single_index (by simp)]
            by_cases hmem : domWeight e₀ ∈ (evalMonomial K e').support
            · rw [Finsupp.sum, Finset.sum_eq_single (domWeight e₀)]
              · simp
              · intro ν _ hne'; rw [zero_add, if_neg hne']
              · intro h'; exact (h' hmem).elim
            · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
              apply Finset.sum_eq_zero
              intro ν hν
              dsimp only
              rw [zero_add, if_neg]
              intro heq'; exact hmem (heq' ▸ hν)
        rw [hmul_val]
        by_cases hee : e' = e₀
        · subst hee
          rw [if_pos rfl, (hasMonicLead_evalMonomial (R := K) e').1, mul_one]
        · rw [if_neg hee]
          have h0 : evalMonomial K e' (domWeight e₀) = 0 := by
            by_contra hnz
            by_cases he'_odd : ¬ 2 ∣ (e' 0 + e' 2)
            · have he'_in : e' ∈ S_odd := Finset.mem_filter.mpr ⟨he', he'_odd⟩
              have hle := ((hasMonicLead_evalMonomial (R := K) e').2 (domWeight e₀) hnz).1
              rcases hmax e' he'_in with heq' | hlt'
              · exact hee (domWeight_injective heq')
              · rcases hle with heq'' | hlt''
                · exact hee (domWeight_injective heq''.symm)
                · exact lexLt_asymm hlt' hlt''
            · push Not at he'_odd
              have hpar := even_parity_evalMonomial e' (domWeight e₀) hnz
              apply hdom_odd
              rcases hpar with ⟨q₁, hq₁⟩
              rcases he'_odd with ⟨q₂, hq₂⟩
              exact ⟨q₁ + q₂, by omega⟩
          rw [h0, mul_zero]
      rw [Finsupp.sum]
      change ∑ a ∈ p.support, laurentMul (Finsupp.single 0 (p a)) (evalMonomial K a) (domWeight e₀) = p e₀
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos he₀_supp]
    have hnz : evalFund p (domWeight e₀) ≠ 0 := by
      rw [heval]
      exact Finsupp.mem_support_iff.mp he₀_supp
    exact hdom_odd (heven (domWeight e₀) hnz)
  · intro hall μ hμ
    unfold evalFund at hμ
    rw [Finsupp.sum_apply] at hμ
    have hex : ∃ e ∈ p.support,
        laurentMul (Finsupp.single 0 (p e)) (evalMonomial K e) μ ≠ 0 := by
      by_contra hnone
      apply hμ
      apply Finset.sum_eq_zero
      intro e he
      push Not at hnone
      exact hnone e he
    obtain ⟨e, he, hterm⟩ := hex
    have hmon : evalMonomial K e μ ≠ 0 := by
      intro h0
      apply hterm
      rw [laurentMul_apply]
      apply Finset.sum_eq_zero
      intro ν hν
      apply Finset.sum_eq_zero
      intro τ hτ
      dsimp only
      rw [if_neg]
      intro heq
      have hν0 : ν = 0 := by
        by_contra hne
        have := Finsupp.mem_support_iff.mp hν
        exact this (Finsupp.single_eq_of_ne hne)
      rw [hν0, zero_add] at heq
      subst heq
      exact Finsupp.mem_support_iff.mp hτ h0
    rcases even_parity_evalMonomial e μ hmon with ⟨q₁, hq₁⟩
    rcases hall e (Finsupp.mem_support_iff.mp he) with ⟨q₂, hq₂⟩
    exact ⟨q₁ + q₂, by omega⟩

private lemma part3_sublattice_obstruction (K : Type u) [Field K] :
    let u := laurentMul (fundOrbitSum K 3 ⟨0, by omega⟩) (fundOrbitSum K 3 ⟨0, by omega⟩)
    let v := laurentMul (fundOrbitSum K 3 ⟨2, by omega⟩) (fundOrbitSum K 3 ⟨2, by omega⟩)
    let w := laurentMul (fundOrbitSum K 3 ⟨0, by omega⟩) (fundOrbitSum K 3 ⟨2, by omega⟩)
    IsWeylInvariant u ∧ InEvenSublattice u ∧
    IsWeylInvariant v ∧ InEvenSublattice v ∧
    IsWeylInvariant w ∧ InEvenSublattice w ∧
    laurentMul w w = laurentMul u v ∧
    (¬ ∃ g : (Fin 3 → ℤ) →₀ K,
      IsWeylInvariant g ∧ InEvenSublattice g ∧ laurentMul w g = u) ∧
    (¬ ∃ g : (Fin 3 → ℤ) →₀ K,
      IsWeylInvariant g ∧ InEvenSublattice g ∧ laurentMul w g = v) ∧
    (∀ a b : (Fin 3 → ℤ) →₀ K,
      IsWeylInvariant a → InEvenSublattice a →
      IsWeylInvariant b → InEvenSublattice b →
      laurentMul a b = w →
      (∃ c : (Fin 3 → ℤ) →₀ K, laurentMul a c = laurentOne) ∨
      (∃ c : (Fin 3 → ℤ) →₀ K, laurentMul b c = laurentOne)) := by
  intro u v w
  let eu : Fin 3 → ℕ := fun i => if i = 0 then 2 else 0
  let ev : Fin 3 → ℕ := fun i => if i = 2 then 2 else 0
  let ew : Fin 3 → ℕ := fun i => if i = 0 ∨ i = 2 then 1 else 0
  have heval_eu : evalFund (Finsupp.single eu (1 : K)) = u := by
    rw [evalFund_single]
    change laurentMul laurentOne (evalMonomial K eu) = u
    rw [laurentMul_one_left]
    unfold evalMonomial
    have hfr : List.finRange 3 = [0, 1, 2] := by decide
    rw [hfr]
    simp [List.foldl, eu, laurentPow, laurentMul_one_left, laurentMul_one_right, u]
  have heval_ev : evalFund (Finsupp.single ev (1 : K)) = v := by
    rw [evalFund_single]
    change laurentMul laurentOne (evalMonomial K ev) = v
    rw [laurentMul_one_left]
    unfold evalMonomial
    have hfr : List.finRange 3 = [0, 1, 2] := by decide
    rw [hfr]
    simp [List.foldl, ev, laurentPow, laurentMul_one_left, laurentMul_one_right, v]
  have heval_ew : evalFund (Finsupp.single ew (1 : K)) = w := by
    rw [evalFund_single]
    change laurentMul laurentOne (evalMonomial K ew) = w
    rw [laurentMul_one_left]
    unfold evalMonomial
    have hfr : List.finRange 3 = [0, 1, 2] := by decide
    rw [hfr]
    simp [List.foldl, ew, laurentPow, laurentMul_one_left, laurentMul_one_right, w]
  have hu_inv : IsWeylInvariant u := heval_eu ▸ evalFund_isWeylInvariant _
  have hv_inv : IsWeylInvariant v := heval_ev ▸ evalFund_isWeylInvariant _
  have hw_inv : IsWeylInvariant w := heval_ew ▸ evalFund_isWeylInvariant _
  have hu_even : InEvenSublattice u := by
    rw [← heval_eu, inEvenSublattice_evalFund_iff]
    intro e he
    have : e = eu := by
      by_contra hne; exact he (Finsupp.single_eq_of_ne hne)
    subst this; simp [eu]
  have hv_even : InEvenSublattice v := by
    rw [← heval_ev, inEvenSublattice_evalFund_iff]
    intro e he
    have : e = ev := by
      by_contra hne; exact he (Finsupp.single_eq_of_ne hne)
    subst this; simp [ev]
  have hw_even : InEvenSublattice w := by
    rw [← heval_ew, inEvenSublattice_evalFund_iff]
    intro e he
    have : e = ew := by
      by_contra hne; exact he (Finsupp.single_eq_of_ne hne)
    subst this; simp [ew]
  have hrel : laurentMul w w = laurentMul u v := by
    rw [← heval_ew, ← heval_eu, ← heval_ev]
    simp only [← evalFund_mul, polyMul_single, one_mul]
    congr 1
    have heq : ew + ew = eu + ev := by
      funext i
      rcases i with ⟨val, hv⟩
      match val, hv with
      | 0, _ => simp [eu, ev, ew]
      | 1, _ => simp [eu, ev, ew]
      | 2, _ => simp [eu, ev, ew]
      | _ + 3, hv => omega
    rw [heq]
  have hnot_u : ¬ ∃ g : (Fin 3 → ℤ) →₀ K,
      IsWeylInvariant g ∧ InEvenSublattice g ∧ laurentMul w g = u := by
    rintro ⟨g, hginv, _, hwg⟩
    obtain ⟨q, rfl⟩ := evalFund_surjective g hginv
    rw [← heval_ew, ← heval_eu, ← evalFund_mul] at hwg
    have hpq := evalFund_injective _ _ hwg
    have heval_pt := congrArg (fun p => p eu) hpq
    rw [Finsupp.single_eq_same, polyMul_apply, Finsupp.sum_single_index (by simp)] at heval_pt
    have hzero : (q.sum fun e₂ b => if ew + e₂ = eu then (1 : K) * b else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro e₂ _
      dsimp only
      rw [if_neg]
      intro heq
      have h2 := congrFun heq 2
      simp [ew, eu] at h2
    rw [hzero] at heval_pt
    exact zero_ne_one heval_pt
  have hnot_v : ¬ ∃ g : (Fin 3 → ℤ) →₀ K,
      IsWeylInvariant g ∧ InEvenSublattice g ∧ laurentMul w g = v := by
    rintro ⟨g, hginv, _, hwg⟩
    obtain ⟨q, rfl⟩ := evalFund_surjective g hginv
    rw [← heval_ew, ← heval_ev, ← evalFund_mul] at hwg
    have hpq := evalFund_injective _ _ hwg
    have heval_pt := congrArg (fun p => p ev) hpq
    rw [Finsupp.single_eq_same, polyMul_apply, Finsupp.sum_single_index (by simp)] at heval_pt
    have hzero : (q.sum fun e₂ b => if ew + e₂ = ev then (1 : K) * b else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro e₂ _
      dsimp only
      rw [if_neg]
      intro heq
      have h0 := congrFun heq 0
      simp [ew, ev] at h0
    rw [hzero] at heval_pt
    exact zero_ne_one heval_pt
  have hirred : ∀ a b : (Fin 3 → ℤ) →₀ K,
      IsWeylInvariant a → InEvenSublattice a →
      IsWeylInvariant b → InEvenSublattice b →
      laurentMul a b = w →
      (∃ c : (Fin 3 → ℤ) →₀ K, laurentMul a c = laurentOne) ∨
      (∃ c : (Fin 3 → ℤ) →₀ K, laurentMul b c = laurentOne) := by
    intro a b hainv haeven hbinv hbeven hab
    obtain ⟨p, rfl⟩ := evalFund_surjective a hainv
    obtain ⟨q, rfl⟩ := evalFund_surjective b hbinv
    have hp_even := (inEvenSublattice_evalFund_iff p).mp haeven
    have hq_even := (inEvenSublattice_evalFund_iff q).mp hbeven
    rw [← evalFund_mul, ← heval_ew] at hab
    have hpq := evalFund_injective _ _ hab
    have hp_ne : p ≠ 0 := by
      intro h0; subst h0
      rw [polyMul_zero_left] at hpq
      have := congrArg (fun f => f ew) hpq
      simp at this
    have hq_ne : q ≠ 0 := by
      intro h0; subst h0
      rw [polyMul_zero_right] at hpq
      have := congrArg (fun f => f ew) hpq
      simp at this
    let toInt : (Fin 3 → ℕ) → (Fin 3 → ℤ) := fun e i => (e i : ℤ)
    have htoInt_inj : Function.Injective toInt := fun e₁ e₂ h => by
      funext i; exact Int.ofNat.inj (congrFun h i)
    obtain ⟨ep, hep, hpmax⟩ := exists_lexMax_finset p.support
      (Finsupp.support_nonempty_iff.mpr hp_ne) toInt
    obtain ⟨eq_, heq_, hqmax⟩ := exists_lexMax_finset q.support
      (Finsupp.support_nonempty_iff.mpr hq_ne) toInt
    have hmul_max : polyMul p q (ep + eq_) = p ep * q eq_ := by
      rw [polyMul_apply]
      have hinner : ∀ e₁ ∈ p.support,
          (q.sum fun e₂ b => if e₁ + e₂ = ep + eq_ then p e₁ * b else 0) =
          if e₁ = ep then p ep * q eq_ else 0 := by
        intro e₁ he₁
        by_cases h1 : e₁ = ep
        · subst h1
          rw [if_pos rfl, Finsupp.sum, Finset.sum_eq_single eq_]
          · simp
          · intro e₂ _ hne; rw [if_neg]; intro h; exact hne (add_left_cancel h)
          · intro h; exact (h heq_).elim
        · rw [if_neg h1]
          apply Finset.sum_eq_zero
          intro e₂ he₂
          dsimp only
          rw [if_neg]
          intro hsum
          have hsumZ : toInt e₁ + toInt e₂ = toInt ep + toInt eq_ := by
            funext i; simp only [toInt, Pi.add_apply]
            have := congrFun hsum i; simp only [Pi.add_apply] at this; omega
          have hpair := lexLe_add_eq_iff (hpmax e₁ he₁) (hqmax e₂ he₂) hsumZ
          exact h1 (htoInt_inj hpair.1)
      rw [Finsupp.sum, Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos hep]
    have hnz_max : polyMul p q (ep + eq_) ≠ 0 := by
      rw [hmul_max]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hep) (Finsupp.mem_support_iff.mp heq_)
    have hsum_ew : ep + eq_ = ew := by
      by_contra hne
      apply hnz_max
      rw [hpq, Finsupp.single_eq_of_ne hne]
    have h0 := congrFun hsum_ew 0
    have h1 := congrFun hsum_ew 1
    have h2 := congrFun hsum_ew 2
    simp only [Pi.add_apply, ew] at h0 h1 h2
    simp at h0 h1 h2
    rcases hp_even ep (Finsupp.mem_support_iff.mp hep) with ⟨kp, hkp⟩
    rcases hq_even eq_ (Finsupp.mem_support_iff.mp heq_) with ⟨kq, hkq⟩
    have hor : (ep 0 = 0 ∧ ep 1 = 0 ∧ ep 2 = 0) ∨ (eq_ 0 = 0 ∧ eq_ 1 = 0 ∧ eq_ 2 = 0) := by omega
    rcases hor with ⟨hp0, hp1, hp2⟩ | ⟨hq0, hq1, hq2⟩
    · left
      have hep0 : ep = 0 := by
        funext i
        rcases i with ⟨_ | _ | _ | h3⟩ <;> first | exact hp0 | exact hp1 | exact hp2 | omega
      have hp_const : p = Finsupp.single 0 (p 0) := by
        ext e
        by_cases he0 : e = 0
        · subst he0; simp
        · rw [Finsupp.single_eq_of_ne he0]
          by_contra hnz
          have hle := hpmax e (Finsupp.mem_support_iff.mpr hnz)
          rw [hep0] at hle
          have hgt : lexLt (toInt 0) (toInt e) := by
            have hex : ∃ j : ℕ, ∃ hj : j < 3, e ⟨j, hj⟩ ≠ 0 := by
              by_contra hall; apply he0; funext i; by_contra h'; exact hall ⟨i.val, i.isLt, h'⟩
            classical
            let j := Nat.find hex
            obtain ⟨hj, hjne⟩ := Nat.find_spec hex
            refine ⟨⟨j, hj⟩, fun r hr => ?_, ?_⟩
            · have hr0 : e r = 0 := by
                by_contra h'; exact Nat.find_min hex hr ⟨r.isLt, h'⟩
              simp [toInt, hr0]
            · simp only [toInt, Pi.zero_apply, Nat.cast_zero]
              exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hjne)
          rcases hle with heq' | hlt'
          · exact he0 (htoInt_inj heq')
          · exact lexLt_asymm hgt hlt'
      have hp0_ne : p 0 ≠ 0 := by
        rw [← hep0]; exact Finsupp.mem_support_iff.mp hep
      have heval_p : evalFund p = Finsupp.single 0 (p 0) := by
        rw [hp_const, evalFund_single, evalMonomial_zero, laurentMul_one_right,
          Finsupp.single_eq_same]
      refine ⟨Finsupp.single 0 (p 0)⁻¹, ?_⟩
      rw [heval_p, laurentMul_single, zero_add, mul_inv_cancel₀ hp0_ne]
      rfl
    · right
      have heq0 : eq_ = 0 := by
        funext i
        rcases i with ⟨_ | _ | _ | h3⟩ <;> first | exact hq0 | exact hq1 | exact hq2 | omega
      have hq_const : q = Finsupp.single 0 (q 0) := by
        ext e
        by_cases he0 : e = 0
        · subst he0; simp
        · rw [Finsupp.single_eq_of_ne he0]
          by_contra hnz
          have hle := hqmax e (Finsupp.mem_support_iff.mpr hnz)
          rw [heq0] at hle
          have hgt : lexLt (toInt 0) (toInt e) := by
            have hex : ∃ j : ℕ, ∃ hj : j < 3, e ⟨j, hj⟩ ≠ 0 := by
              by_contra hall; apply he0; funext i; by_contra h'; exact hall ⟨i.val, i.isLt, h'⟩
            classical
            let j := Nat.find hex
            obtain ⟨hj, hjne⟩ := Nat.find_spec hex
            refine ⟨⟨j, hj⟩, fun r hr => ?_, ?_⟩
            · have hr0 : e r = 0 := by
                by_contra h'; exact Nat.find_min hex hr ⟨r.isLt, h'⟩
              simp [toInt, hr0]
            · simp only [toInt, Pi.zero_apply, Nat.cast_zero]
              exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hjne)
          rcases hle with heq' | hlt'
          · exact he0 (htoInt_inj heq')
          · exact lexLt_asymm hgt hlt'
      have hq0_ne : q 0 ≠ 0 := by
        rw [← heq0]; exact Finsupp.mem_support_iff.mp heq_
      have heval_q : evalFund q = Finsupp.single 0 (q 0) := by
        rw [hq_const, evalFund_single, evalMonomial_zero, laurentMul_one_right,
          Finsupp.single_eq_same]
      refine ⟨Finsupp.single 0 (q 0)⁻¹, ?_⟩
      rw [heval_q, laurentMul_single, zero_add, mul_inv_cancel₀ hq0_ne]
      rfl
  exact ⟨hu_inv, hu_even, hv_inv, hv_even, hw_inv, hw_even, hrel, hnot_u, hnot_v, hirred⟩

end Part3

end OMA.P_mo_440976

theorem OMA.solution : type_of% @OMA.S_mo_440976.main := by
  refine ⟨OMA.P_mo_440976.part1_weight_lattice, ?_, OMA.P_mo_440976.part3_sublattice_obstruction⟩
  intro R _ n _
  refine ⟨fun k => ⟨OMA.P_mo_440976.fundOrbitSum_isWeylInvariant k, ?_, ?_⟩,
    OMA.P_mo_440976.evalFund_one,
    OMA.P_mo_440976.evalFund_add,
    OMA.P_mo_440976.evalFund_mul,
    OMA.P_mo_440976.evalFund_isWeylInvariant,
    OMA.P_mo_440976.evalFund_injective,
    OMA.P_mo_440976.evalFund_surjective⟩
  · intro μ hμ
    rw [OMA.P_mo_440976.fundOrbitSum_apply,
      if_pos ((OMA.P_mo_440976.exists_weyl_fundWeight_iff k μ).mp hμ)]
  · intro μ hμ
    rw [OMA.P_mo_440976.fundOrbitSum_apply,
      if_neg (fun horb => hμ ((OMA.P_mo_440976.exists_weyl_fundWeight_iff k μ).mpr horb))]
