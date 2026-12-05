import Mathlib

/-!
# Instability of the Sherman–Morrison formula and stabilization by iterative refinement

Source: https://arxiv.org/abs/2510.01696
Authors: Behnam Hashemi, Yuji Nakatsukasa

The conjecture in the abstract and Section 5 for Algorithms 1–2 and the
normwise backward error (3.1). A fixed safety margin means that the two
condition numbers, multiplied by unit roundoff, are at most a constant
strictly between zero and one, independent of the working precision.
The rounding model uses binary rounding to nearest with ties to even,
with unbounded exponents. Section 4 specifies rounding the dot product
before adding one in the denominator. Division by zero has no finite
output. The base solves satisfy the normwise perturbation bound (3.3).
-/

namespace OMA.S_arxiv_2510_01696

/-- There are `p` fraction bits and one leading significand bit. -/
def eps (p : ℕ) : ℚ := 1 / (2 * 2 ^ p)

def nearestEven (x : ℚ) : ℤ :=
  let k := ⌊x⌋
  if x - k < 1 / 2 then k
  else if 1 / 2 < x - k then k + 1
  else if k % 2 = 0 then k else k + 1

def fl (p : ℕ) (x : ℚ) : ℚ :=
  if x = 0 then 0 else
    let scale := (2 : ℚ) ^ p / (2 : ℚ) ^ Int.log 2 |x|
    (nearestEven (scale * x) : ℚ) / scale

abbrev V (n : ℕ) := Fin n → ℚ
abbrev M (n : ℕ) := Fin n → Fin n → ℚ

def dot {n : ℕ} (p : ℕ) (v x : V n) : ℚ :=
  (List.ofFn (fun i => fl p (v i * x i))).foldl (fun a b => fl p (a + b)) 0

def update {n : ℕ} (A : M n) (u v : V n) : M n :=
  fun i j => A i j + u i * v j

def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2

def mulVec {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, A i j * x j

noncomputable def opNorm {n : ℕ} (A : Fin n → Fin n → ℝ) : ℝ :=
  sSup {r | ∃ x, normSq x ≤ 1 ∧ r = Real.sqrt (normSq (mulVec A x))}

/-- Upper and lower squared singular-value bounds give the 2-norm condition bound. -/
def safe {n : ℕ} (p : ℕ) (margin : ℚ) (A : M n) : Prop :=
  ∃ l h : ℝ, 0 < l ∧ h * (eps p : ℝ)^2 ≤ l * (margin : ℝ)^2 ∧
    ∀ x : Fin n → ℝ, l * normSq x ≤ normSq (mulVec (fun i j => ↑(A i j)) x) ∧
      normSq (mulVec (fun i j => ↑(A i j)) x) ≤ h * normSq x

def representable {n : ℕ} (p : ℕ) (v : V n) : Prop :=
  ∀ i, fl p (v i) = v i

def stableSolve {n : ℕ} (p : ℕ) (C : ℝ) (A : M n) (solve : V n → V n) : Prop :=
  ∀ b, representable p b →
    representable p (solve b) ∧
    ∃ E : Fin n → Fin n → ℝ,
      opNorm E ≤ C * (eps p : ℝ) * opNorm (fun i j => ↑(A i j)) ∧
      mulVec (fun i j => ↑(A i j) + E i j) (fun i => ↑(solve b i)) = fun i => ↑(b i)

def divide (p : ℕ) (a b : ℚ) : Option ℚ :=
  if b = 0 then none else some (fl p (a / b))

def denominator {n : ℕ} (p : ℕ) (v z : V n) : ℚ :=
  fl p (1 + dot p v z)

def smIR {n : ℕ} (p : ℕ) (A : M n) (u v b : V n) (solve : V n → V n) :
    ℕ → Option (V n)
  | 0 => do
      let y := solve b
      let z := solve u
      let θ ← divide p (dot p v y) (denominator p v z)
      pure (fun i => fl p (y i - fl p (θ * z i)))
  | k + 1 => do
      let x ← smIR p A u v b solve k
      let r := fun i => fl p (fl p (b i - dot p (A i) x) - fl p (dot p v x * u i))
      let yr := solve r
      let z := solve u
      let θr ← divide p (dot p v yr) (denominator p v z)
      pure (fun i => fl p (fl p (x i + yr i) - fl p (θr * z i)))

noncomputable def backwardStable {n : ℕ} (p : ℕ) (C : ℝ) (B : M n) (b x : V n) :
    Prop :=
  let B' := fun (i j : Fin n) => (B i j : ℝ)
  let x' := fun (i : Fin n) => (x i : ℝ)
  let b' := fun (i : Fin n) => (b i : ℝ)
  Real.sqrt (normSq (fun i => b' i - mulVec B' x' i)) ≤
    C * (eps p : ℝ) * (opNorm B' * Real.sqrt (normSq x') + Real.sqrt (normSq b'))

/-- Abstract and Section 5, fixed-precision Sherman–Morrison with iterative refinement. -/
theorem main :
    ∀ (n : ℕ) (solverBound : ℝ), 0 < n → 0 < solverBound →
      ∃ (margin : ℚ) (C : ℝ) (p₀ : ℕ), 0 < margin ∧ margin < 1 ∧ 0 < C ∧
        ∀ (p : ℕ), p₀ ≤ p → ∀ (A : M n) (u v b : V n) (solve : V n → V n),
          (∀ i, representable p (A i)) → representable p u → representable p v →
          representable p b → stableSolve p solverBound A solve →
          safe p margin A → safe p margin (update A u v) →
          ∃ k x, smIR p A u v b solve k = some x ∧
            backwardStable p C (update A u v) b x := by
  sorry

end OMA.S_arxiv_2510_01696
