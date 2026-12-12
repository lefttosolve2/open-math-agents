import Mathlib

namespace OMA.S_mo_510564

def encNat (k : ℕ) : List Bool :=
  (Nat.bits k).flatMap (fun b => [true, b]) ++ [false, false]

def encList (l : List ℕ) : List Bool :=
  l.flatMap encNat

structure ECDLPInstance where
  p : ℕ
  a₁ : ℕ
  a₂ : ℕ
  a₃ : ℕ
  a₄ : ℕ
  a₆ : ℕ
  Px : ℕ
  Py : ℕ
  Qx : ℕ
  Qy : ℕ
  ℓ : ℕ

def ECDLPInstance.curve (d : ECDLPInstance) : WeierstrassCurve (ZMod d.p) :=
  ⟨d.a₁, d.a₂, d.a₃, d.a₄, d.a₆⟩

def ECDLPInstance.code (d : ECDLPInstance) : List Bool :=
  encNat d.p ++ encNat d.a₁ ++ encNat d.a₂ ++ encNat d.a₃ ++ encNat d.a₄ ++
    encNat d.a₆ ++ encNat d.Px ++ encNat d.Py ++ encNat d.Qx ++ encNat d.Qy ++ encNat d.ℓ

def HasCoords {p : ℕ} {W : WeierstrassCurve (ZMod p)} (x y : ℕ) (P : W.toAffine.Point) : Prop :=
  match P with
  | .zero => False
  | .some x' y' _ => x'.val = x ∧ y'.val = y

def IsValid (d : ECDLPInstance) : Prop :=
  ∃ (hfact : Fact d.p.Prime) (hW : d.curve.IsElliptic) (P Q : d.curve.toAffine.Point),
    letI := hfact
    letI := hW
    HasCoords (W := d.curve) d.Px d.Py P ∧ HasCoords (W := d.curve) d.Qx d.Qy Q ∧
      d.ℓ.Prime ∧ addOrderOf P = d.ℓ ∧ ∃ k : ℕ, Q = k • P

def IsDiscreteLog (d : ECDLPInstance) (a : ℕ) : Prop :=
  ∃ (hfact : Fact d.p.Prime) (hW : d.curve.IsElliptic) (P Q : d.curve.toAffine.Point),
    letI := hfact
    letI := hW
    HasCoords (W := d.curve) d.Px d.Py P ∧ HasCoords (W := d.curve) d.Qx d.Qy Q ∧
      a < d.ℓ ∧ a • P = Q

def SolvesECDLP (f : List Bool → ℕ) : Prop :=
  ∀ d : ECDLPInstance, IsValid d → IsDiscreteLog d (f d.code)

def IsPrimeFactorization (n : ℕ) (l : List ℕ) : Prop :=
  l.prod = n ∧ ∀ q ∈ l, q.Prime

structure OracleReduction where
  queries : Polynomial ℕ
  randomBits : Polynomial ℕ
  step : List Bool → List Bool
  finish : List Bool → List ℕ
  stepPoly : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) step)
  finishPoly : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    encList finish)

def run (R : OracleReduction) (f : List Bool → ℕ) (x r : List Bool) :
    ℕ → List Bool → List (List Bool) → List (List Bool) × List ℕ
  | 0, ans, qs => (qs, R.finish (x ++ r ++ ans))
  | k + 1, ans, qs =>
      let q := R.step (x ++ r ++ ans)
      if q = [] then (qs, R.finish (x ++ r ++ ans))
      else run R f x r k (ans ++ encNat (f q)) (qs ++ [q])

def tape (t m : ℕ) : List Bool :=
  (List.range m).map (fun i => t.testBit i)

def OracleReduction.queriesOf (R : OracleReduction) (f : List Bool → ℕ) (x r : List Bool) :
    List (List Bool) :=
  (run R f x r (R.queries.eval x.length) [] []).1

def OracleReduction.outputOf (R : OracleReduction) (f : List Bool → ℕ) (x r : List Bool) : List ℕ :=
  (run R f x r (R.queries.eval x.length) [] []).2

def OracleReduction.QueriesValid (R : OracleReduction) (f : List Bool → ℕ) (x r : List Bool) :
    Prop :=
  ∀ q ∈ R.queriesOf f x r,
    q.length ≤ R.queries.eval x.length ∧ ∃ d : ECDLPInstance, IsValid d ∧ d.code = q

noncomputable def OracleReduction.success (R : OracleReduction) (f : List Bool → ℕ)
    (n t : ℕ) : Bool := by
  classical
  exact decide (R.QueriesValid f (encNat n) (tape t (R.randomBits.eval (encNat n).length)) ∧
    IsPrimeFactorization n (R.outputOf f (encNat n) (tape t (R.randomBits.eval (encNat n).length))))

noncomputable def OracleReduction.successCount (R : OracleReduction) (f : List Bool → ℕ)
    (n : ℕ) : ℕ :=
  ((Finset.range (2 ^ R.randomBits.eval (encNat n).length)).filter
    (fun t => R.success f n t = true)).card

def OracleReduction.ReducesFactoring (R : OracleReduction) : Prop :=
  ∀ (f : List Bool → ℕ), SolvesECDLP f → ∀ n : ℕ, 2 ≤ n →
    let m := R.randomBits.eval (encNat n).length
    2 * 2 ^ m ≤ 3 * R.successCount f n

theorem main : ∃ R : OracleReduction, R.ReducesFactoring := by
  sorry

end OMA.S_mo_510564
