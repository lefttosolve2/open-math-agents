import Mathlib

/-!
# Scissors congruence is hard even with the equal-volume promise

Source: https://mathoverflow.net/questions/335178 (Turbo)
Credit: @asternberg

We reduce coincidence of numbers of linear extensions to scissors
congruence of two convex polytopes of EQUAL volume in dimension 2m+1.
Chan and Pak (arXiv:2308.10214, Theorem 1.4) therefore exclude membership
in the polynomial hierarchy unless it collapses. This covers both versions.

Take m=(22k+15)^2, at least the size of either poset. Pad each by an
ordinal sum with a chain and label in a linear extension. This preserves
the two counts. At opposite ends of one convex body put right simplices
cut off at coordinate intercepts all 1 or half 2 and half 1/2. Swap the
two cuts to make the second body. Both have polynomial-size halfspace
descriptions. The rotated cones place one end beside the entire order
polytope of P and the other beside the entire order polytope of Q.

The theorem gives two-sided certificates. It checks the orthogonal end
coordinates, the exact three-piece dissection, the order-polytope
chambers and the equal volume factors. At equal counts match the left
chambers of one body to the right chambers of the other and vice versa.
At unequal counts a scalar Dehn invariant separates them.

For a D-dimensional right simplex with unit product of intercepts and
sloping normal c, set S=sum cᵢ². Its non-right ridges contribute
cᵢ√(S−cᵢ²) ⊗ arccos(cᵢ/√S), suppressing the common factor 1/(D−2)!.
This is the elementary Gram determinant formula. Apply rational linear
forms f,g to the two factors with g(π)=0. For a product with an order
chamber, the other ridge terms cancel between the two cut choices since
their volumes agree. The chamber volume is a common rational factor.
Thus 'reading' is the choice-dependent part removed from the common
body, in these units. This uses only necessity of the classical Dehn
invariant, in arbitrary dimension. No sufficiency conjecture is used.

The classical valuation law, the bit-complexity argument for clearing
denominators, and the complexity theorem of Chan and Pak are external
to the formal geometric and arithmetic certificates. See the PR for
the application, including integrality of all vertices after scaling.
-/

namespace OMA.S_mo_335178
open Real
noncomputable section

abbrev V (m : ℕ) := Fin m → ℝ
abbrev EndSpace (m : ℕ) := V m × ℝ
abbrev Space (m : ℕ) := V m × V m × ℝ
abbrev Relation (m : ℕ) := Fin m → Fin m → Prop
abbrev Probe := ℝ →ₗ[ℚ] ℚ
def side (k : ℕ) := 22*k+15
def half (k : ℕ) := 242*k^2+330*k+113
def L (m : ℕ) : ℝ := 32*(m+1)
def T (m : ℕ) : ℝ := 512*(m+1)^2
variable {m : ℕ}

def natural (P : Relation m) := ∀ i j, P i j → i < j
def Exts (P : Relation m) := {e : Equiv.Perm (Fin m) // ∀ i j, P i j → e i < e j}
def num (P : Relation m) := Nat.card (Exts P)
def anchor (i : Fin m) : ℝ := 32*(i.val+1)
def order (P : Relation m) (x : V m) :=
  (∀ i, 0 ≤ x i ∧ x i ≤ L m) ∧ ∀ i j, P i j → x i ≤ x j
def standard (x : V m) := (∀ i, 0 ≤ x i ∧ x i ≤ L m) ∧ Monotone x
def chamber {P : Relation m} (e : Exts P) (x : V m) :=
  standard (x ∘ e.val.symm)

/-- Reflection with normal (1,...,1,−1). -/
def rotate (z : EndSpace m) : EndSpace m :=
  let c := 2*((∑ i, z.1 i)-z.2)/((m:ℝ)+1)
  (fun i => z.1 i - c,z.2+c)
def sq (z : EndSpace m) := (∑ i, (z.1 i)^2) + z.2^2
def left (p : Space m) := rotate (p.2.1-anchor,p.2.2)
def right (p : Space m) := rotate (p.1-anchor,T m-p.2.2)
def orthant (z : EndSpace m) := (∀ i, 0 ≤ z.1 i) ∧ 0 ≤ z.2
def width (z : EndSpace m) := (∑ i, z.1 i)+z.2
def cut (U : Finset (Fin m)) (b : Bool) (z : EndSpace m) :=
  if b then 2*(∑ i ∈ U, z.1 i) + ((∑ i ∈ Uᶜ, z.1 i)+z.2)/2 else width z
def cap (U : Finset (Fin m)) (b : Bool) (z : EndSpace m) :=
  orthant z ∧ width z ≤ 4 ∧ 1 ≤ cut U b z

def base (P Q : Relation m) (p : Space m) :=
  order P p.1 ∧ order Q p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ T m ∧ orthant (left p) ∧ orthant (right p)
def center (P Q : Relation m) (p : Space m) :=
  base P Q p ∧ 4 ≤ width (left p) ∧ 4 ≤ width (right p)
def body (P Q : Relation m) (U : Finset (Fin m)) (b : Bool) (p : Space m) :=
  base P Q p ∧ 1 ≤ cut U b (left p) ∧ 1 ≤ cut U (!b) (right p)

def split (P Q : Relation m) (U : Finset (Fin m)) :=
  ∀ b p, body P Q U b p ↔ center P Q p ∨
    ((∃ e : Exts P, chamber e p.1) ∧ cap U b (left p)) ∨
    ((∃ e : Exts Q, chamber e p.2.1) ∧ cap U (!b) (right p))

def dist2 (p q : Space m) :=
  (∑ i, (p.1 i-q.1 i)^2) + (∑ i, (p.2.1 i-q.2.1 i)^2) + (p.2.2-q.2.2)^2

def matching (P Q : Relation m) (U : Finset (Fin m)) :=
  ∀ (e : Exts P) (d : Exts Q), ∃ f : Space m ≃ Space m,
    (∀ p q, dist2 (f p) (f q) = dist2 p q) ∧
    ∀ b p, (chamber e p.1 ∧ cap U b (left p)) ↔
      (chamber d (f p).2.1 ∧ cap U b (right (f p)))

def intercept (U : Finset (Fin m)) (b : Bool) :=
  if b then ((1:ℝ)/2)^U.card * 2^(Uᶜ.card+1) else 1
def ridge (f g : Probe) (c S : ℝ) := f (c * √(S-c^2)) * g (arccos (c/√S))
def tag (r : ℕ) (f g : Probe) (b : Bool) :=
  if b then (r:ℚ)*(ridge f g 2 (17*r/4) + ridge f g (1/2) (17*r/4))
  else (2*r:ℚ)*ridge f g 1 (2*r)
def reading (P Q : Relation m) (r : ℕ) (f g : Probe) (b : Bool) :=
  (num P:ℚ)*tag r f g b + (num Q:ℚ)*tag r f g (!b)

def certificates (P Q : Relation m) (r : ℕ) :=
  (num P = num Q ↔ Nonempty (Exts P ≃ Exts Q)) ∧
  (num P = num Q ↔ ∀ f g : Probe, g π = 0 →
    reading P Q r f g true = reading P Q r f g false)

theorem main :
    ∀ k m : ℕ, m = side k ^ 2 →
    m+1 = 2*half k ∧
    (∀ z : EndSpace m, rotate (rotate z) = z ∧ sq (rotate z) = sq z) ∧
    (∀ z w : EndSpace m, rotate (z-w) = rotate z - rotate w) ∧
    ∀ P Q : Relation m, natural P → natural Q →
    ∃ U : Finset (Fin m), U.card = half k ∧ Uᶜ.card + 1 = half k ∧
      intercept U true = intercept U false ∧ split P Q U ∧ matching P Q U ∧
      certificates P Q (half k) := by
  sorry

end
end OMA.S_mo_335178
