import Mathlib

/-!
# Taut chains of rigid equilateral triangles

Source: https://mathoverflow.net/questions/182790 (Joseph O'Rourke)
Credit: @asternberg

We use a frictionless, weightless global maximum-extension model. Each
link is the closed tube of radius r about a unit equilateral triangle,
so joints are rounded. Touching is allowed. Pull at a chosen centerline
corner of each end triangle, labeled 0. Consecutive pairs interlock and
other pairs do not. The linkage test is that both triangular boundaries
meet the other filled triangle. With disjoint centerlines this is the
usual interleaving of the two plane sections. This specifies pairwise
linking, without a prescribed starting configuration or dynamical law.

First, for arbitrary n and r we give a uniform algorithm returning a
finite polynomial sign test on r and the vertex coordinates for exactly
all preferred placements. The test compares against all configurations.
In particular all orientations, up to choice of frame, can be read from
the side vectors. No coplanarity or repeating pattern is required.

Second, there is a closed form for the maximum axial advance and the
unique angle there in the parallel-base model suggested by the picture.
Use longitudinal coordinate x and transverse coordinate √3 y. The first
base runs from 0 to 1 and the next from s to s+1. Their planes meet in
a line parallel to the bases. The two base offsets from that line are
√3 a and √3 b, and c is the cosine between the transverse directions
toward the apices. The line cuts the two filled triangles in intervals
[a,1-a] and [s+b,s+1-b]. All three sides are tested. Set d = 2r.

The optimum cosine is (2-√17)/13, giving about 99.4 degrees between
those directions. In particular a perpendicular choice is strictly
suboptimal in this model. For d ≤ 1/6 the advance leaves at least d
axial clearance even for next-nearest links in a repetition.
-/

namespace OMA.S_mo_182790
noncomputable section

abbrev Vec := ℝ × ℝ × ℝ
abbrev Layout := ℕ → ℕ → Vec

def norm2 (x : Vec) := x.1*x.1 + x.2.1*x.2.1 + x.2.2*x.2.2
def gap (p q : Vec) := norm2 (p-q)
def lerp (p q : Vec) (t : ℝ) := (1-t) • p + t • q
def atSide (P : Layout) (i k : ℕ) (t : ℝ) := lerp (P i k) (P i ((k+1)%3)) t
def face (P : Layout) (i : ℕ) (u v : ℝ) :=
  (1-u-v) • P i 0 + u • P i 1 + v • P i 2

def equilateral (P : Layout) (i : ℕ) : Prop :=
  ∀ k ∈ List.range 3, gap (P i k) (P i ((k+1)%3)) = 1

def free (r : ℝ) (P : Layout) (i j : ℕ) : Prop :=
  ∀ k ∈ List.range 3, ∀ l ∈ List.range 3, ∀ t u : ℝ,
    0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 →
      (2*r)^2 ≤ gap (atSide P i k t) (atSide P j l u)

def hits (P : Layout) (i j : ℕ) : Prop :=
  ∃ k ∈ List.range 3, ∃ t u v : ℝ,
    0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ atSide P i k t = face P j u v

def chain (n : ℕ) (r : ℝ) (P : Layout) : Prop :=
  (∀ i ∈ List.range n, equilateral P i) ∧
  ∀ i ∈ List.range n, ∀ j ∈ List.range n, i < j →
    free r P i j ∧ ((hits P i j ∧ hits P j i) ↔ j=i+1)

def reach (n : ℕ) (P : Layout) := gap (P 0 0) (P (n-1) 0)
def preferred (n : ℕ) (r : ℝ) (P : Layout) : Prop :=
  chain n r P ∧ ∀ Q, chain n r Q → reach n Q ≤ reach n P

abbrev Poly := List (List ℕ × ℕ × ℕ)
abbrev Test := List (List (Poly × ℕ))

def dataAt (r : ℝ) (P : Layout) (k : ℕ) : ℝ :=
  if k = 0 then r else
  let z := (k-1).unpair
  let p := P z.1.unpair.1 z.1.unpair.2
  if z.2=0 then p.1 else if z.2=1 then p.2.1 else p.2.2

def value (r : ℝ) (P : Layout) (A : Poly) : ℝ :=
  (A.map fun t => ((t.2.1:ℝ)-t.2.2) *
    ∏ i ∈ Finset.range t.1.length, (dataAt r P i)^(t.1.getD i 0)).sum

def passes (r : ℝ) (P : Layout) (T : Test) : Prop :=
  ∃ c ∈ T, ∀ l ∈ c,
    (if value r P l.1 = 0 then 0 else if 0 < value r P l.1 then 1 else 2 : ℕ) = l.2

def edge (x y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ x ∧ y ≤ 1-x ∧ (y=0 ∨ y=x ∨ y=1-x)

def separation (c a b s x y u v : ℝ) :=
  (x-s-u)^2 + 3*((y-a)^2+(v-b)^2-2*c*(y-a)*(v-b))

def aligned (d c a b s : ℝ) : Prop :=
  -1 < c ∧ c < 1 ∧ 0 < a ∧ a < 1/2 ∧ 0 < b ∧ b < 1/2 ∧
  |a-b| < s ∧ s < 1-a-b ∧
  ∀ x y u v, edge x y → edge u v → d^2 ≤ separation c a b s x y u v

def T := (11+Real.sqrt 17)/13
def A := Real.sqrt (1/(3*T*(2-T)))
def B := Real.sqrt (1+2/(3*T))
def advance (d : ℝ) := 1-d*(2*A+B)

theorem main :
    (∃ classify : ℕ → Test, Primrec classify ∧
      ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 0 < r → ∀ P, passes r P (classify n) ↔ preferred n r P) ∧
    ∀ d : ℝ, 0 < d → d ≤ 1/5 →
      aligned d (1-T) (d*A) (d*A) (advance d) ∧
      (∀ c a b s, aligned d c a b s → s ≤ advance d ∧
        (s=advance d → c=1-T ∧ a=d*A ∧ b=d*A)) ∧
      (d ≤ 1/6 → 1+d ≤ 2*advance d) := by
  sorry

end
end OMA.S_mo_182790
