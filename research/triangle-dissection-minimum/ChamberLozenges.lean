import PhysicalLatticeTable

namespace TriLower.TwoUnmatched
/-- The two lattice axes constraining a closed unit-shape rhombus. The third
axis is their sum, or their difference, in triangular-lattice coordinates. -/
inductive Axes | xy | xw | yw deriving DecidableEq

structure Lozenge where
  axes : Axes
  a : ℤ
  b : ℤ
  side : ℕ

def band (a : ℤ) (d : ℕ) (u : ℤ) : Prop := 4*a≤u ∧ u≤4*(a+d)

def Lozenge.covers (r : Lozenge) (x y : ℤ) : Prop :=
  match r.axes with
  | .xy => band r.a r.side x ∧ band r.b r.side y
  | .xw => band r.a r.side x ∧ band r.b r.side (x+y)
  | .yw => band r.a r.side y ∧ band r.b r.side (x+y)

private def top (r : Lozenge) : ℤ :=
  if r.axes = .xy then r.b+r.side else r.a+r.side

private theorem below_top (r : Lozenge) (pos : 0<r.side) (bad : r.axes ≠ .xw) :
    ∃ k : ℤ, r.covers (4*k+2) (4*top r-1) ∧ ¬r.covers (4*k+2) (4*top r+1) := by
  cases r with
  | mk ax a b s =>
    change 0<s at pos
    cases ax with
    | xy =>
      refine ⟨a,?_⟩
      simp [Lozenge.covers,top,band]
      omega
    | xw => contradiction
    | yw =>
      refine ⟨b-(a+s),?_⟩
      simp [Lozenge.covers,top,band]
      omega

private theorem crosses_level (r : Lozenge) (k L : ℤ)
    (hi : r.covers (4*k+2) (4*L+1)) (lo : ¬r.covers (4*k+2) (4*L-1)) :
    r.axes≠.xw ∧ L<top r := by
  cases r with
  | mk ax a b s =>
    cases ax <;> simp [Lozenge.covers,top,band] at * <;> omega

/-- Every finite tiling of an integral x,(x+y)-rectangle by positive integral
lattice lozenges has the same orientation as the rectangle. The hypotheses only
test quarter-lattice points straddling the interior of each horizontal unit edge.
These points lie off all three families of lattice lines. -/
theorem lozenges_align {ι : Type*} [Fintype ι] (R : ι → Lozenge) (a b : ℤ) (h u : ℕ)
    (pos : ∀ i, 0<(R i).side)
    (inside : ∀ i k L : _, (R i).covers (4*k+2) (4*L-1) →
        band a h (4*k+2) ∧ band b u ((4*k+2)+(4*L-1)))
    (cover : ∀ k L : ℤ, band a h (4*k+2) → band b u ((4*k+2)+(4*L+1)) →
        ∃ i, (R i).covers (4*k+2) (4*L+1))
    (apart : ∀ i j k L, (R i).covers (4*k+2) (4*L-1) →
        (R j).covers (4*k+2) (4*L-1) → i=j) : ∀ i, (R i).axes=.xw := by
  classical
  intro i
  by_contra bad
  let F := Finset.univ.filter (fun j => (R j).axes≠.xw)
  have mem (j : ι) : j ∈ F ↔ (R j).axes≠.xw := by simp [F]
  obtain ⟨m,hm,maximal⟩ := Finset.exists_max_image F (fun j=>top (R j)) ⟨i,(mem i).mpr bad⟩
  obtain ⟨k,below,above⟩ := below_top (R m) (pos m) ((mem m).mp hm)
  have hc := inside m k _ below
  have next : band b u ((4*k+2)+(4*top (R m)+1)) := by
    rcases hc with ⟨_,q⟩
    unfold band at q ⊢
    omega
  obtain ⟨j,hj⟩ := cover k _ hc.1 next
  have miss : ¬(R j).covers (4*k+2) (4*top (R m)-1) := by
    intro other
    have e := apart j m k _ other below
    exact above (e ▸ hj)
  obtain ⟨jb,greater⟩ := crosses_level (R j) k _ hj miss
  exact (not_lt_of_ge (maximal j ((mem j).mpr jb))) greater

end TriLower.TwoUnmatched
