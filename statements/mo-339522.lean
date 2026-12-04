import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic

namespace OMA.S_mo_339522

/-- Orientation-reversing involution on oriented darts `Fin numEdges × Bool`. -/
def dartRev (numEdges : ℕ) : Equiv.Perm (Fin numEdges × Bool) where
  toFun d := (d.1, !d.2)
  invFun d := (d.1, !d.2)
  left_inv d := Prod.ext rfl (Bool.not_not d.2)
  right_inv d := Prod.ext rfl (Bool.not_not d.2)

/-- Finite connected genus-zero combinatorial map with one distinguished unbounded face (`none`),
representing a compact connected simply-connected planar 2-complex. -/
structure PlanarDiskComplex where
  numVertices : ℕ
  numEdges : ℕ
  numFaces : ℕ
  src : Fin numEdges × Bool → Fin numVertices
  rot : Equiv.Perm (Fin numEdges × Bool)
  leftFace : Fin numEdges × Bool → Option (Fin numFaces)
  faces_pos : 0 < numFaces
  rot_src : ∀ d, src (rot d) = src d
  rot_sameCycle : ∀ d₁ d₂, src d₁ = src d₂ → Equiv.Perm.SameCycle rot d₁ d₂
  src_surj : Function.Surjective src
  leftFace_faceNext :
    ∀ d, leftFace (((dartRev numEdges).trans rot.symm) d) = leftFace d
  leftFace_sameCycle :
    ∀ d₁ d₂, leftFace d₁ = leftFace d₂ →
      Equiv.Perm.SameCycle ((dartRev numEdges).trans rot.symm) d₁ d₂
  face_surj : ∀ f : Fin numFaces, ∃ d, leftFace d = some f
  outer_nonempty : ∃ d, leftFace d = none
  connected :
    ∀ u v : Fin numVertices,
      Relation.ReflTransGen
        (fun a b => ∃ d : Fin numEdges × Bool, src d = a ∧ src (dartRev numEdges d) = b) u v
  euler_disk : numVertices + numFaces = numEdges + 1

/-- Boundary-traversal permutation sending each dart to the next dart around its left face. -/
def PlanarDiskComplex.faceNext (K : PlanarDiskComplex) :
    Equiv.Perm (Fin K.numEdges × Bool) :=
  (dartRev K.numEdges).trans K.rot.symm

/-- Valence (number of outgoing darts, counting each loop twice) of a vertex `v` in `K`. -/
def PlanarDiskComplex.vertexDegree (K : PlanarDiskComplex) (v : Fin K.numVertices) : ℕ :=
  (Finset.univ.filter (fun d : Fin K.numEdges × Bool => K.src d = v)).card

/-- A vertex lies on the outer boundary when it is the source of a dart facing `none`. -/
def PlanarDiskComplex.IsBoundaryVertex (K : PlanarDiskComplex) (v : Fin K.numVertices) : Prop :=
  ∃ d : Fin K.numEdges × Bool, K.src d = v ∧ K.leftFace d = none

/-- Weinbaum's necessary disk-shape condition: no valence-2 vertices (except possibly the unique
vertex of a single-cell loop disk), no internal valence-1 vertices, and every bounded 2-cell
closure a closed 2-cell. -/
structure PlanarDiskComplex.IsWeinbaumDiskShape (K : PlanarDiskComplex) : Prop where
  no_valence_two :
    ∀ v : Fin K.numVertices, K.vertexDegree v = 2 → K.numFaces = 1 ∧ K.numVertices = 1
  no_internal_valence_one :
    ∀ v : Fin K.numVertices, K.vertexDegree v = 1 → K.IsBoundaryVertex v
  closed_two_cells :
    ∀ (f : Fin K.numFaces) (d₁ d₂ : Fin K.numEdges × Bool),
      K.leftFace d₁ = some f → K.leftFace d₂ = some f → K.src d₁ = K.src d₂ → d₁ = d₂

/-- Free-group literal on `n` generators (`true` for `x_i`, `false` for `x_i⁻¹`). -/
abbrev FreeLiteral (n : ℕ) : Type := Fin n × Bool

/-- Formal inverse of a free-group literal. -/
def freeLiteralInv {n : ℕ} (a : FreeLiteral n) : FreeLiteral n := (a.1, !a.2)

/-- A cyclic word `w : ZMod L → FreeLiteral n` is cyclically reduced when `0 < L` and no two
cyclically consecutive letters are formal inverses. -/
def IsCyclicallyReducedWord {n L : ℕ} (w : ZMod L → FreeLiteral n) : Prop :=
  0 < L ∧ ∀ i : ZMod L, w (i + 1) ≠ freeLiteralInv (w i)

/-- Two indices `i, j : ZMod L` lie in the same cyclic rotational-symmetry orbit of `w`. -/
def SameRelatorOrbit {n L : ℕ} (w : ZMod L → FreeLiteral n) (i j : ZMod L) : Prop :=
  ∃ p : ZMod L, (∀ k : ZMod L, w (k + p) = w k) ∧ i + p = j

/-- Relator index traversed at elementary step `t` along a dart whose bounded left face has
orientation `sgn` and start index `pos`. -/
def dartRelatorSlot {L : ℕ} (sgn : Bool) (pos : ZMod L) (t : ℕ) : ZMod L :=
  if sgn then pos + (t : ZMod L) else pos - 1 - (t : ZMod L)

/-- Free-group literal read at elementary step `t` along a bounded-face dart. -/
def dartRelatorLabel {n L : ℕ} (w : ZMod L → FreeLiteral n)
    (sgn : Bool) (pos : ZMod L) (t : ℕ) : FreeLiteral n :=
  if sgn then w (dartRelatorSlot sgn pos t)
  else freeLiteralInv (w (dartRelatorSlot sgn pos t))

/-- Reduced one-relator disk diagram realization of `K` over a one-relator presentation complex
with cyclically reduced attaching word `relator`. -/
structure OneRelatorRealization (K : PlanarDiskComplex) where
  numGens : ℕ
  relLen : ℕ
  relator : ZMod relLen → FreeLiteral numGens
  cycReduced : IsCyclicallyReducedWord relator
  edgeLen : Fin K.numEdges → ℕ
  edgeLen_pos : ∀ e, 0 < edgeLen e
  faceOrient : Fin K.numFaces → Bool
  dartStart : Fin K.numEdges × Bool → ZMod relLen
  face_perimeter :
    ∀ f : Fin K.numFaces,
      ∑ d ∈ Finset.univ.filter (fun d => K.leftFace d = some f), edgeLen d.1 = relLen
  dartStart_faceNext :
    ∀ (d : Fin K.numEdges × Bool) (f : Fin K.numFaces),
      K.leftFace d = some f →
        dartStart (K.faceNext d) =
          if faceOrient f then dartStart d + (edgeLen d.1 : ZMod relLen)
          else dartStart d - (edgeLen d.1 : ZMod relLen)
  shared_edge_label :
    ∀ (e : Fin K.numEdges) (f₀ f₁ : Fin K.numFaces) (t : ℕ),
      t < edgeLen e →
      K.leftFace (e, false) = some f₀ →
      K.leftFace (e, true) = some f₁ →
        dartRelatorLabel relator (faceOrient f₁) (dartStart (e, true))
            (edgeLen e - 1 - t) =
          freeLiteralInv
            (dartRelatorLabel relator (faceOrient f₀) (dartStart (e, false)) t)
  shared_edge_reduced :
    ∀ (e : Fin K.numEdges) (f₀ f₁ : Fin K.numFaces) (t : ℕ),
      t < edgeLen e →
      K.leftFace (e, false) = some f₀ →
      K.leftFace (e, true) = some f₁ →
        ¬ SameRelatorOrbit relator
            (dartRelatorSlot (faceOrient f₀) (dartStart (e, false)) t)
            (dartRelatorSlot (faceOrient f₁) (dartStart (e, true))
              (edgeLen e - 1 - t))

/-- A planar disk complex is one-relator realizable when it admits a `OneRelatorRealization`. -/
def PlanarDiskComplex.IsOneRelatorRealizable (K : PlanarDiskComplex) : Prop :=
  Nonempty (OneRelatorRealization K)

/-- Does every finite connected simply-connected planar 2-complex without valence-2 vertices
(except the single-cell loop disk), without internal valence-1 vertices, and with every bounded
2-cell closure a closed 2-cell arise as the valence-2-suppressed shape of a reduced disk diagram
over some cyclically reduced one-relator group presentation? -/
theorem main :
    ∀ K : PlanarDiskComplex, K.IsWeinbaumDiskShape → K.IsOneRelatorRealizable := by
  sorry

end OMA.S_mo_339522
