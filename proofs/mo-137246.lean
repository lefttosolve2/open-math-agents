import OMAStatements.S_mo_137246

namespace OMA.X_mo_137246

open OMA.S_mo_137246

/-- Encode a dart by four times its vertex label plus its port. -/
def code {n : ℕ} (d : Dart n) : ℕ := 4 * d.1.val + d.2.val

def decode (n : ℕ) (hn : 0 < n) (m : ℕ) : Dart n :=
  (⟨(m / 4) % n, Nat.mod_lt _ hn⟩, ⟨m % 4, Nat.mod_lt _ (by decide)⟩)

def fromTables (n : ℕ) (hn : 0 < n) (reversal circuit : List ℕ)
    (faces : List (List ℕ)) : PlaneCircuit n where
  reverse d := decode n hn (reversal.getD (code d) 0)
  boundary f := (faces.getD f.val []).map (decode n hn)
  circuit := circuit.map (decode n hn)

def base : PlaneCircuit 8 :=
  fromTables 8 (by decide)
    [6, 9, 25, 29, 14, 10, 0, 28, 17, 1, 5, 13, 18, 11, 4, 23,
     26, 8, 12, 22, 31, 27, 19, 15, 30, 2, 16, 21, 7, 3, 24, 20]
    [0, 4, 12, 16, 24, 28, 5, 8, 19, 20, 29, 1, 11, 15, 21, 25]
    [[0, 7, 29],
     [1, 10, 6],
     [2, 26, 17, 9],
     [3, 30, 25],
     [4, 15, 20, 28],
     [5, 11, 14],
     [8, 18, 13],
     [12, 19, 23],
     [16, 27, 22],
     [21, 24, 31]]

def cover : PlaneCircuit 24 :=
  fromTables 24 (by decide)
    [38, 41, 25, 29, 14, 10, 32, 28, 17, 33, 5, 13, 18, 11, 4, 23,
     26, 8, 12, 22, 31, 27, 19, 15, 30, 2, 16, 21, 7, 3, 24, 20,
     6, 9, 57, 61, 46, 42, 0, 60, 49, 1, 37, 45, 50, 43, 36, 55,
     58, 40, 44, 54, 63, 91, 51, 47, 94, 34, 48, 85, 39, 35, 88, 52,
     70, 73, 89, 93, 78, 74, 64, 92, 81, 65, 69, 77, 82, 75, 68, 87,
     90, 72, 76, 86, 95, 59, 83, 79, 62, 66, 80, 53, 71, 67, 56, 84]
    [0, 36, 44, 48, 56, 92, 69, 72, 83, 84, 93, 65, 75, 79, 85, 57,
     32, 4, 12, 16, 24, 28, 5, 8, 19, 20, 29, 1, 43, 47, 53, 89,
     64, 68, 76, 80, 88, 60, 37, 40, 51, 52, 61, 33, 11, 15, 21, 25]
    [[0, 39, 61, 32, 7, 29],
     [1, 42, 38],
     [2, 26, 17, 9, 34, 58, 49, 41],
     [3, 30, 25],
     [4, 15, 20, 28],
     [5, 11, 14],
     [6, 33, 10],
     [8, 18, 13],
     [12, 19, 23],
     [16, 27, 22],
     [21, 24, 31],
     [35, 62, 89, 67, 94, 57],
     [36, 47, 52, 60],
     [37, 43, 46],
     [40, 50, 45],
     [44, 51, 55],
     [48, 59, 86, 80, 91, 54],
     [53, 88, 63],
     [56, 95, 85],
     [64, 71, 93],
     [65, 74, 70],
     [66, 90, 81, 73],
     [68, 79, 84, 92],
     [69, 75, 78],
     [72, 82, 77],
     [76, 83, 87]]


def projection : DartMap 24 8 where
  vertex v := ⟨v.val % 8, Nat.mod_lt _ (by decide)⟩
  port d := d.2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
lemma base_euler : base.IsPlaneEuler := by
  unfold PlaneCircuit.IsPlaneEuler
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [PlaneCircuit.follows]
    decide
  · unfold PlaneCircuit.listsAllDarts
    decide
  · unfold PlaneCircuit.listsAllDarts
    decide
  · unfold PlaneCircuit.follows
    decide
  · simp only [PlaneCircuit.edgeOnFace]
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
lemma cover_euler : cover.IsPlaneEuler := by
  unfold PlaneCircuit.IsPlaneEuler
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [PlaneCircuit.follows]
    decide
  · unfold PlaneCircuit.listsAllDarts
    decide
  · unfold PlaneCircuit.listsAllDarts
    decide
  · unfold PlaneCircuit.follows
    decide
  · simp only [PlaneCircuit.edgeOnFace]
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
lemma base_simple : base.IsSimple := by
  unfold PlaneCircuit.IsSimple Function.Injective
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
lemma cover_simple : cover.IsSimple := by
  unfold PlaneCircuit.IsSimple Function.Injective
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
lemma projection_hom : projection.IsHom cover base := by
  unfold DartMap.IsHom
  decide

lemma projection_surj : Function.Surjective projection.vertex := by
  intro v
  refine ⟨⟨v.val, by omega⟩, Fin.ext ?_⟩
  apply Nat.mod_eq_of_lt v.isLt

set_option maxRecDepth 20000 in
lemma three_repeats : projection.repeatsCircuit cover base 3 := by
  unfold DartMap.repeatsCircuit
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
lemma small_face_intersections : ¬ fourCommonVertices cover := by
  unfold fourCommonVertices
  decide

end OMA.X_mo_137246

open OMA.X_mo_137246

set_option maxRecDepth 20000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137246.main) := by
  intro h
  exact small_face_intersections (h cover base cover_euler base_euler
    3 (by decide) projection projection_hom projection_surj three_repeats
    2 3 0 0 (by decide) (by decide) (by decide) (by decide))
