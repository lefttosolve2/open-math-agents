import OMAStatements.S_mo_137246

namespace Mo137246

open OMA.S_mo_137246

def dart {v : ℕ} (vertex : Fin v) (port : Fin 4) : Dart v := (vertex, port)

-- Each reversal table is indexed first by vertex and then by port.
def source : PlaneCircuit 9 where
  reverse d := (![![dart 3 2, dart 4 2, dart 8 1, dart 6 0],
      ![dart 4 3, dart 5 1, dart 7 0, dart 7 3],
      ![dart 3 1, dart 6 1, dart 8 0, dart 5 2],
      ![dart 6 2, dart 2 0, dart 0 0, dart 6 3],
      ![dart 7 2, dart 8 2, dart 0 1, dart 1 0],
      ![dart 7 1, dart 1 1, dart 2 3, dart 8 3],
      ![dart 0 3, dart 2 1, dart 3 0, dart 3 3],
      ![dart 1 2, dart 5 0, dart 4 0, dart 1 3],
      ![dart 2 2, dart 0 2, dart 4 1, dart 5 3]] : Fin 9 → Fin 4 → Dart 9) d.1 d.2
  boundary := ![
    [dart 0 0, dart 3 3, dart 6 0],
    [dart 0 1, dart 4 3, dart 1 1, dart 5 2, dart 2 0, dart 3 2],
    [dart 0 2, dart 8 2, dart 4 2],
    [dart 0 3, dart 6 1, dart 2 2, dart 8 1],
    [dart 1 0, dart 4 0, dart 7 3],
    [dart 1 2, dart 7 1, dart 5 1],
    [dart 1 3, dart 7 0],
    [dart 2 1, dart 6 2, dart 3 1],
    [dart 2 3, dart 5 3, dart 8 0],
    [dart 3 0, dart 6 3],
    [dart 4 1, dart 8 3, dart 5 0, dart 7 2]]
  circuit := [
    dart 0 0, dart 3 0, dart 6 0, dart 0 1, dart 4 0, dart 7 0,
    dart 1 0, dart 4 1, dart 8 0, dart 2 0, dart 3 3, dart 6 1,
    dart 2 3, dart 5 0, dart 7 3, dart 1 1, dart 5 3, dart 8 1]

def target : PlaneCircuit 3 where
  reverse d := (![![dart 1 2, dart 1 1, dart 2 1, dart 2 0],
      ![dart 2 2, dart 0 1, dart 0 0, dart 2 3],
      ![dart 0 3, dart 0 2, dart 1 0, dart 1 3]] : Fin 3 → Fin 4 → Dart 3) d.1 d.2
  boundary := ![
    [dart 0 0, dart 1 3, dart 2 0],
    [dart 0 1, dart 1 2],
    [dart 0 2, dart 2 2, dart 1 1],
    [dart 0 3, dart 2 1],
    [dart 1 0, dart 2 3]]
  circuit := [
    dart 0 0, dart 1 0, dart 2 0, dart 0 1, dart 1 3, dart 2 1]

-- The three consecutive blocks of source vertices map to the three target vertices.
def projection : DartMap 9 3 where
  vertex := ![0, 0, 0, 1, 1, 1, 2, 2, 2]
  port d := (![![0, 1, 2, 3],
    ![0, 1, 2, 3],
    ![1, 2, 3, 0],
    ![0, 1, 2, 3],
    ![3, 0, 1, 2],
    ![0, 1, 2, 3],
    ![0, 1, 2, 3],
    ![1, 2, 3, 0],
    ![0, 1, 2, 3]] : Fin 9 → Fin 4 → Fin 4) d.1 d.2

theorem sourcePlane : source.IsPlaneEuler := by
  unfold PlaneCircuit.IsPlaneEuler PlaneCircuit.listsAllDarts PlaneCircuit.follows
    PlaneCircuit.edgeOnFace
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide

theorem targetPlane : target.IsPlaneEuler := by
  unfold PlaneCircuit.IsPlaneEuler PlaneCircuit.listsAllDarts PlaneCircuit.follows
    PlaneCircuit.edgeOnFace
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide

theorem commutes : projection.IsHom source target := by
  unfold DartMap.IsHom
  decide

theorem noCommonFour : ¬ fourCommonVertices source := by
  unfold fourCommonVertices
  decide

end Mo137246

open Mo137246

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137246.main) := by
  intro h
  apply noCommonFour
  -- Face 3 maps a four-vertex boundary onto a two-vertex boundary.
  refine h source target sourcePlane targetPlane 3 rfl projection commutes ?_ ?_
    2 2 3 3 ?_ ?_ ?_ ?_
  · intro y
    fin_cases y
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨6, rfl⟩
  · unfold OMA.S_mo_137246.DartMap.repeatsCircuit
    decide
  all_goals decide
