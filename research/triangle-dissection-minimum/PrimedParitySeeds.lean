import SelfSimilarSixfoldFamily

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges TriLower.TwoTile
namespace TriLower.Shell17

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

/-- Exchange the first horizontal coordinate with the third barycentric coordinate. -/
private def turn (D : ℕ) (v : Tile) : Tile := ⟨(D:ℤ)-v.a-v.b-v.d,v.b,v.d⟩

private theorem turn_inside (D : ℕ) (v : Tile) (x y : ℝ) :
    inside (turn D v) x y ↔ inside v ((D:ℝ)-x-y) y := by
  by_cases h : 0≤v.d <;> simp [inside,turn,h] <;> constructor <;> rintro ⟨a,b,c⟩ <;>
    exact ⟨by linarith,by linarith,by linarith⟩

private def B31 (i : Fin 31) := turn 288 (ShortCross.table31 i)

private theorem cert31 : CertifiedTable 288 B31 := by
  refine ⟨by decide,by decide +kernel,by decide,by decide +kernel,?_⟩
  intro x y hx hy hs
  norm_num at hs
  obtain ⟨i,hi⟩ := ShortCross.certificate31.cover (288-x-y) y (by linarith) hy (by norm_num; linarith)
  exact ⟨i,(turn_inside 288 _ x y).mpr hi⟩

private def singleton31 : Fin 1 ↪ ℤ × ℤ := ⟨fun _ => (84,108),fun _ _ _ => Subsingleton.elim _ _⟩
private def mark31 : Fin 6 ↪ Fin 31 := ⟨![4,9,10,15,16,21],by decide⟩
private def rim31 : Fin 3 ↪ Fin 31 := ⟨![11,13,14],by decide⟩

def primed_one_31 : Primed 31 1 where
  scale := 288
  pos := by decide
  tiles := B31
  valid := cert31
  small := by decide +kernel
  points := singleton31
  nonnegative := by decide
  six j := ⟨mark31,(by decide +kernel : ∀ j i,atVertex (B31 (mark31 i)) (singleton31 j).1 (singleton31 j).2) j⟩
  narrow := by decide +kernel
  height := 96
  third := by decide
  rim := rim31
  rim_hit := by decide +kernel

theorem primed_one_31_corners :
    primed_one_31.tiles 13=rootTile 96 ∧ primed_one_31.tiles 2=apexTile 288 144 ∧
    primed_one_31.scale=288 ∧ (∀ i,0<(primed_one_31.points i).1) := by decide +kernel

end TriLower.Shell17
