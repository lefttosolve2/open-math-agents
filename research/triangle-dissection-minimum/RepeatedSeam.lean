import SeventeenTileShell
import MarkedDissection
import JunctionRayTargets

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.Shell17

set_option maxRecDepth 10000

/-- The matching boundary point is one third of the way up the left edge. -/
structure Primed (n k : ℕ) extends MarkedTable n k where
  narrow : ∀ i, 3*(tiles i).d.natAbs < 2*scale
  height : ℤ
  third : 3*height=(scale:ℤ)
  rim : Fin 3 ↪ Fin n
  rim_hit : ∀ j, atVertex (tiles (rim j)) 0 height

private abbrev slot : Fin 18 := 6
private def outerThree : Fin 3 ↪ Fin 17 := ⟨![1,6,7],by decide⟩
private def rimThree : Fin 3 ↪ Fin 17 := ⟨![0,1,6],by decide⟩
private theorem hole : (tiles slot).a=7 ∧ (tiles slot).b=26 ∧ (tiles slot).d=3 := by decide
private theorem outer_hit : ∀ j, atVertex (tiles (slot.succAbove (outerThree j))) 7 27 := by decide +kernel
private theorem rim_hit : ∀ j, atVertex (tiles (slot.succAbove (rimThree j))) 0 27 := by decide +kernel

private def result {n : ℕ} (V : ℕ) (U : Fin n → Tile) :=
  unitPatch V tiles slot (fun j => tileScale 3 (U j))

private theorem filled {n V : ℕ} {U : Fin n → Tile} (valid : CertifiedTable V U)
    (pos : 0<V) (narrow : ∀ j,3*(U j).d.natAbs < 2*V) : CertifiedTable (81*V) (result V U) := by
  apply shell_table.filled (valid.scaled (by decide : 0<3)) hole.2.2 pos
  intro i j eq
  have lower : ∀ a, 2≤(tiles (slot.succAbove a)).d.natAbs := by decide +kernel
  have low := Nat.mul_le_mul_left V (lower i)
  have h := congrArg Int.natAbs eq
  simp [tileScale,Int.natAbs_mul] at h
  nlinarith only [h,low,narrow j]

private theorem result_narrow {n V : ℕ} {U : Fin n → Tile} (pos : 0<V)
    (narrow : ∀ j,3*(U j).d.natAbs < 2*V) :
    ∀ i,3*((result V U i).d.natAbs) < 2*(81*V) := by
  rw [Fin.forall_fin_add]
  constructor
  · intro i
    have cap : ∀ a, (tiles (slot.succAbove a)).d.natAbs ≤ 47 := by decide +kernel
    have bd := Nat.mul_le_mul_left V (cap i)
    simp [result,tileScale,Int.natAbs_mul]
    omega
  · intro j
    simp [result,tileShift,tileScale,Int.natAbs_mul]
    have b := narrow j
    omega

private def pack {V n k : ℕ} {U : Fin n → Tile} (valid : CertifiedTable V U) (pos : 0<V)
    (narrow : ∀ j,3*(U j).d.natAbs < 2*V) (p : Fin k ↪ ℤ × ℤ) (p0 : ∀ j,0≤(p j).1)
    (six : ∀ j,∃ J : Fin 6 ↪ Fin (17+n),∀ i, atVertex (result V U (J i)) (p j).1 (p j).2) :
    Primed (17+n) k where
  scale := 81*V
  pos := Nat.mul_pos (by decide) pos
  tiles := result V U
  valid := filled valid pos narrow
  small := fun i => by have h := result_narrow pos narrow i; omega
  points := p
  nonnegative := p0
  six := six
  narrow := result_narrow pos narrow
  height := (V:ℤ)*27
  third := by push_cast; ring
  rim := rimThree.trans (Fin.castAddEmb n)
  rim_hit j := by
    change atVertex (result V U (Fin.castAdd n (rimThree j))) 0 ((V:ℤ)*27)
    simp only [result,unitPatch_outer]
    simpa using atVertex_scale V (rim_hit j)

def prime {n : ℕ} (B : MarkedTable n 0) (narrow : ∀ i,3*(B.tiles i).d.natAbs < 2*B.scale) :
    Primed (17+n) 0 :=
  pack B.valid B.pos narrow ⟨Fin.elim0,fun i => Fin.elim0 i⟩ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

private def joinThree {n : ℕ} (inner : Fin 3 ↪ Fin n) : Fin 6 ↪ Fin (17+n) where
  toFun := Fin.addCases (m:=3) (n:=3) (motive:=fun _ => Fin (17+n)) (fun i => Fin.castAdd n (outerThree i)) (fun j => Fin.natAdd 17 (inner j))
  inj' := by
    change ∀ i j : Fin (3+3), _ → _
    rw [Fin.forall_fin_add]
    constructor <;> intro i <;> rw [Fin.forall_fin_add] <;> constructor <;> intro j eq
    · simp only [Fin.addCases_left,Fin.castAdd_inj] at eq ⊢
      exact congrArg (Fin.castAdd 3) (outerThree.injective eq)
    · simp only [Fin.addCases_left,Fin.addCases_right] at eq
      change Fin.castAdd n (outerThree i) = Fin.natAdd 17 (inner j) at eq
      have a := congrArg Fin.val eq
      change (outerThree i).val = 17+(inner j).val at a
      omega
    · simp only [Fin.addCases_left,Fin.addCases_right] at eq
      change Fin.natAdd 17 (inner i) = Fin.castAdd n (outerThree j) at eq
      have a := congrArg Fin.val eq
      change 17+(inner i).val = (outerThree j).val at a
      omega
    · simp only [Fin.addCases_right,Fin.natAdd_inj] at eq ⊢
      exact congrArg (Fin.natAdd 3) (inner.injective eq)

/-- The three outer rows on the side of the slot meet the three inner rows on its rim. -/
def step {n k : ℕ} (B : Primed n k) : Primed (17+n) (k+1) := by
  let V := B.scale
  let q : ℤ × ℤ := ((V:ℤ)*7,(V:ℤ)*27)
  let f (j : Fin k) : ℤ × ℤ := ((V:ℤ)*7+3*(B.points j).1,(V:ℤ)*26+3*(B.points j).2)
  have pdis : q ∉ Set.range f := by
    rintro ⟨j,h⟩
    obtain ⟨J,six⟩ := B.six j
    have inside := (JunctionRay.marked_interior B.valid J six).1
    have c := congrArg Prod.fst h
    change (V:ℤ)*7+3*(B.points j).1=(V:ℤ)*7 at c
    omega
  have fi : Function.Injective f := by
    intro i j eq
    apply B.points.injective; apply Prod.ext
    · have e := congrArg Prod.fst eq
      dsimp [f] at e; omega
    · have e := congrArg Prod.snd eq
      dsimp [f] at e; omega
  let P : Fin (k+1) ↪ ℤ × ℤ := ⟨Fin.cons q f,Fin.cons_injective_iff.mpr ⟨pdis,fi⟩⟩
  refine pack B.valid B.pos B.narrow P ?_ ?_
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change 0≤(V:ℤ)*7; positivity
    · change 0≤(V:ℤ)*7+3*(B.points i).1; have h := B.nonnegative i; positivity
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · refine ⟨joinThree B.rim,?_⟩
      refine (Fin.forall_fin_add (m:=3) (n:=3) (fun i =>
        atVertex (result V B.tiles (joinThree B.rim i)) q.1 q.2)).mpr ⟨?_,?_⟩
      · intro i
        simp only [joinThree,Function.Embedding.coeFn_mk,Fin.addCases_left]
        change atVertex (result V B.tiles (Fin.castAdd n (outerThree i))) ((V:ℤ)*7) ((V:ℤ)*27)
        simp only [result,unitPatch_outer]
        exact atVertex_scale V (outer_hit i)
      · intro i
        simp only [joinThree,Function.Embedding.coeFn_mk,Fin.addCases_right]
        change atVertex (result V B.tiles (Fin.natAdd 17 (B.rim i))) ((V:ℤ)*7) ((V:ℤ)*27)
        rw [result,unitPatch_inner,hole.1,hole.2.1]
        have v := atVertex_shift ((V:ℤ)*7) ((V:ℤ)*26) (atVertex_scale 3 (B.rim_hit i))
        have third : 3*B.height=(V:ℤ) := B.third
        convert v using 1 <;> push_cast <;> omega
    · obtain ⟨J,hit⟩ := B.six i
      refine ⟨J.trans (Fin.natAddEmb 17),fun h => ?_⟩
      change atVertex (result V B.tiles (Fin.natAdd 17 (J h)))
        ((V:ℤ)*7+3*(B.points i).1) ((V:ℤ)*26+3*(B.points i).2)
      rw [result,unitPatch_inner,hole.1,hole.2.1]
      exact atVertex_shift _ _ (atVertex_scale 3 (hit h))

end TriLower.Shell17
