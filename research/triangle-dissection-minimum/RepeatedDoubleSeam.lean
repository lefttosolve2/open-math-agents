import DoubleSeamShell
import RepeatedSeam

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.Shell32
open TriLower.Shell17

set_option maxRecDepth 10000

private abbrev slot : Fin 33 := 25
private def outerThree : Fin 3 ↪ Fin 32 := ⟨![17,22,23],by decide⟩
private def rimThree : Fin 3 ↪ Fin 32 := ⟨![0,1,7],by decide⟩
private theorem hole : (tiles slot).a=147 ∧ (tiles slot).b=399 ∧ (tiles slot).d=3 := by decide
private theorem outer_hit : ∀ j, atVertex (tiles (slot.succAbove (outerThree j))) 147 400 := by decide +kernel
private theorem rim_hit : ∀ j, atVertex (tiles (slot.succAbove (rimThree j))) 0 400 := by decide +kernel

private def retainedSix : Fin 6 ↪ Fin 32 := ⟨![1,6,7,16,17,23],by decide⟩
private theorem retained_hit : ∀ j, atVertex (tiles (slot.succAbove (retainedSix j))) 140 400 := by decide +kernel

private def result {n : ℕ} (V : ℕ) (U : Fin n → Tile) :=
  unitPatch V tiles slot (fun j => tileScale 3 (U j))

private theorem filled {n V : ℕ} {U : Fin n → Tile} (valid : CertifiedTable V U)
    (pos : 0<V) (narrow : ∀ j,3*(U j).d.natAbs < 2*V) : CertifiedTable (1200*V) (result V U) := by
  apply shell_table.filled (valid.scaled (by decide : 0<3)) hole.2.2 pos
  intro i j eq
  have lower : ∀ a, 2≤(tiles (slot.succAbove a)).d.natAbs := by decide +kernel
  have low := Nat.mul_le_mul_left V (lower i)
  have h := congrArg Int.natAbs eq
  simp [tileScale,Int.natAbs_mul] at h
  nlinarith only [h,low,narrow j]

private theorem result_narrow {n V : ℕ} {U : Fin n → Tile} (pos : 0<V)
    (narrow : ∀ j,3*(U j).d.natAbs < 2*V) :
    ∀ i,3*((result V U i).d.natAbs) < 2*(1200*V) := by
  rw [Fin.forall_fin_add]
  constructor
  · intro i
    have cap : ∀ a, (tiles (slot.succAbove a)).d.natAbs ≤ 660 := by decide +kernel
    have bd := Nat.mul_le_mul_left V (cap i)
    simp [result,tileScale,Int.natAbs_mul]
    omega
  · intro j
    simp [result,tileShift,tileScale,Int.natAbs_mul]
    have b := narrow j
    omega

/-- The six old outer corners at (140,400) survive every filling. -/
private def pack {V n k : ℕ} {U : Fin n → Tile} (valid : CertifiedTable V U) (pos : 0<V)
    (narrow : ∀ j,3*(U j).d.natAbs < 2*V) (p : Fin k ↪ ℤ × ℤ)
    (right : ∀ j,(V:ℤ)*140 < (p j).1)
    (six : ∀ j,∃ J : Fin 6 ↪ Fin (32+n),∀ i, atVertex (result V U (J i)) (p j).1 (p j).2) :
    Primed (32+n) (k+1) := by
  let q : ℤ × ℤ := ((V:ℤ)*140,(V:ℤ)*400)
  have fresh : q ∉ Set.range p := by
    rintro ⟨j,eq⟩
    have bad := right j
    rw [eq] at bad
    exact (lt_irrefl _) bad
  let all : Fin (k+1) ↪ ℤ × ℤ := ⟨Fin.cons q p,Fin.cons_injective_iff.mpr ⟨fresh,p.injective⟩⟩
  refine ⟨⟨1200*V,Nat.mul_pos (by decide) pos,result V U,filled valid pos narrow,?_,all,?_,?_⟩,
    result_narrow pos narrow,(V:ℤ)*400,by push_cast; ring,rimThree.trans (Fin.castAddEmb n),?_⟩
  · intro i; have h := result_narrow pos narrow i; omega
  · intro z; refine Fin.cases ?_ (fun j => ?_) z
    · change 0≤(V:ℤ)*140; positivity
    · change 0≤(p j).1; linarith [right j,Nat.cast_nonneg (α:=ℤ) V]
  · intro z; refine Fin.cases ?_ six z
    refine ⟨retainedSix.trans (Fin.castAddEmb n),fun j => ?_⟩
    change atVertex (result V U (Fin.castAdd n (retainedSix j))) ((V:ℤ)*140) ((V:ℤ)*400)
    simp only [result,unitPatch_outer]
    exact atVertex_scale V (retained_hit j)
  · intro j
    change atVertex (result V U (Fin.castAdd n (rimThree j))) 0 ((V:ℤ)*400)
    simp only [result,unitPatch_outer]
    simpa using atVertex_scale V (rim_hit j)

/-- Even a filling without prior marks retains one sixfold point in this shell. -/
def prime32 {n : ℕ} (B : MarkedTable n 0) (narrow : ∀ i,3*(B.tiles i).d.natAbs < 2*B.scale) :
    Primed (32+n) 1 :=
  pack B.valid B.pos narrow ⟨Fin.elim0,fun i => Fin.elim0 i⟩ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

private def joinThree {n : ℕ} (inner : Fin 3 ↪ Fin n) : Fin 6 ↪ Fin (32+n) where
  toFun := Fin.addCases (m:=3) (n:=3) (motive:=fun _ => Fin (32+n)) (fun i => Fin.castAdd n (outerThree i)) (fun j => Fin.natAdd 32 (inner j))
  inj' := by
    change ∀ i j : Fin (3+3), _ → _
    rw [Fin.forall_fin_add]
    constructor <;> intro i <;> rw [Fin.forall_fin_add] <;> constructor <;> intro j eq
    · simp only [Fin.addCases_left,Fin.castAdd_inj] at eq ⊢
      exact congrArg (Fin.castAdd 3) (outerThree.injective eq)
    · simp only [Fin.addCases_left,Fin.addCases_right] at eq
      change Fin.castAdd n (outerThree i) = Fin.natAdd 32 (inner j) at eq
      have a := congrArg Fin.val eq
      change (outerThree i).val = 32+(inner j).val at a
      omega
    · simp only [Fin.addCases_left,Fin.addCases_right] at eq
      change Fin.natAdd 32 (inner i) = Fin.castAdd n (outerThree j) at eq
      have a := congrArg Fin.val eq
      change 32+(inner i).val = (outerThree j).val at a
      omega
    · simp only [Fin.addCases_right,Fin.natAdd_inj] at eq ⊢
      exact congrArg (Fin.natAdd 3) (inner.injective eq)

/-- The three outer rows on the side of the slot meet the three inner rows on its rim. -/
def step32 {n k : ℕ} (B : Primed n k) : Primed (32+n) (k+2) := by
  let V := B.scale
  let q : ℤ × ℤ := ((V:ℤ)*147,(V:ℤ)*400)
  let f (j : Fin k) : ℤ × ℤ := ((V:ℤ)*147+3*(B.points j).1,(V:ℤ)*399+3*(B.points j).2)
  have pdis : q ∉ Set.range f := by
    rintro ⟨j,h⟩
    obtain ⟨J,six⟩ := B.six j
    have inside := (JunctionRay.marked_interior B.valid J six).1
    have c := congrArg Prod.fst h
    change (V:ℤ)*147+3*(B.points j).1=(V:ℤ)*147 at c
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
    · change (V:ℤ)*140<(V:ℤ)*147
      have h : 0<(V:ℤ) := by exact_mod_cast B.pos
      omega
    · change (V:ℤ)*140<(V:ℤ)*147+3*(B.points i).1
      have h : 0<(V:ℤ) := by exact_mod_cast B.pos
      have hi := B.nonnegative i; omega
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · refine ⟨joinThree B.rim,?_⟩
      refine (Fin.forall_fin_add (m:=3) (n:=3) (fun i =>
        atVertex (result V B.tiles (joinThree B.rim i)) q.1 q.2)).mpr ⟨?_,?_⟩
      · intro i
        simp only [joinThree,Function.Embedding.coeFn_mk,Fin.addCases_left]
        change atVertex (result V B.tiles (Fin.castAdd n (outerThree i))) ((V:ℤ)*147) ((V:ℤ)*400)
        simp only [result,unitPatch_outer]
        exact atVertex_scale V (outer_hit i)
      · intro i
        simp only [joinThree,Function.Embedding.coeFn_mk,Fin.addCases_right]
        change atVertex (result V B.tiles (Fin.natAdd 32 (B.rim i))) ((V:ℤ)*147) ((V:ℤ)*400)
        rw [result,unitPatch_inner,hole.1,hole.2.1]
        have v := atVertex_shift ((V:ℤ)*147) ((V:ℤ)*399) (atVertex_scale 3 (B.rim_hit i))
        have third : 3*B.height=(V:ℤ) := B.third
        convert v using 1 <;> push_cast <;> omega
    · obtain ⟨J,hit⟩ := B.six i
      refine ⟨J.trans (Fin.natAddEmb 32),fun h => ?_⟩
      change atVertex (result V B.tiles (Fin.natAdd 32 (J h)))
        ((V:ℤ)*147+3*(B.points i).1) ((V:ℤ)*399+3*(B.points i).2)
      rw [result,unitPatch_inner,hole.1,hole.2.1]
      exact atVertex_shift _ _ (atVertex_scale 3 (hit h))

end TriLower.Shell32
