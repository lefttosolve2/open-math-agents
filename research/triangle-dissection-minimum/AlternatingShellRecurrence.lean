import AlternatingShellWidths
import JunctionRayTargets

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.Shell31

structure Ready (n k : ℕ) extends MarkedTable n k where
  safe : Avoids scale tiles
  height : ℤ
  fraction : 8*height=3*(scale:ℤ)
  rim : Fin 3 ↪ Fin n
  hit : ∀ j, atVertex (tiles (rim j)) 0 height

private def outerThree : Fin 3 ↪ Fin 31 := ⟨![20,26,27],by decide⟩
private def rimThree : Fin 3 ↪ Fin 31 := ⟨![1,2,4],by decide⟩
private def retainedSix : Fin 6 ↪ Fin 31 := ⟨![5,7,9,16,17,22],by decide⟩
private theorem outer_hit : ∀ j, atVertex (tiles (slot.succAbove (outerThree j))) 79 252 := by decide +kernel
private theorem rim_hit : ∀ j, atVertex (tiles (slot.succAbove (rimThree j))) 0 288 := by decide +kernel
private theorem retained_hit : ∀ j, atVertex (tiles (slot.succAbove (retainedSix j))) 84 240 := by decide +kernel

private def pack {V n k : ℕ} {U : Fin n → Tile} (valid : CertifiedTable V U) (pos : 0<V)
    (small : ∀ j, (U j).d.natAbs<V) (safe : Avoids V U) (p : Fin k ↪ ℤ × ℤ)
    (positiveX : ∀ j, 0≤(p j).1) (above : ∀ j, (V:ℤ)*240 < (p j).2)
    (six : ∀ j,∃ J : Fin 6 ↪ Fin (31+n),∀ i, atVertex (result V U (J i)) (p j).1 (p j).2) :
    Ready (31+n) (k+1) := by
  let q : ℤ × ℤ := ((V:ℤ)*84,(V:ℤ)*240)
  have fresh : q ∉ Set.range p := by
    rintro ⟨j,eq⟩
    have bad := above j
    rw [eq] at bad
    exact (lt_irrefl _) bad
  let all : Fin (k+1) ↪ ℤ × ℤ := ⟨Fin.cons q p,Fin.cons_injective_iff.mpr ⟨fresh,p.injective⟩⟩
  refine ⟨⟨768*V,Nat.mul_pos (by decide) pos,result V U,filled valid pos safe,result_small pos small,all,?_,?_⟩,
    result_avoids pos small,(V:ℤ)*288,by push_cast; ring,rimThree.trans (Fin.castAddEmb n),?_⟩
  · intro z; refine Fin.cases ?_ positiveX z
    change 0≤(V:ℤ)*84; positivity
  · intro z; refine Fin.cases ?_ six z
    refine ⟨retainedSix.trans (Fin.castAddEmb n),fun j => ?_⟩
    change atVertex (result V U (Fin.castAdd n (retainedSix j))) ((V:ℤ)*84) ((V:ℤ)*240)
    simp only [result,unitPatch_outer]
    exact atVertex_scale V (retained_hit j)
  · intro j
    change atVertex (result V U (Fin.castAdd n (rimThree j))) 0 ((V:ℤ)*288)
    simp only [result,unitPatch_outer]
    simpa using atVertex_scale V (rim_hit j)

def prime {n : ℕ} (B : MarkedTable n 0) (safe : Avoids B.scale B.tiles) : Ready (31+n) 1 :=
  pack B.valid B.pos B.small safe ⟨Fin.elim0,fun i => Fin.elim0 i⟩
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

private def joinThree {n : ℕ} (inner : Fin 3 ↪ Fin n) : Fin 6 ↪ Fin (31+n) where
  toFun := Fin.addCases (m:=3) (n:=3) (motive:=fun _ => Fin (31+n)) (fun i => Fin.castAdd n (outerThree i)) (fun j => Fin.natAdd 31 (inner j))
  inj' := by
    change ∀ i j : Fin (3+3), _ → _
    rw [Fin.forall_fin_add]
    constructor <;> intro i <;> rw [Fin.forall_fin_add] <;> constructor <;> intro j eq
    · simp only [Fin.addCases_left,Fin.castAdd_inj] at eq ⊢
      exact congrArg (Fin.castAdd 3) (outerThree.injective eq)
    · simp only [Fin.addCases_left,Fin.addCases_right] at eq
      change Fin.castAdd n (outerThree i) = Fin.natAdd 31 (inner j) at eq
      have a := congrArg Fin.val eq
      change (outerThree i).val = 31+(inner j).val at a
      omega
    · simp only [Fin.addCases_left,Fin.addCases_right] at eq
      change Fin.natAdd 31 (inner i) = Fin.castAdd n (outerThree j) at eq
      have a := congrArg Fin.val eq
      change 31+(inner i).val = (outerThree j).val at a
      omega
    · simp only [Fin.addCases_right,Fin.natAdd_inj] at eq ⊢
      exact congrArg (Fin.natAdd 3) (inner.injective eq)

/-- A retained sixfold point and a boundary junction of the inserted table give two new marks. -/
def step {n k : ℕ} (B : Ready n k) : Ready (31+n) (k+2) := by
  let V := B.scale
  let q : ℤ × ℤ := ((V:ℤ)*79,(V:ℤ)*252)
  let f (j : Fin k) : ℤ × ℤ := ((V:ℤ)*76+8*(B.points j).2,(V:ℤ)*252+8*(B.points j).1)
  have inside (j : Fin k) : JunctionRay.InteriorPoint V (B.points j) := by
    obtain ⟨J,v⟩ := B.six j
    exact JunctionRay.marked_interior B.valid J v
  have pdis : q ∉ Set.range f := by
    rintro ⟨j,e⟩
    have h := congrArg Prod.snd e
    have hi := (inside j).1
    dsimp [f,q] at h
    omega
  have fi : Function.Injective f := by
    intro i j eq
    apply B.points.injective; apply Prod.ext
    · have e := congrArg Prod.snd eq; dsimp [f] at e; omega
    · have e := congrArg Prod.fst eq; dsimp [f] at e; omega
  let P : Fin (k+1) ↪ ℤ × ℤ := ⟨Fin.cons q f,Fin.cons_injective_iff.mpr ⟨pdis,fi⟩⟩
  apply pack B.valid B.pos B.small B.safe P
  · intro z; refine Fin.cases ?_ (fun j => ?_) z
    · change 0≤(V:ℤ)*79; positivity
    · change 0≤(V:ℤ)*76+8*(B.points j).2
      have nonneg := (inside j).2.1
      omega
  · intro z; refine Fin.cases ?_ (fun j => ?_) z
    · change (V:ℤ)*240 < (V:ℤ)*252
      have hp : 0<(V:ℤ) := by exact_mod_cast B.pos
      omega
    · change (V:ℤ)*240 < (V:ℤ)*252+8*(B.points j).1
      have nonneg := B.nonnegative j
      have hp : 0<(V:ℤ) := by exact_mod_cast B.pos
      omega
  · intro z; refine Fin.cases ?_ (fun i => ?_) z
    · refine ⟨joinThree B.rim,?_⟩
      refine (Fin.forall_fin_add (m:=3) (n:=3) (fun i =>
        atVertex (result V B.tiles (joinThree B.rim i)) q.1 q.2)).mpr ⟨?_,?_⟩
      · intro i
        simp only [joinThree,Function.Embedding.coeFn_mk,Fin.addCases_left]
        change atVertex (result V B.tiles (Fin.castAdd n (outerThree i))) ((V:ℤ)*79) ((V:ℤ)*252)
        simp only [result,unitPatch_outer]
        exact atVertex_scale V (outer_hit i)
      · intro i
        simp only [joinThree,Function.Embedding.coeFn_mk,Fin.addCases_right]
        change atVertex (result V B.tiles (Fin.natAdd 31 (B.rim i))) ((V:ℤ)*79) ((V:ℤ)*252)
        rw [result,unitPatch_inner,hole.1,hole.2.1]
        have v := atVertex_shift ((V:ℤ)*76) ((V:ℤ)*252) (atVertex_scale 8 (vertex_turn (B.hit i)))
        have rel : 8*B.height=3*(V:ℤ) := B.fraction
        convert v using 1 <;> push_cast <;> omega
    · obtain ⟨J,hit⟩ := B.six i
      refine ⟨J.trans (Fin.natAddEmb 31),fun h => ?_⟩
      change atVertex (result V B.tiles (Fin.natAdd 31 (J h)))
        ((V:ℤ)*76+8*(B.points i).2) ((V:ℤ)*252+8*(B.points i).1)
      rw [result,unitPatch_inner,hole.1,hole.2.1]
      exact atVertex_shift _ _ (atVertex_scale 8 (vertex_turn (hit h)))

end TriLower.Shell31
