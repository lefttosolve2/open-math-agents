import OMAStatements.S_mo_390888
import Mathlib

-- Problem: mo-390888
-- Upstream: https://mathoverflow.net/questions/390888
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_390888
open OMA.S_mo_390888

def pullGrade {R : CommRingData} {A B : AlgData R}
    (GB : ZGrading B) (f : A.Carrier ≃ B.Carrier)
    (hz : f A.zero = B.zero) (ho : f A.one = B.one)
    (ha : ∀ x y, f (A.add x y) = B.add (f x) (f y))
    (hm : ∀ x y, f (A.mul x y) = B.mul (f x) (f y))
    (hs : ∀ r x, f (A.smul r x) = B.smul r (f x)) : ZGrading A where
  isHomog d x := GB.isHomog d (f x)
  zero_mem d := by rw [hz]; exact GB.zero_mem d
  one_mem := by rw [ho]; exact GB.one_mem
  add_mem d x y hx hy := by rw [ha]; exact GB.add_mem d _ _ hx hy
  mul_mem d e x y hx hy := by rw [hm]; exact GB.mul_mem d e _ _ hx hy
  smul_mem d r x hx := by rw [hs]; exact GB.smul_mem d _ _ hx
  decomp x d := f.symm (GB.decomp (f x) d)
  support x := GB.support (f x)
  decomp_mem x d := by rw [f.apply_symm_apply]; exact GB.decomp_mem _ _
  decomp_sum x := by
    apply f.injective
    have aux (l : List B.Carrier) :
        f (algListSum A (l.map f.symm)) = algListSum B l := by
      induction l with
      | nil => exact hz
      | cons a l ih => rw [List.map_cons, algListSum, algListSum, ha, f.apply_symm_apply, ih]
    change f (algListSum A ((GB.support (f x)).map ((f.symm : B.Carrier → A.Carrier) ∘ GB.decomp (f x)))) = f x
    rw [← List.map_map, aux, GB.decomp_sum]
  decomp_homog_eq d x hx := by rw [GB.decomp_homog_eq d _ hx, f.symm_apply_apply]
  decomp_homog_ne d e x hx he := by
    rw [GB.decomp_homog_ne d e _ hx he, ← hz, f.symm_apply_apply]

theorem cases2 (g : Perm 2) : g = sym2Id ∨ g = sym2Swap := by
  have h := sym2Group.elems_complete g
  change g ∈ [sym2Id, sym2Swap] at h
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using h

theorem cases3 (g : Perm 3) :
    g = sym3Id ∨ g = sym3S1 ∨ g = sym3S2 ∨ g = sym3C ∨ g = sym3C2 ∨ g = sym3S3 := by
  have h := sym3Group.elems_complete g
  change g ∈ [sym3Id,sym3S1,sym3S2,sym3C,sym3C2,sym3S3] at h
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using h

end OMA.Aux_mo_390888
namespace OMA.Aux_mo_390888
open OMA.S_mo_390888

abbrev A3 := groupAlg f3Ring sym3Group
abbrev A32 := groupAlg f3Ring sym2Group

def z3 (x : Fin 3) : ZMod 3 := x
def fin3 (x : ZMod 3) : Fin 3 := x
theorem z3_fin3 (x : ZMod 3) : z3 (fin3 x) = x := rfl
theorem z3inj : Function.Injective z3 := fun _ _ h => h
theorem f3zero : z3 f3Ring.zero = 0 := rfl
theorem f3add (x y : ZMod 3) : z3 (f3Ring.add x y) = x + y := rfl
theorem f3mul (x y : ZMod 3) : z3 (f3Ring.mul x y) = x * y := rfl
theorem f3add' (x y : Fin 3) : z3 (f3Add x y) = z3 x + z3 y := rfl
theorem f3mul' (x y : Fin 3) : z3 (f3Mul x y) = z3 x * z3 y := rfl

theorem A3add (x y : A3.Carrier) (g : Perm 3) : z3 (A3.add x y g) = z3 (x g) + z3 (y g) := rfl
theorem A3smul (r : Fin 3) (x : A3.Carrier) (g : Perm 3) : z3 (A3.smul r x g) = z3 r * z3 (x g) := rfl
theorem A3t0_0 : Perm.comp (Perm.inv sym3Id) sym3Id = sym3Id := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t0_1 : Perm.comp (Perm.inv sym3S1) sym3Id = sym3S1 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t0_2 : Perm.comp (Perm.inv sym3S2) sym3Id = sym3S2 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t0_3 : Perm.comp (Perm.inv sym3C) sym3Id = sym3C2 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t0_4 : Perm.comp (Perm.inv sym3C2) sym3Id = sym3C := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t0_5 : Perm.comp (Perm.inv sym3S3) sym3Id = sym3S3 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t1_0 : Perm.comp (Perm.inv sym3Id) sym3S1 = sym3S1 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t1_1 : Perm.comp (Perm.inv sym3S1) sym3S1 = sym3Id := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t1_2 : Perm.comp (Perm.inv sym3S2) sym3S1 = sym3C2 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t1_3 : Perm.comp (Perm.inv sym3C) sym3S1 = sym3S2 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t1_4 : Perm.comp (Perm.inv sym3C2) sym3S1 = sym3S3 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t1_5 : Perm.comp (Perm.inv sym3S3) sym3S1 = sym3C := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t2_0 : Perm.comp (Perm.inv sym3Id) sym3S2 = sym3S2 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t2_1 : Perm.comp (Perm.inv sym3S1) sym3S2 = sym3C := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t2_2 : Perm.comp (Perm.inv sym3S2) sym3S2 = sym3Id := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t2_3 : Perm.comp (Perm.inv sym3C) sym3S2 = sym3S3 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t2_4 : Perm.comp (Perm.inv sym3C2) sym3S2 = sym3S1 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t2_5 : Perm.comp (Perm.inv sym3S3) sym3S2 = sym3C2 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t3_0 : Perm.comp (Perm.inv sym3Id) sym3C = sym3C := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t3_1 : Perm.comp (Perm.inv sym3S1) sym3C = sym3S2 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t3_2 : Perm.comp (Perm.inv sym3S2) sym3C = sym3S3 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t3_3 : Perm.comp (Perm.inv sym3C) sym3C = sym3Id := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t3_4 : Perm.comp (Perm.inv sym3C2) sym3C = sym3C2 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t3_5 : Perm.comp (Perm.inv sym3S3) sym3C = sym3S1 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t4_0 : Perm.comp (Perm.inv sym3Id) sym3C2 = sym3C2 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t4_1 : Perm.comp (Perm.inv sym3S1) sym3C2 = sym3S3 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t4_2 : Perm.comp (Perm.inv sym3S2) sym3C2 = sym3S1 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t4_3 : Perm.comp (Perm.inv sym3C) sym3C2 = sym3C := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t4_4 : Perm.comp (Perm.inv sym3C2) sym3C2 = sym3Id := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t4_5 : Perm.comp (Perm.inv sym3S3) sym3C2 = sym3S2 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t5_0 : Perm.comp (Perm.inv sym3Id) sym3S3 = sym3S3 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t5_1 : Perm.comp (Perm.inv sym3S1) sym3S3 = sym3C2 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t5_2 : Perm.comp (Perm.inv sym3S2) sym3S3 = sym3C := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t5_3 : Perm.comp (Perm.inv sym3C) sym3S3 = sym3S1 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t5_4 : Perm.comp (Perm.inv sym3C2) sym3S3 = sym3S2 := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3t5_5 : Perm.comp (Perm.inv sym3S3) sym3S3 = sym3Id := by
  let _ : DecidableEq (Perm 3) := Perm.decEq _
  decide
theorem A3mul0 (x y : A3.Carrier) : z3 (A3.mul x y sym3Id) = (z3 (x sym3Id) * z3 (y sym3Id)) + ((z3 (x sym3S1) * z3 (y sym3S1)) + ((z3 (x sym3S2) * z3 (y sym3S2)) + ((z3 (x sym3C) * z3 (y sym3C2)) + ((z3 (x sym3C2) * z3 (y sym3C)) + ((z3 (x sym3S3) * z3 (y sym3S3)) + 0))))) := by
  change (z3 (x sym3Id) * z3 (y (Perm.comp (Perm.inv sym3Id) sym3Id))) + ((z3 (x sym3S1) * z3 (y (Perm.comp (Perm.inv sym3S1) sym3Id))) + ((z3 (x sym3S2) * z3 (y (Perm.comp (Perm.inv sym3S2) sym3Id))) + ((z3 (x sym3C) * z3 (y (Perm.comp (Perm.inv sym3C) sym3Id))) + ((z3 (x sym3C2) * z3 (y (Perm.comp (Perm.inv sym3C2) sym3Id))) + ((z3 (x sym3S3) * z3 (y (Perm.comp (Perm.inv sym3S3) sym3Id))) + 0))))) = _
  rw [A3t0_0, A3t0_1, A3t0_2, A3t0_3, A3t0_4, A3t0_5]
theorem A3mul1 (x y : A3.Carrier) : z3 (A3.mul x y sym3S1) = (z3 (x sym3Id) * z3 (y sym3S1)) + ((z3 (x sym3S1) * z3 (y sym3Id)) + ((z3 (x sym3S2) * z3 (y sym3C2)) + ((z3 (x sym3C) * z3 (y sym3S2)) + ((z3 (x sym3C2) * z3 (y sym3S3)) + ((z3 (x sym3S3) * z3 (y sym3C)) + 0))))) := by
  change (z3 (x sym3Id) * z3 (y (Perm.comp (Perm.inv sym3Id) sym3S1))) + ((z3 (x sym3S1) * z3 (y (Perm.comp (Perm.inv sym3S1) sym3S1))) + ((z3 (x sym3S2) * z3 (y (Perm.comp (Perm.inv sym3S2) sym3S1))) + ((z3 (x sym3C) * z3 (y (Perm.comp (Perm.inv sym3C) sym3S1))) + ((z3 (x sym3C2) * z3 (y (Perm.comp (Perm.inv sym3C2) sym3S1))) + ((z3 (x sym3S3) * z3 (y (Perm.comp (Perm.inv sym3S3) sym3S1))) + 0))))) = _
  rw [A3t1_0, A3t1_1, A3t1_2, A3t1_3, A3t1_4, A3t1_5]
theorem A3mul2 (x y : A3.Carrier) : z3 (A3.mul x y sym3S2) = (z3 (x sym3Id) * z3 (y sym3S2)) + ((z3 (x sym3S1) * z3 (y sym3C)) + ((z3 (x sym3S2) * z3 (y sym3Id)) + ((z3 (x sym3C) * z3 (y sym3S3)) + ((z3 (x sym3C2) * z3 (y sym3S1)) + ((z3 (x sym3S3) * z3 (y sym3C2)) + 0))))) := by
  change (z3 (x sym3Id) * z3 (y (Perm.comp (Perm.inv sym3Id) sym3S2))) + ((z3 (x sym3S1) * z3 (y (Perm.comp (Perm.inv sym3S1) sym3S2))) + ((z3 (x sym3S2) * z3 (y (Perm.comp (Perm.inv sym3S2) sym3S2))) + ((z3 (x sym3C) * z3 (y (Perm.comp (Perm.inv sym3C) sym3S2))) + ((z3 (x sym3C2) * z3 (y (Perm.comp (Perm.inv sym3C2) sym3S2))) + ((z3 (x sym3S3) * z3 (y (Perm.comp (Perm.inv sym3S3) sym3S2))) + 0))))) = _
  rw [A3t2_0, A3t2_1, A3t2_2, A3t2_3, A3t2_4, A3t2_5]
theorem A3mul3 (x y : A3.Carrier) : z3 (A3.mul x y sym3C) = (z3 (x sym3Id) * z3 (y sym3C)) + ((z3 (x sym3S1) * z3 (y sym3S2)) + ((z3 (x sym3S2) * z3 (y sym3S3)) + ((z3 (x sym3C) * z3 (y sym3Id)) + ((z3 (x sym3C2) * z3 (y sym3C2)) + ((z3 (x sym3S3) * z3 (y sym3S1)) + 0))))) := by
  change (z3 (x sym3Id) * z3 (y (Perm.comp (Perm.inv sym3Id) sym3C))) + ((z3 (x sym3S1) * z3 (y (Perm.comp (Perm.inv sym3S1) sym3C))) + ((z3 (x sym3S2) * z3 (y (Perm.comp (Perm.inv sym3S2) sym3C))) + ((z3 (x sym3C) * z3 (y (Perm.comp (Perm.inv sym3C) sym3C))) + ((z3 (x sym3C2) * z3 (y (Perm.comp (Perm.inv sym3C2) sym3C))) + ((z3 (x sym3S3) * z3 (y (Perm.comp (Perm.inv sym3S3) sym3C))) + 0))))) = _
  rw [A3t3_0, A3t3_1, A3t3_2, A3t3_3, A3t3_4, A3t3_5]
theorem A3mul4 (x y : A3.Carrier) : z3 (A3.mul x y sym3C2) = (z3 (x sym3Id) * z3 (y sym3C2)) + ((z3 (x sym3S1) * z3 (y sym3S3)) + ((z3 (x sym3S2) * z3 (y sym3S1)) + ((z3 (x sym3C) * z3 (y sym3C)) + ((z3 (x sym3C2) * z3 (y sym3Id)) + ((z3 (x sym3S3) * z3 (y sym3S2)) + 0))))) := by
  change (z3 (x sym3Id) * z3 (y (Perm.comp (Perm.inv sym3Id) sym3C2))) + ((z3 (x sym3S1) * z3 (y (Perm.comp (Perm.inv sym3S1) sym3C2))) + ((z3 (x sym3S2) * z3 (y (Perm.comp (Perm.inv sym3S2) sym3C2))) + ((z3 (x sym3C) * z3 (y (Perm.comp (Perm.inv sym3C) sym3C2))) + ((z3 (x sym3C2) * z3 (y (Perm.comp (Perm.inv sym3C2) sym3C2))) + ((z3 (x sym3S3) * z3 (y (Perm.comp (Perm.inv sym3S3) sym3C2))) + 0))))) = _
  rw [A3t4_0, A3t4_1, A3t4_2, A3t4_3, A3t4_4, A3t4_5]
theorem A3mul5 (x y : A3.Carrier) : z3 (A3.mul x y sym3S3) = (z3 (x sym3Id) * z3 (y sym3S3)) + ((z3 (x sym3S1) * z3 (y sym3C2)) + ((z3 (x sym3S2) * z3 (y sym3C)) + ((z3 (x sym3C) * z3 (y sym3S1)) + ((z3 (x sym3C2) * z3 (y sym3S2)) + ((z3 (x sym3S3) * z3 (y sym3Id)) + 0))))) := by
  change (z3 (x sym3Id) * z3 (y (Perm.comp (Perm.inv sym3Id) sym3S3))) + ((z3 (x sym3S1) * z3 (y (Perm.comp (Perm.inv sym3S1) sym3S3))) + ((z3 (x sym3S2) * z3 (y (Perm.comp (Perm.inv sym3S2) sym3S3))) + ((z3 (x sym3C) * z3 (y (Perm.comp (Perm.inv sym3C) sym3S3))) + ((z3 (x sym3C2) * z3 (y (Perm.comp (Perm.inv sym3C2) sym3S3))) + ((z3 (x sym3S3) * z3 (y (Perm.comp (Perm.inv sym3S3) sym3S3))) + 0))))) = _
  rw [A3t5_0, A3t5_1, A3t5_2, A3t5_3, A3t5_4, A3t5_5]
theorem A32add (x y : A32.Carrier) (g : Perm 2) : z3 (A32.add x y g) = z3 (x g) + z3 (y g) := rfl
theorem A32smul (r : Fin 3) (x : A32.Carrier) (g : Perm 2) : z3 (A32.smul r x g) = z3 r * z3 (x g) := rfl
theorem A32t0_0 : Perm.comp (Perm.inv sym2Id) sym2Id = sym2Id := by
  let _ : DecidableEq (Perm 2) := Perm.decEq _
  decide
theorem A32t0_1 : Perm.comp (Perm.inv sym2Swap) sym2Id = sym2Swap := by
  let _ : DecidableEq (Perm 2) := Perm.decEq _
  decide
theorem A32t1_0 : Perm.comp (Perm.inv sym2Id) sym2Swap = sym2Swap := by
  let _ : DecidableEq (Perm 2) := Perm.decEq _
  decide
theorem A32t1_1 : Perm.comp (Perm.inv sym2Swap) sym2Swap = sym2Id := by
  let _ : DecidableEq (Perm 2) := Perm.decEq _
  decide
theorem A32mul0 (x y : A32.Carrier) : z3 (A32.mul x y sym2Id) = (z3 (x sym2Id) * z3 (y sym2Id)) + ((z3 (x sym2Swap) * z3 (y sym2Swap)) + 0) := by
  change (z3 (x sym2Id) * z3 (y (Perm.comp (Perm.inv sym2Id) sym2Id))) + ((z3 (x sym2Swap) * z3 (y (Perm.comp (Perm.inv sym2Swap) sym2Id))) + 0) = _
  rw [A32t0_0, A32t0_1]
theorem A32mul1 (x y : A32.Carrier) : z3 (A32.mul x y sym2Swap) = (z3 (x sym2Id) * z3 (y sym2Swap)) + ((z3 (x sym2Swap) * z3 (y sym2Id)) + 0) := by
  change (z3 (x sym2Id) * z3 (y (Perm.comp (Perm.inv sym2Id) sym2Swap))) + ((z3 (x sym2Swap) * z3 (y (Perm.comp (Perm.inv sym2Swap) sym2Swap))) + 0) = _
  rw [A32t1_0, A32t1_1]
def toQ (x : A3.Carrier) : QuiverElemF3 :=
  ⟨fin3 (z3 (x sym3Id) + z3 (x sym3S1) + z3 (x sym3S2) + z3 (x sym3C) + z3 (x sym3C2) + z3 (x sym3S3)),
   fin3 (z3 (x sym3Id) + 2 * z3 (x sym3S1) + 2 * z3 (x sym3S2) + z3 (x sym3C) + z3 (x sym3C2) + 2 * z3 (x sym3S3)),
   fin3 (z3 (x sym3S2) + 2 * z3 (x sym3C) + z3 (x sym3C2) + 2 * z3 (x sym3S3)),
   fin3 (z3 (x sym3S2) + z3 (x sym3C) + 2 * z3 (x sym3C2) + 2 * z3 (x sym3S3)),
   fin3 (2 * z3 (x sym3S2) + z3 (x sym3C) + z3 (x sym3C2) + 2 * z3 (x sym3S3)),
   fin3 (z3 (x sym3S2) + z3 (x sym3C) + z3 (x sym3C2) + z3 (x sym3S3))⟩
def fromQ (x : QuiverElemF3) : A3.Carrier := fun (g : Perm 3) =>
  let _ : DecidableEq (Perm 3) := Perm.decEq 3
  if g = sym3Id then fin3 (2 * z3 x.c0 + 2 * z3 x.c1 + z3 x.cab + z3 x.cba) else
  if g = sym3S1 then fin3 (2 * z3 x.c0 + z3 x.c1 + 2 * z3 x.cab + z3 x.cba) else
  if g = sym3S2 then fin3 (z3 x.ca + z3 x.cb + 2 * z3 x.cab + z3 x.cba) else
  if g = sym3C then fin3 (2 * z3 x.ca + z3 x.cb + z3 x.cab + z3 x.cba) else
  if g = sym3C2 then fin3 (z3 x.ca + 2 * z3 x.cb + z3 x.cab + z3 x.cba)
  else fin3 (2 * z3 x.ca + 2 * z3 x.cb + 2 * z3 x.cab + z3 x.cba)
theorem fromQ0 (x : QuiverElemF3) : z3 (fromQ x sym3Id) = 2 * z3 x.c0 + 2 * z3 x.c1 + z3 x.cab + z3 x.cba := rfl
theorem fromQ1 (x : QuiverElemF3) : z3 (fromQ x sym3S1) = 2 * z3 x.c0 + z3 x.c1 + 2 * z3 x.cab + z3 x.cba := rfl
theorem fromQ2 (x : QuiverElemF3) : z3 (fromQ x sym3S2) = z3 x.ca + z3 x.cb + 2 * z3 x.cab + z3 x.cba := rfl
theorem fromQ3 (x : QuiverElemF3) : z3 (fromQ x sym3C) = 2 * z3 x.ca + z3 x.cb + z3 x.cab + z3 x.cba := rfl
theorem fromQ4 (x : QuiverElemF3) : z3 (fromQ x sym3C2) = z3 x.ca + 2 * z3 x.cb + z3 x.cab + z3 x.cba := rfl
theorem fromQ5 (x : QuiverElemF3) : z3 (fromQ x sym3S3) = 2 * z3 x.ca + 2 * z3 x.cb + 2 * z3 x.cab + z3 x.cba := rfl
theorem mod3nums :
    ((3 : ZMod 3) = 0) ∧
    ((4 : ZMod 3) = 1) ∧
    ((5 : ZMod 3) = 2) ∧
    ((6 : ZMod 3) = 0) ∧
    ((7 : ZMod 3) = 1) ∧
    ((8 : ZMod 3) = 2) ∧
    ((9 : ZMod 3) = 0) ∧
    ((10 : ZMod 3) = 1) ∧
    ((11 : ZMod 3) = 2) ∧
    ((12 : ZMod 3) = 0) ∧
    ((13 : ZMod 3) = 1) ∧
    ((14 : ZMod 3) = 2) ∧
    ((15 : ZMod 3) = 0) ∧
    ((16 : ZMod 3) = 1) ∧
    ((17 : ZMod 3) = 2) ∧
    ((18 : ZMod 3) = 0) ∧
    ((19 : ZMod 3) = 1) ∧
    ((20 : ZMod 3) = 2) ∧
    ((21 : ZMod 3) = 0) ∧
    ((22 : ZMod 3) = 1) ∧
    ((23 : ZMod 3) = 2) ∧
    ((24 : ZMod 3) = 0) := by decide

theorem toQ_fromQ (x : QuiverElemF3) : toQ (fromQ x) = x := by
  cases x
  simp only [toQ, QuiverElemF3.mk.injEq]
  refine ⟨z3inj ?_, z3inj ?_, z3inj ?_, z3inj ?_, z3inj ?_, z3inj ?_⟩
  all_goals simp only [z3_fin3, fromQ0, fromQ1, fromQ2, fromQ3, fromQ4, fromQ5]
  all_goals ring_nf
  all_goals simp [mod3nums]

theorem fromQ_toQ (x : A3.Carrier) : fromQ (toQ x) = x := by
  funext g
  rcases cases3 g with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply z3inj
  all_goals simp only [fromQ0, fromQ1, fromQ2, fromQ3, fromQ4, fromQ5, toQ, z3_fin3]
  all_goals ring_nf
  all_goals simp [mod3nums]

def equivQ : A3.Carrier ≃ quiverAlgF3.Carrier :=
  ⟨toQ, fromQ, fromQ_toQ, toQ_fromQ⟩

theorem Qzero : equivQ A3.zero = quiverAlgF3.zero := rfl
theorem Qone : equivQ A3.one = quiverAlgF3.one := rfl

theorem Qadd (x y : A3.Carrier) :
    equivQ (A3.add x y) = quiverAlgF3.add (equivQ x) (equivQ y) := by
  change toQ (A3.add x y) = quiverAlgF3.add (toQ x) (toQ y)
  simp only [toQ, quiverAlgF3, QuiverElemF3.mk.injEq]
  refine ⟨z3inj ?_, z3inj ?_, z3inj ?_, z3inj ?_, z3inj ?_, z3inj ?_⟩
  all_goals simp only [z3_fin3, f3add', A3add]
  all_goals ring

theorem Qsmul (r : Fin 3) (x : A3.Carrier) :
    equivQ (A3.smul r x) = quiverAlgF3.smul r (equivQ x) := by
  change toQ (A3.smul r x) = quiverAlgF3.smul r (toQ x)
  simp only [toQ, quiverAlgF3, QuiverElemF3.mk.injEq]
  refine ⟨z3inj ?_, z3inj ?_, z3inj ?_, z3inj ?_, z3inj ?_, z3inj ?_⟩
  all_goals simp only [z3_fin3, f3mul', A3smul]
  all_goals ring

theorem Qmul (x y : A3.Carrier) :
    equivQ (A3.mul x y) = quiverAlgF3.mul (equivQ x) (equivQ y) := by
  change toQ (A3.mul x y) = quiverMul (toQ x) (toQ y)
  simp only [toQ, quiverMul, QuiverElemF3.mk.injEq]
  refine ⟨z3inj ?_, z3inj ?_, z3inj ?_, z3inj ?_, z3inj ?_, z3inj ?_⟩
  all_goals simp only [z3_fin3, f3add', f3mul', A3mul0, A3mul1, A3mul2, A3mul3, A3mul4, A3mul5]
  all_goals ring_nf
  all_goals simp [mod3nums]
end OMA.Aux_mo_390888

namespace OMA.Aux_mo_390888
open OMA.S_mo_390888

abbrev B2 (G : FinGroup) := groupAlg f2Ring G

def cst (G : FinGroup) (b : Bool) : (B2 G).Carrier := fun _ => b

theorem f2add_eval (G : FinGroup) (x y : (B2 G).Carrier) (g : G.Elem) :
    (B2 G).add x y g = xor (x g) (y g) := rfl

theorem f2smul_eval (G : FinGroup) (r : Bool) (x : (B2 G).Carrier) (g : G.Elem) :
    (B2 G).smul r x g = (r && x g) := rfl

theorem f2add_self (G : FinGroup) (x : (B2 G).Carrier) :
    (B2 G).add x x = (B2 G).zero := by
  funext g
  change xor (x g) (x g) = false
  cases x g <;> rfl

def F2Hom (G : FinGroup) (δ : (B2 G).Carrier → Bool)
    (d : Int) (x : (B2 G).Carrier) : Prop :=
  if d = 0 then δ x = false else if d = 2 then x = cst G (δ x) else x = (B2 G).zero

def gradeF2 (G : FinGroup) (δ : (B2 G).Carrier → Bool)
    (hc : ∀ b, δ (cst G b) = b)
    (ho : δ (B2 G).one = false)
    (ha : ∀ x y, δ ((B2 G).add x y) = xor (δ x) (δ y))
    (hs : ∀ r x, δ ((B2 G).smul r x) = (r && δ x))
    (hm : ∀ x y, δ x = false → δ y = false → δ ((B2 G).mul x y) = false)
    (hl : ∀ b y, (B2 G).mul (cst G b) y = cst G (δ ((B2 G).mul (cst G b) y)))
    (hr : ∀ x b, (B2 G).mul x (cst G b) = cst G (δ ((B2 G).mul x (cst G b))))
    (hn : ∀ b c, (B2 G).mul (cst G b) (cst G c) = (B2 G).zero)
    (hzl : ∀ x, (B2 G).mul (B2 G).zero x = (B2 G).zero)
    (hzr : ∀ x, (B2 G).mul x (B2 G).zero = (B2 G).zero) : ZGrading (B2 G) := by
  have hz : δ (B2 G).zero = false := hc false
  have hzero : ∀ d, F2Hom G δ d (B2 G).zero := by
    intro d
    simp only [F2Hom, hz]
    split
    · trivial
    · split
      · rfl
      · trivial
  have cadd (b c : Bool) : (B2 G).add (cst G b) (cst G c) = cst G (xor b c) := rfl
  have csmul (r : f2Ring.Carrier) (b : Bool) : (B2 G).smul r (cst G b) = cst G (r && b) := rfl
  have p0 (x : (B2 G).Carrier) : δ ((B2 G).add x (cst G (δ x))) = false := by
    rw [ha, hc]
    cases δ x <;> rfl
  have az (x : (B2 G).Carrier) : (B2 G).add x (B2 G).zero = x := by
    rw [(B2 G).add_comm, (B2 G).zero_add]
  refine {
    isHomog := F2Hom G δ
    zero_mem := hzero
    one_mem := by simpa [F2Hom] using ho
    add_mem := ?_
    smul_mem := ?_
    mul_mem := ?_
    decomp := fun x d => if d = 0 then (B2 G).add x (cst G (δ x)) else
      if d = 2 then cst G (δ x) else (B2 G).zero
    support := fun _ => [0, 2]
    decomp_mem := ?_
    decomp_sum := ?_
    decomp_homog_eq := ?_
    decomp_homog_ne := ?_ }
  · intro d x y hx hy
    by_cases h0 : d = 0
    · subst d
      change δ x = false at hx
      change δ y = false at hy
      change δ ((B2 G).add x y) = false
      rw [ha, hx, hy]; rfl
    by_cases h2 : d = 2
    · subst d
      change x = cst G (δ x) at hx
      change y = cst G (δ y) at hy
      change (B2 G).add x y = cst G (δ ((B2 G).add x y))
      rw [ha, ← cadd, ← hx, ← hy]
    · simp only [F2Hom, h0, h2, if_false] at hx hy ⊢
      rw [hx, hy, (B2 G).zero_add]
  · intro d r x hx
    by_cases h0 : d = 0
    · subst d
      change δ x = false at hx
      change δ ((B2 G).smul r x) = false
      rw [hs r x, hx]; cases r <;> rfl
    by_cases h2 : d = 2
    · subst d
      change x = cst G (δ x) at hx
      change (B2 G).smul r x = cst G (δ ((B2 G).smul r x))
      rw [hs r x, ← csmul, ← hx]
    · simp only [F2Hom, h0, h2, if_false] at hx ⊢
      rw [hx]; cases r <;> rfl
  · intro d e x y hx hy
    by_cases hd0 : d = 0
    · subst d
      rw [zero_add]
      by_cases he0 : e = 0
      · subst e
        exact hm x y hx hy
      by_cases he2 : e = 2
      · subst e
        change y = cst G (δ y) at hy
        change (B2 G).mul x y = cst G (δ ((B2 G).mul x y))
        exact (congrArg ((B2 G).mul x) hy).trans ((hr x (δ y)).trans (congrArg (fun t => cst G (δ ((B2 G).mul x t))) hy.symm))
      · simp only [F2Hom, he0, he2, if_false] at hy
        rw [hy, hzr]; exact hzero _
    by_cases hd2 : d = 2
    · subst d
      change x = cst G (δ x) at hx
      by_cases he0 : e = 0
      · subst e; rw [add_zero]
        change (B2 G).mul x y = cst G (δ ((B2 G).mul x y))
        exact (congrArg (fun t => (B2 G).mul t y) hx).trans ((hl (δ x) y).trans (congrArg (fun t => cst G (δ ((B2 G).mul t y))) hx.symm))
      by_cases he2 : e = 2
      · subst e
        change y = cst G (δ y) at hy
        rw [hx, hy, hn]; exact hzero _
      · simp only [F2Hom, he0, he2, if_false] at hy
        rw [hy, hzr]; exact hzero _
    · simp only [F2Hom, hd0, hd2, if_false] at hx
      rw [hx, hzl]; exact hzero _
  · intro x d
    by_cases h0 : d = 0
    · subst d; simpa [F2Hom] using p0 x
    by_cases h2 : d = 2
    · subst d; simp [F2Hom, hc]
    · simpa only [h0, h2, if_false] using hzero d
  · intro x
    change (B2 G).add ((B2 G).add x (cst G (δ x)))
      ((B2 G).add (cst G (δ x)) (B2 G).zero) = x
    rw [az, (B2 G).add_assoc, f2add_self, az]
  · intro d x hx
    by_cases h0 : d = 0
    · subst d
      change δ x = false at hx
      change (B2 G).add x (cst G (δ x)) = x
      rw [hx]; exact az x
    by_cases h2 : d = 2
    · subst d; simpa [F2Hom] using hx.symm
    · simp only [F2Hom, h0, h2, if_false] at hx
      simpa only [h0, h2, if_false] using hx.symm
  · intro d e x hx hne
    by_cases h0 : e = 0
    · subst e; change (B2 G).add x (cst G (δ x)) = (B2 G).zero
      by_cases hd2 : d = 2
      · subst d
        change x = cst G (δ x) at hx
        conv_lhs => rw [← hx]
        exact f2add_self G x
      · have hd0 : d ≠ 0 := Ne.symm hne
        simp only [F2Hom, hd0, hd2, if_false] at hx
        rw [hx, hz]; rfl
    by_cases h2 : e = 2
    · subst e; change cst G (δ x) = (B2 G).zero
      by_cases hd0 : d = 0
      · subst d; change δ x = false at hx
        rw [hx]; rfl
      · have hd2 : d ≠ 2 := Ne.symm hne
        simp only [F2Hom, hd0, hd2, if_false] at hx
        rw [hx, hz]; rfl
    · simp only [h0, h2, if_false]

end OMA.Aux_mo_390888
namespace OMA.Aux_mo_390888
open OMA.S_mo_390888

abbrev C2 := B2 sym2Group
def delta2 (x : C2.Carrier) : Bool := x sym2Swap
def aug2 (x : C2.Carrier) : Bool := xor (x sym2Id) (x sym2Swap)
theorem C2mul0 (x y : C2.Carrier) : C2.mul x y sym2Id = xor (((x sym2Id) && (y sym2Id))) (xor (((x sym2Swap) && (y sym2Swap))) (false)) := by
  change xor (((x sym2Id) && (y (Perm.comp (Perm.inv sym2Id) sym2Id)))) (xor (((x sym2Swap) && (y (Perm.comp (Perm.inv sym2Swap) sym2Id)))) (false)) = _
  rw [A32t0_0, A32t0_1]
theorem C2mul1 (x y : C2.Carrier) : C2.mul x y sym2Swap = xor (((x sym2Id) && (y sym2Swap))) (xor (((x sym2Swap) && (y sym2Id))) (false)) := by
  change xor (((x sym2Id) && (y (Perm.comp (Perm.inv sym2Id) sym2Swap)))) (xor (((x sym2Swap) && (y (Perm.comp (Perm.inv sym2Swap) sym2Swap)))) (false)) = _
  rw [A32t1_0, A32t1_1]
theorem delta2c (b : Bool) : delta2 (cst sym2Group b) = b := by cases b <;> rfl
theorem delta2o : delta2 C2.one = false := rfl
theorem delta2aAux (a0 a1 b0 b1 : Bool) : xor (a1) (b1) = xor (a1) (b1) := by
  revert a0 a1 b0 b1
  decide
theorem delta2a (x y : C2.Carrier) : delta2 (C2.add x y) = xor (delta2 x) (delta2 y) := by
  exact delta2aAux (x sym2Id) (x sym2Swap) (y sym2Id) (y sym2Swap)
theorem delta2sAux (r a0 a1 : Bool) : ((r) && (a1)) = ((r) && (a1)) := by
  revert r a0 a1
  decide
theorem delta2s (r : f2Ring.Carrier) (x : C2.Carrier) : delta2 (C2.smul r x) = (r && delta2 x) := by
  exact delta2sAux (r) (x sym2Id) (x sym2Swap)
theorem delta2mAux (a0 a1 b0 b1 : Bool) : a1 = false → b1 = false → xor (((a0) && (b1))) (xor (((a1) && (b0))) (false)) = false := by
  revert a0 a1 b0 b1
  decide
theorem delta2m (x y : C2.Carrier) (hx : delta2 x = false) (hy : delta2 y = false) : delta2 (C2.mul x y) = false := by
  change C2.mul x y sym2Swap = false
  rw [C2mul1]
  exact delta2mAux (x sym2Id) (x sym2Swap) (y sym2Id) (y sym2Swap) hx hy
theorem delta2left0 (b b0 b1 : Bool) : xor (((b) && (b0))) (xor (((b) && (b1))) (false)) = ((b) && (xor (b0) (b1))) := by
  revert b b0 b1
  decide
theorem delta2left1 (b b0 b1 : Bool) : xor (((b) && (b1))) (xor (((b) && (b0))) (false)) = ((b) && (xor (b0) (b1))) := by
  revert b b0 b1
  decide
theorem delta2left (b : Bool) (y : C2.Carrier) : C2.mul (cst sym2Group b) y = cst sym2Group (b && aug2 y) := by
  funext g
  rcases cases2 g with rfl | rfl
  · rw [C2mul0]
    exact delta2left0 (b) (y sym2Id) (y sym2Swap)
  · rw [C2mul1]
    exact delta2left1 (b) (y sym2Id) (y sym2Swap)
theorem delta2right0 (b a0 a1 : Bool) : xor (((a0) && (b))) (xor (((a1) && (b))) (false)) = ((xor (a0) (a1)) && (b)) := by
  revert b a0 a1
  decide
theorem delta2right1 (b a0 a1 : Bool) : xor (((a0) && (b))) (xor (((a1) && (b))) (false)) = ((xor (a0) (a1)) && (b)) := by
  revert b a0 a1
  decide
theorem delta2right (x : C2.Carrier) (b : Bool) : C2.mul x (cst sym2Group b) = cst sym2Group (aug2 x && b) := by
  funext g
  rcases cases2 g with rfl | rfl
  · rw [C2mul0]
    exact delta2right0 (b) (x sym2Id) (x sym2Swap)
  · rw [C2mul1]
    exact delta2right1 (b) (x sym2Id) (x sym2Swap)
theorem aug2c (b : Bool) : aug2 (cst sym2Group b) = false := by cases b <;> rfl
def grade2F2 : ZGrading C2 :=
  gradeF2 sym2Group delta2 delta2c delta2o delta2a delta2s delta2m
    (fun b y => by rw [delta2left, delta2c])
    (fun x b => by rw [delta2right, delta2c])
    (fun b c => by rw [delta2left, aug2c]; cases b <;> rfl)
    (fun x => by change C2.mul (cst sym2Group false) x = _; rw [delta2left]; rfl)
    (fun x => by change C2.mul x (cst sym2Group false) = _; rw [delta2right]; cases aug2 x <;> rfl)

abbrev B3 := B2 sym3Group
def delta3 (x : B3.Carrier) : Bool := xor (x sym3S1) (xor (x sym3S2) (x sym3S3))
def aug3 (x : B3.Carrier) : Bool := xor (x sym3Id) (xor (x sym3S1) (xor (x sym3S2) (xor (x sym3C) (xor (x sym3C2) (x sym3S3)))))
theorem B3mul0 (x y : B3.Carrier) : B3.mul x y sym3Id = xor (((x sym3Id) && (y sym3Id))) (xor (((x sym3S1) && (y sym3S1))) (xor (((x sym3S2) && (y sym3S2))) (xor (((x sym3C) && (y sym3C2))) (xor (((x sym3C2) && (y sym3C))) (xor (((x sym3S3) && (y sym3S3))) (false)))))) := by
  change xor (((x sym3Id) && (y (Perm.comp (Perm.inv sym3Id) sym3Id)))) (xor (((x sym3S1) && (y (Perm.comp (Perm.inv sym3S1) sym3Id)))) (xor (((x sym3S2) && (y (Perm.comp (Perm.inv sym3S2) sym3Id)))) (xor (((x sym3C) && (y (Perm.comp (Perm.inv sym3C) sym3Id)))) (xor (((x sym3C2) && (y (Perm.comp (Perm.inv sym3C2) sym3Id)))) (xor (((x sym3S3) && (y (Perm.comp (Perm.inv sym3S3) sym3Id)))) (false)))))) = _
  rw [A3t0_0, A3t0_1, A3t0_2, A3t0_3, A3t0_4, A3t0_5]
theorem B3mul1 (x y : B3.Carrier) : B3.mul x y sym3S1 = xor (((x sym3Id) && (y sym3S1))) (xor (((x sym3S1) && (y sym3Id))) (xor (((x sym3S2) && (y sym3C2))) (xor (((x sym3C) && (y sym3S2))) (xor (((x sym3C2) && (y sym3S3))) (xor (((x sym3S3) && (y sym3C))) (false)))))) := by
  change xor (((x sym3Id) && (y (Perm.comp (Perm.inv sym3Id) sym3S1)))) (xor (((x sym3S1) && (y (Perm.comp (Perm.inv sym3S1) sym3S1)))) (xor (((x sym3S2) && (y (Perm.comp (Perm.inv sym3S2) sym3S1)))) (xor (((x sym3C) && (y (Perm.comp (Perm.inv sym3C) sym3S1)))) (xor (((x sym3C2) && (y (Perm.comp (Perm.inv sym3C2) sym3S1)))) (xor (((x sym3S3) && (y (Perm.comp (Perm.inv sym3S3) sym3S1)))) (false)))))) = _
  rw [A3t1_0, A3t1_1, A3t1_2, A3t1_3, A3t1_4, A3t1_5]
theorem B3mul2 (x y : B3.Carrier) : B3.mul x y sym3S2 = xor (((x sym3Id) && (y sym3S2))) (xor (((x sym3S1) && (y sym3C))) (xor (((x sym3S2) && (y sym3Id))) (xor (((x sym3C) && (y sym3S3))) (xor (((x sym3C2) && (y sym3S1))) (xor (((x sym3S3) && (y sym3C2))) (false)))))) := by
  change xor (((x sym3Id) && (y (Perm.comp (Perm.inv sym3Id) sym3S2)))) (xor (((x sym3S1) && (y (Perm.comp (Perm.inv sym3S1) sym3S2)))) (xor (((x sym3S2) && (y (Perm.comp (Perm.inv sym3S2) sym3S2)))) (xor (((x sym3C) && (y (Perm.comp (Perm.inv sym3C) sym3S2)))) (xor (((x sym3C2) && (y (Perm.comp (Perm.inv sym3C2) sym3S2)))) (xor (((x sym3S3) && (y (Perm.comp (Perm.inv sym3S3) sym3S2)))) (false)))))) = _
  rw [A3t2_0, A3t2_1, A3t2_2, A3t2_3, A3t2_4, A3t2_5]
theorem B3mul3 (x y : B3.Carrier) : B3.mul x y sym3C = xor (((x sym3Id) && (y sym3C))) (xor (((x sym3S1) && (y sym3S2))) (xor (((x sym3S2) && (y sym3S3))) (xor (((x sym3C) && (y sym3Id))) (xor (((x sym3C2) && (y sym3C2))) (xor (((x sym3S3) && (y sym3S1))) (false)))))) := by
  change xor (((x sym3Id) && (y (Perm.comp (Perm.inv sym3Id) sym3C)))) (xor (((x sym3S1) && (y (Perm.comp (Perm.inv sym3S1) sym3C)))) (xor (((x sym3S2) && (y (Perm.comp (Perm.inv sym3S2) sym3C)))) (xor (((x sym3C) && (y (Perm.comp (Perm.inv sym3C) sym3C)))) (xor (((x sym3C2) && (y (Perm.comp (Perm.inv sym3C2) sym3C)))) (xor (((x sym3S3) && (y (Perm.comp (Perm.inv sym3S3) sym3C)))) (false)))))) = _
  rw [A3t3_0, A3t3_1, A3t3_2, A3t3_3, A3t3_4, A3t3_5]
theorem B3mul4 (x y : B3.Carrier) : B3.mul x y sym3C2 = xor (((x sym3Id) && (y sym3C2))) (xor (((x sym3S1) && (y sym3S3))) (xor (((x sym3S2) && (y sym3S1))) (xor (((x sym3C) && (y sym3C))) (xor (((x sym3C2) && (y sym3Id))) (xor (((x sym3S3) && (y sym3S2))) (false)))))) := by
  change xor (((x sym3Id) && (y (Perm.comp (Perm.inv sym3Id) sym3C2)))) (xor (((x sym3S1) && (y (Perm.comp (Perm.inv sym3S1) sym3C2)))) (xor (((x sym3S2) && (y (Perm.comp (Perm.inv sym3S2) sym3C2)))) (xor (((x sym3C) && (y (Perm.comp (Perm.inv sym3C) sym3C2)))) (xor (((x sym3C2) && (y (Perm.comp (Perm.inv sym3C2) sym3C2)))) (xor (((x sym3S3) && (y (Perm.comp (Perm.inv sym3S3) sym3C2)))) (false)))))) = _
  rw [A3t4_0, A3t4_1, A3t4_2, A3t4_3, A3t4_4, A3t4_5]
theorem B3mul5 (x y : B3.Carrier) : B3.mul x y sym3S3 = xor (((x sym3Id) && (y sym3S3))) (xor (((x sym3S1) && (y sym3C2))) (xor (((x sym3S2) && (y sym3C))) (xor (((x sym3C) && (y sym3S1))) (xor (((x sym3C2) && (y sym3S2))) (xor (((x sym3S3) && (y sym3Id))) (false)))))) := by
  change xor (((x sym3Id) && (y (Perm.comp (Perm.inv sym3Id) sym3S3)))) (xor (((x sym3S1) && (y (Perm.comp (Perm.inv sym3S1) sym3S3)))) (xor (((x sym3S2) && (y (Perm.comp (Perm.inv sym3S2) sym3S3)))) (xor (((x sym3C) && (y (Perm.comp (Perm.inv sym3C) sym3S3)))) (xor (((x sym3C2) && (y (Perm.comp (Perm.inv sym3C2) sym3S3)))) (xor (((x sym3S3) && (y (Perm.comp (Perm.inv sym3S3) sym3S3)))) (false)))))) = _
  rw [A3t5_0, A3t5_1, A3t5_2, A3t5_3, A3t5_4, A3t5_5]
theorem delta3c (b : Bool) : delta3 (cst sym3Group b) = b := by cases b <;> rfl
theorem delta3o : delta3 B3.one = false := rfl
theorem delta3aAux (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Bool) : xor (xor (a1) (b1)) (xor (xor (a2) (b2)) (xor (a5) (b5))) = xor (xor (a1) (xor (a2) (a5))) (xor (b1) (xor (b2) (b5))) := by
  revert a4 a5 b0 b1 b2 b3 b4 b5
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> decide
theorem delta3a (x y : B3.Carrier) : delta3 (B3.add x y) = xor (delta3 x) (delta3 y) := by
  exact delta3aAux (x sym3Id) (x sym3S1) (x sym3S2) (x sym3C) (x sym3C2) (x sym3S3) (y sym3Id) (y sym3S1) (y sym3S2) (y sym3C) (y sym3C2) (y sym3S3)
theorem delta3sAux (r a0 a1 a2 a3 a4 a5 : Bool) : xor (((r) && (a1))) (xor (((r) && (a2))) (((r) && (a5)))) = ((r) && (xor (a1) (xor (a2) (a5)))) := by
  revert r a0 a1 a2 a3 a4 a5
  decide
theorem delta3s (r : f2Ring.Carrier) (x : B3.Carrier) : delta3 (B3.smul r x) = (r && delta3 x) := by
  exact delta3sAux (r) (x sym3Id) (x sym3S1) (x sym3S2) (x sym3C) (x sym3C2) (x sym3S3)
theorem delta3mAux (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Bool) : xor (a1) (xor (a2) (a5)) = false → xor (b1) (xor (b2) (b5)) = false → xor (xor (((a0) && (b1))) (xor (((a1) && (b0))) (xor (((a2) && (b4))) (xor (((a3) && (b2))) (xor (((a4) && (b5))) (xor (((a5) && (b3))) (false))))))) (xor (xor (((a0) && (b2))) (xor (((a1) && (b3))) (xor (((a2) && (b0))) (xor (((a3) && (b5))) (xor (((a4) && (b1))) (xor (((a5) && (b4))) (false))))))) (xor (((a0) && (b5))) (xor (((a1) && (b4))) (xor (((a2) && (b3))) (xor (((a3) && (b1))) (xor (((a4) && (b2))) (xor (((a5) && (b0))) (false)))))))) = false := by
  revert a4 a5 b0 b1 b2 b3 b4 b5
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> decide
theorem delta3m (x y : B3.Carrier) (hx : delta3 x = false) (hy : delta3 y = false) : delta3 (B3.mul x y) = false := by
  change xor (B3.mul x y sym3S1) (xor (B3.mul x y sym3S2) (B3.mul x y sym3S3)) = false
  rw [B3mul1, B3mul2, B3mul5]
  exact delta3mAux (x sym3Id) (x sym3S1) (x sym3S2) (x sym3C) (x sym3C2) (x sym3S3) (y sym3Id) (y sym3S1) (y sym3S2) (y sym3C) (y sym3C2) (y sym3S3) hx hy
theorem delta3left0 (b b0 b1 b2 b3 b4 b5 : Bool) : xor (((b) && (b0))) (xor (((b) && (b1))) (xor (((b) && (b2))) (xor (((b) && (b4))) (xor (((b) && (b3))) (xor (((b) && (b5))) (false)))))) = ((b) && (xor (b0) (xor (b1) (xor (b2) (xor (b3) (xor (b4) (b5))))))) := by
  revert b b0 b1 b2 b3 b4 b5
  decide
theorem delta3left1 (b b0 b1 b2 b3 b4 b5 : Bool) : xor (((b) && (b1))) (xor (((b) && (b0))) (xor (((b) && (b4))) (xor (((b) && (b2))) (xor (((b) && (b5))) (xor (((b) && (b3))) (false)))))) = ((b) && (xor (b0) (xor (b1) (xor (b2) (xor (b3) (xor (b4) (b5))))))) := by
  revert b b0 b1 b2 b3 b4 b5
  decide
theorem delta3left2 (b b0 b1 b2 b3 b4 b5 : Bool) : xor (((b) && (b2))) (xor (((b) && (b3))) (xor (((b) && (b0))) (xor (((b) && (b5))) (xor (((b) && (b1))) (xor (((b) && (b4))) (false)))))) = ((b) && (xor (b0) (xor (b1) (xor (b2) (xor (b3) (xor (b4) (b5))))))) := by
  revert b b0 b1 b2 b3 b4 b5
  decide
theorem delta3left3 (b b0 b1 b2 b3 b4 b5 : Bool) : xor (((b) && (b3))) (xor (((b) && (b2))) (xor (((b) && (b5))) (xor (((b) && (b0))) (xor (((b) && (b4))) (xor (((b) && (b1))) (false)))))) = ((b) && (xor (b0) (xor (b1) (xor (b2) (xor (b3) (xor (b4) (b5))))))) := by
  revert b b0 b1 b2 b3 b4 b5
  decide
theorem delta3left4 (b b0 b1 b2 b3 b4 b5 : Bool) : xor (((b) && (b4))) (xor (((b) && (b5))) (xor (((b) && (b1))) (xor (((b) && (b3))) (xor (((b) && (b0))) (xor (((b) && (b2))) (false)))))) = ((b) && (xor (b0) (xor (b1) (xor (b2) (xor (b3) (xor (b4) (b5))))))) := by
  revert b b0 b1 b2 b3 b4 b5
  decide
theorem delta3left5 (b b0 b1 b2 b3 b4 b5 : Bool) : xor (((b) && (b5))) (xor (((b) && (b4))) (xor (((b) && (b3))) (xor (((b) && (b1))) (xor (((b) && (b2))) (xor (((b) && (b0))) (false)))))) = ((b) && (xor (b0) (xor (b1) (xor (b2) (xor (b3) (xor (b4) (b5))))))) := by
  revert b b0 b1 b2 b3 b4 b5
  decide
theorem delta3left (b : Bool) (y : B3.Carrier) : B3.mul (cst sym3Group b) y = cst sym3Group (b && aug3 y) := by
  funext g
  rcases cases3 g with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [B3mul0]
    exact delta3left0 (b) (y sym3Id) (y sym3S1) (y sym3S2) (y sym3C) (y sym3C2) (y sym3S3)
  · rw [B3mul1]
    exact delta3left1 (b) (y sym3Id) (y sym3S1) (y sym3S2) (y sym3C) (y sym3C2) (y sym3S3)
  · rw [B3mul2]
    exact delta3left2 (b) (y sym3Id) (y sym3S1) (y sym3S2) (y sym3C) (y sym3C2) (y sym3S3)
  · rw [B3mul3]
    exact delta3left3 (b) (y sym3Id) (y sym3S1) (y sym3S2) (y sym3C) (y sym3C2) (y sym3S3)
  · rw [B3mul4]
    exact delta3left4 (b) (y sym3Id) (y sym3S1) (y sym3S2) (y sym3C) (y sym3C2) (y sym3S3)
  · rw [B3mul5]
    exact delta3left5 (b) (y sym3Id) (y sym3S1) (y sym3S2) (y sym3C) (y sym3C2) (y sym3S3)
theorem delta3right0 (b a0 a1 a2 a3 a4 a5 : Bool) : xor (((a0) && (b))) (xor (((a1) && (b))) (xor (((a2) && (b))) (xor (((a3) && (b))) (xor (((a4) && (b))) (xor (((a5) && (b))) (false)))))) = ((xor (a0) (xor (a1) (xor (a2) (xor (a3) (xor (a4) (a5)))))) && (b)) := by
  revert b a0 a1 a2 a3 a4 a5
  decide
theorem delta3right1 (b a0 a1 a2 a3 a4 a5 : Bool) : xor (((a0) && (b))) (xor (((a1) && (b))) (xor (((a2) && (b))) (xor (((a3) && (b))) (xor (((a4) && (b))) (xor (((a5) && (b))) (false)))))) = ((xor (a0) (xor (a1) (xor (a2) (xor (a3) (xor (a4) (a5)))))) && (b)) := by
  revert b a0 a1 a2 a3 a4 a5
  decide
theorem delta3right2 (b a0 a1 a2 a3 a4 a5 : Bool) : xor (((a0) && (b))) (xor (((a1) && (b))) (xor (((a2) && (b))) (xor (((a3) && (b))) (xor (((a4) && (b))) (xor (((a5) && (b))) (false)))))) = ((xor (a0) (xor (a1) (xor (a2) (xor (a3) (xor (a4) (a5)))))) && (b)) := by
  revert b a0 a1 a2 a3 a4 a5
  decide
theorem delta3right3 (b a0 a1 a2 a3 a4 a5 : Bool) : xor (((a0) && (b))) (xor (((a1) && (b))) (xor (((a2) && (b))) (xor (((a3) && (b))) (xor (((a4) && (b))) (xor (((a5) && (b))) (false)))))) = ((xor (a0) (xor (a1) (xor (a2) (xor (a3) (xor (a4) (a5)))))) && (b)) := by
  revert b a0 a1 a2 a3 a4 a5
  decide
theorem delta3right4 (b a0 a1 a2 a3 a4 a5 : Bool) : xor (((a0) && (b))) (xor (((a1) && (b))) (xor (((a2) && (b))) (xor (((a3) && (b))) (xor (((a4) && (b))) (xor (((a5) && (b))) (false)))))) = ((xor (a0) (xor (a1) (xor (a2) (xor (a3) (xor (a4) (a5)))))) && (b)) := by
  revert b a0 a1 a2 a3 a4 a5
  decide
theorem delta3right5 (b a0 a1 a2 a3 a4 a5 : Bool) : xor (((a0) && (b))) (xor (((a1) && (b))) (xor (((a2) && (b))) (xor (((a3) && (b))) (xor (((a4) && (b))) (xor (((a5) && (b))) (false)))))) = ((xor (a0) (xor (a1) (xor (a2) (xor (a3) (xor (a4) (a5)))))) && (b)) := by
  revert b a0 a1 a2 a3 a4 a5
  decide
theorem delta3right (x : B3.Carrier) (b : Bool) : B3.mul x (cst sym3Group b) = cst sym3Group (aug3 x && b) := by
  funext g
  rcases cases3 g with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [B3mul0]
    exact delta3right0 (b) (x sym3Id) (x sym3S1) (x sym3S2) (x sym3C) (x sym3C2) (x sym3S3)
  · rw [B3mul1]
    exact delta3right1 (b) (x sym3Id) (x sym3S1) (x sym3S2) (x sym3C) (x sym3C2) (x sym3S3)
  · rw [B3mul2]
    exact delta3right2 (b) (x sym3Id) (x sym3S1) (x sym3S2) (x sym3C) (x sym3C2) (x sym3S3)
  · rw [B3mul3]
    exact delta3right3 (b) (x sym3Id) (x sym3S1) (x sym3S2) (x sym3C) (x sym3C2) (x sym3S3)
  · rw [B3mul4]
    exact delta3right4 (b) (x sym3Id) (x sym3S1) (x sym3S2) (x sym3C) (x sym3C2) (x sym3S3)
  · rw [B3mul5]
    exact delta3right5 (b) (x sym3Id) (x sym3S1) (x sym3S2) (x sym3C) (x sym3C2) (x sym3S3)
theorem aug3c (b : Bool) : aug3 (cst sym3Group b) = false := by cases b <;> rfl
def grade3F2 : ZGrading B3 :=
  gradeF2 sym3Group delta3 delta3c delta3o delta3a delta3s delta3m
    (fun b y => by rw [delta3left, delta3c])
    (fun x b => by rw [delta3right, delta3c])
    (fun b c => by rw [delta3left, aug3c]; cases b <;> rfl)
    (fun x => by change B3.mul (cst sym3Group false) x = _; rw [delta3left]; rfl)
    (fun x => by change B3.mul x (cst sym3Group false) = _; rw [delta3right]; cases aug3 x <;> rfl)

end OMA.Aux_mo_390888
namespace OMA.Aux_mo_390888
open OMA.S_mo_390888

theorem cube32 (x : A32.Carrier) : A32.mul (A32.mul x x) x = x := by
  have z (a b : ZMod 3) :
      (a*a + (b*b+0))*a + (((a*b+(b*a+0))*b)+0) = a ∧
      (a*a + (b*b+0))*b + (((a*b+(b*a+0))*a)+0) = b := by
    revert a b
    decide
  funext g
  rcases cases2 g with rfl | rfl
  · apply z3inj
    rw [A32mul0, A32mul0, A32mul1]
    exact (z (z3 (x sym2Id)) (z3 (x sym2Swap))).1
  · apply z3inj
    rw [A32mul1, A32mul0, A32mul1]
    exact (z (z3 (x sym2Id)) (z3 (x sym2Swap))).2

theorem trivial32 (G : ZGrading A32) : ¬ IsNontrivialGrading G := by
  rintro ⟨d, x, hd, hx, hn⟩
  have h := G.mul_mem (d+d) d (A32.mul x x) x (G.mul_mem d d x x hx hx) hx
  rw [cube32] at h
  have h1 := G.decomp_homog_eq d x hx
  have h2 := G.decomp_homog_ne (d+d+d) d x h (by omega)
  exact hn (h1.symm.trans h2)

def gradeQ : ZGrading A3 := pullGrade quiverAlgF3Grading equivQ Qzero Qone Qadd Qmul Qsmul

def isoQ : GradedAlgIso A3 gradeQ quiverAlgF3 quiverAlgF3Grading where
  toFun := equivQ
  invFun := equivQ.symm
  left_inv := equivQ.symm_apply_apply
  right_inv := equivQ.apply_symm_apply
  map_one := Qone
  map_add := Qadd
  map_mul := Qmul
  map_smul := Qsmul
  map_homog _ _ := Iff.rfl

theorem q1nz : fromQ ⟨0,0,1,0,0,0⟩ ≠ A3.zero := by
  intro h
  have hh := congrFun h sym3S2
  change (1 : Fin 3) = 0 at hh
  contradiction

theorem q1hom : gradeQ.isHomog 1 (fromQ ⟨0,0,1,0,0,0⟩) := by
  change quiverAlgF3Grading.isHomog 1 (toQ (fromQ ⟨0,0,1,0,0,0⟩))
  rw [toQ_fromQ]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem q_not : ¬ IsHomogeneous gradeQ (groupBasis f3Ring sym3Group sym3S2) := by
  rintro ⟨d, h⟩
  change quiverIsHomog d (⟨1,2,1,1,2,1⟩ : QuiverElemF3) at h
  match d with
  | 0 => have hh : (1 : Fin 3) = 0 := h.1
         contradiction
  | 1 => have hh : (1 : Fin 3) = 0 := h.1
         contradiction
  | 2 => have hh : (1 : Fin 3) = 0 := h.1
         contradiction
  | Int.negSucc _ => have hh : (⟨1,2,1,1,2,1⟩ : QuiverElemF3) = quiverAlgF3.zero := h
                     have hh' := congrArg QuiverElemF3.c0 hh
                     contradiction
  | Int.ofNat (_+3) => have hh : (⟨1,2,1,1,2,1⟩ : QuiverElemF3) = quiverAlgF3.zero := h
                       have hh' := congrArg QuiverElemF3.c0 hh
                       contradiction

theorem g2nz : C2.add (groupBasis f2Ring sym2Group sym2Id)
    (groupBasis f2Ring sym2Group sym2Swap) ≠ C2.zero := by
  intro h
  have hh := congrFun h sym2Id
  change true = false at hh
  contradiction

theorem g3nz : groupSumAll f2Ring sym3Group ≠ B3.zero := by
  intro h
  have hh := congrFun h sym3Id
  change true = false at hh
  contradiction

theorem g2hom2 : grade2F2.isHomog 2 (C2.add (groupBasis f2Ring sym2Group sym2Id)
    (groupBasis f2Ring sym2Group sym2Swap)) := by
  change C2.add (groupBasis f2Ring sym2Group sym2Id)
    (groupBasis f2Ring sym2Group sym2Swap) = cst sym2Group true
  funext g
  rcases cases2 g with rfl | rfl <;> rfl

theorem g2not : ¬ IsHomogeneous grade2F2 (groupBasis f2Ring sym2Group sym2Swap) := by
  rintro ⟨d,h⟩
  change F2Hom sym2Group delta2 d _ at h
  by_cases h0 : d = 0
  · subst d
    change true = false at h
    contradiction
  by_cases h2 : d = 2
  · subst d
    change groupBasis f2Ring sym2Group sym2Swap = cst sym2Group true at h
    have hh := congrFun h sym2Id
    change false = true at hh
    contradiction
  · simp only [F2Hom,h0,h2,if_false] at h
    have hh := congrFun h sym2Swap
    change true = false at hh
    contradiction

theorem g3not : ¬ IsHomogeneous grade3F2 (groupBasis f2Ring sym3Group sym3S1) := by
  rintro ⟨d,h⟩
  change F2Hom sym3Group delta3 d _ at h
  by_cases h0 : d = 0
  · subst d
    change true = false at h
    contradiction
  by_cases h2 : d = 2
  · subst d
    change groupBasis f2Ring sym3Group sym3S1 = cst sym3Group true at h
    have hh := congrFun h sym3Id
    change false = true at hh
    contradiction
  · simp only [F2Hom,h0,h2,if_false] at h
    have hh := congrFun h sym3S1
    change true = false at hh
    contradiction

end OMA.Aux_mo_390888

theorem OMA.solution : type_of% @OMA.S_mo_390888.main := by
  open OMA.S_mo_390888 OMA.Aux_mo_390888 in
  refine ⟨⟨grade2F2, ⟨2, _, by decide, g2hom2, g2nz⟩, ?_, g2hom2, g2not⟩,
    ⟨grade3F2, ⟨2, _, by decide, ?_, g3nz⟩, ?_, ?_, g3nz, g3not⟩,
    ⟨gradeQ, ⟨1, _, by decide, q1hom, q1nz⟩, ⟨isoQ⟩, ?_, ⟨_,q1hom,q1nz⟩, ?_, q_not⟩, trivial32⟩
  all_goals first | rfl | exact ⟨rfl,rfl,rfl,rfl⟩
