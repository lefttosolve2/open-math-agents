import OMAStatements.S_mo_295285

/-!
The 120 permutations of `Fin 5` are listed explicitly (the list has no duplicates and `5! = 120`
members, so it is all of them). For each of the seven representatives the number of orbits of
`⟨σ, σ⁻¹ π⟩` is computed once for every `σ` of the list, and the table entries are the multiplicities
of `1, …, 5` among these 120 values.
-/

namespace MO295285

open OMA.S_mo_295285 Equiv

def allPerms : List (Perm (Fin 5)) := [
  ⟨![0, 1, 2, 3, 4], ![0, 1, 2, 3, 4], by decide, by decide⟩,
  ⟨![0, 1, 2, 4, 3], ![0, 1, 2, 4, 3], by decide, by decide⟩,
  ⟨![0, 1, 3, 2, 4], ![0, 1, 3, 2, 4], by decide, by decide⟩,
  ⟨![0, 1, 3, 4, 2], ![0, 1, 4, 2, 3], by decide, by decide⟩,
  ⟨![0, 1, 4, 2, 3], ![0, 1, 3, 4, 2], by decide, by decide⟩,
  ⟨![0, 1, 4, 3, 2], ![0, 1, 4, 3, 2], by decide, by decide⟩,
  ⟨![0, 2, 1, 3, 4], ![0, 2, 1, 3, 4], by decide, by decide⟩,
  ⟨![0, 2, 1, 4, 3], ![0, 2, 1, 4, 3], by decide, by decide⟩,
  ⟨![0, 2, 3, 1, 4], ![0, 3, 1, 2, 4], by decide, by decide⟩,
  ⟨![0, 2, 3, 4, 1], ![0, 4, 1, 2, 3], by decide, by decide⟩,
  ⟨![0, 2, 4, 1, 3], ![0, 3, 1, 4, 2], by decide, by decide⟩,
  ⟨![0, 2, 4, 3, 1], ![0, 4, 1, 3, 2], by decide, by decide⟩,
  ⟨![0, 3, 1, 2, 4], ![0, 2, 3, 1, 4], by decide, by decide⟩,
  ⟨![0, 3, 1, 4, 2], ![0, 2, 4, 1, 3], by decide, by decide⟩,
  ⟨![0, 3, 2, 1, 4], ![0, 3, 2, 1, 4], by decide, by decide⟩,
  ⟨![0, 3, 2, 4, 1], ![0, 4, 2, 1, 3], by decide, by decide⟩,
  ⟨![0, 3, 4, 1, 2], ![0, 3, 4, 1, 2], by decide, by decide⟩,
  ⟨![0, 3, 4, 2, 1], ![0, 4, 3, 1, 2], by decide, by decide⟩,
  ⟨![0, 4, 1, 2, 3], ![0, 2, 3, 4, 1], by decide, by decide⟩,
  ⟨![0, 4, 1, 3, 2], ![0, 2, 4, 3, 1], by decide, by decide⟩,
  ⟨![0, 4, 2, 1, 3], ![0, 3, 2, 4, 1], by decide, by decide⟩,
  ⟨![0, 4, 2, 3, 1], ![0, 4, 2, 3, 1], by decide, by decide⟩,
  ⟨![0, 4, 3, 1, 2], ![0, 3, 4, 2, 1], by decide, by decide⟩,
  ⟨![0, 4, 3, 2, 1], ![0, 4, 3, 2, 1], by decide, by decide⟩,
  ⟨![1, 0, 2, 3, 4], ![1, 0, 2, 3, 4], by decide, by decide⟩,
  ⟨![1, 0, 2, 4, 3], ![1, 0, 2, 4, 3], by decide, by decide⟩,
  ⟨![1, 0, 3, 2, 4], ![1, 0, 3, 2, 4], by decide, by decide⟩,
  ⟨![1, 0, 3, 4, 2], ![1, 0, 4, 2, 3], by decide, by decide⟩,
  ⟨![1, 0, 4, 2, 3], ![1, 0, 3, 4, 2], by decide, by decide⟩,
  ⟨![1, 0, 4, 3, 2], ![1, 0, 4, 3, 2], by decide, by decide⟩,
  ⟨![1, 2, 0, 3, 4], ![2, 0, 1, 3, 4], by decide, by decide⟩,
  ⟨![1, 2, 0, 4, 3], ![2, 0, 1, 4, 3], by decide, by decide⟩,
  ⟨![1, 2, 3, 0, 4], ![3, 0, 1, 2, 4], by decide, by decide⟩,
  ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩,
  ⟨![1, 2, 4, 0, 3], ![3, 0, 1, 4, 2], by decide, by decide⟩,
  ⟨![1, 2, 4, 3, 0], ![4, 0, 1, 3, 2], by decide, by decide⟩,
  ⟨![1, 3, 0, 2, 4], ![2, 0, 3, 1, 4], by decide, by decide⟩,
  ⟨![1, 3, 0, 4, 2], ![2, 0, 4, 1, 3], by decide, by decide⟩,
  ⟨![1, 3, 2, 0, 4], ![3, 0, 2, 1, 4], by decide, by decide⟩,
  ⟨![1, 3, 2, 4, 0], ![4, 0, 2, 1, 3], by decide, by decide⟩,
  ⟨![1, 3, 4, 0, 2], ![3, 0, 4, 1, 2], by decide, by decide⟩,
  ⟨![1, 3, 4, 2, 0], ![4, 0, 3, 1, 2], by decide, by decide⟩,
  ⟨![1, 4, 0, 2, 3], ![2, 0, 3, 4, 1], by decide, by decide⟩,
  ⟨![1, 4, 0, 3, 2], ![2, 0, 4, 3, 1], by decide, by decide⟩,
  ⟨![1, 4, 2, 0, 3], ![3, 0, 2, 4, 1], by decide, by decide⟩,
  ⟨![1, 4, 2, 3, 0], ![4, 0, 2, 3, 1], by decide, by decide⟩,
  ⟨![1, 4, 3, 0, 2], ![3, 0, 4, 2, 1], by decide, by decide⟩,
  ⟨![1, 4, 3, 2, 0], ![4, 0, 3, 2, 1], by decide, by decide⟩,
  ⟨![2, 0, 1, 3, 4], ![1, 2, 0, 3, 4], by decide, by decide⟩,
  ⟨![2, 0, 1, 4, 3], ![1, 2, 0, 4, 3], by decide, by decide⟩,
  ⟨![2, 0, 3, 1, 4], ![1, 3, 0, 2, 4], by decide, by decide⟩,
  ⟨![2, 0, 3, 4, 1], ![1, 4, 0, 2, 3], by decide, by decide⟩,
  ⟨![2, 0, 4, 1, 3], ![1, 3, 0, 4, 2], by decide, by decide⟩,
  ⟨![2, 0, 4, 3, 1], ![1, 4, 0, 3, 2], by decide, by decide⟩,
  ⟨![2, 1, 0, 3, 4], ![2, 1, 0, 3, 4], by decide, by decide⟩,
  ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩,
  ⟨![2, 1, 3, 0, 4], ![3, 1, 0, 2, 4], by decide, by decide⟩,
  ⟨![2, 1, 3, 4, 0], ![4, 1, 0, 2, 3], by decide, by decide⟩,
  ⟨![2, 1, 4, 0, 3], ![3, 1, 0, 4, 2], by decide, by decide⟩,
  ⟨![2, 1, 4, 3, 0], ![4, 1, 0, 3, 2], by decide, by decide⟩,
  ⟨![2, 3, 0, 1, 4], ![2, 3, 0, 1, 4], by decide, by decide⟩,
  ⟨![2, 3, 0, 4, 1], ![2, 4, 0, 1, 3], by decide, by decide⟩,
  ⟨![2, 3, 1, 0, 4], ![3, 2, 0, 1, 4], by decide, by decide⟩,
  ⟨![2, 3, 1, 4, 0], ![4, 2, 0, 1, 3], by decide, by decide⟩,
  ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩,
  ⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩,
  ⟨![2, 4, 0, 1, 3], ![2, 3, 0, 4, 1], by decide, by decide⟩,
  ⟨![2, 4, 0, 3, 1], ![2, 4, 0, 3, 1], by decide, by decide⟩,
  ⟨![2, 4, 1, 0, 3], ![3, 2, 0, 4, 1], by decide, by decide⟩,
  ⟨![2, 4, 1, 3, 0], ![4, 2, 0, 3, 1], by decide, by decide⟩,
  ⟨![2, 4, 3, 0, 1], ![3, 4, 0, 2, 1], by decide, by decide⟩,
  ⟨![2, 4, 3, 1, 0], ![4, 3, 0, 2, 1], by decide, by decide⟩,
  ⟨![3, 0, 1, 2, 4], ![1, 2, 3, 0, 4], by decide, by decide⟩,
  ⟨![3, 0, 1, 4, 2], ![1, 2, 4, 0, 3], by decide, by decide⟩,
  ⟨![3, 0, 2, 1, 4], ![1, 3, 2, 0, 4], by decide, by decide⟩,
  ⟨![3, 0, 2, 4, 1], ![1, 4, 2, 0, 3], by decide, by decide⟩,
  ⟨![3, 0, 4, 1, 2], ![1, 3, 4, 0, 2], by decide, by decide⟩,
  ⟨![3, 0, 4, 2, 1], ![1, 4, 3, 0, 2], by decide, by decide⟩,
  ⟨![3, 1, 0, 2, 4], ![2, 1, 3, 0, 4], by decide, by decide⟩,
  ⟨![3, 1, 0, 4, 2], ![2, 1, 4, 0, 3], by decide, by decide⟩,
  ⟨![3, 1, 2, 0, 4], ![3, 1, 2, 0, 4], by decide, by decide⟩,
  ⟨![3, 1, 2, 4, 0], ![4, 1, 2, 0, 3], by decide, by decide⟩,
  ⟨![3, 1, 4, 0, 2], ![3, 1, 4, 0, 2], by decide, by decide⟩,
  ⟨![3, 1, 4, 2, 0], ![4, 1, 3, 0, 2], by decide, by decide⟩,
  ⟨![3, 2, 0, 1, 4], ![2, 3, 1, 0, 4], by decide, by decide⟩,
  ⟨![3, 2, 0, 4, 1], ![2, 4, 1, 0, 3], by decide, by decide⟩,
  ⟨![3, 2, 1, 0, 4], ![3, 2, 1, 0, 4], by decide, by decide⟩,
  ⟨![3, 2, 1, 4, 0], ![4, 2, 1, 0, 3], by decide, by decide⟩,
  ⟨![3, 2, 4, 0, 1], ![3, 4, 1, 0, 2], by decide, by decide⟩,
  ⟨![3, 2, 4, 1, 0], ![4, 3, 1, 0, 2], by decide, by decide⟩,
  ⟨![3, 4, 0, 1, 2], ![2, 3, 4, 0, 1], by decide, by decide⟩,
  ⟨![3, 4, 0, 2, 1], ![2, 4, 3, 0, 1], by decide, by decide⟩,
  ⟨![3, 4, 1, 0, 2], ![3, 2, 4, 0, 1], by decide, by decide⟩,
  ⟨![3, 4, 1, 2, 0], ![4, 2, 3, 0, 1], by decide, by decide⟩,
  ⟨![3, 4, 2, 0, 1], ![3, 4, 2, 0, 1], by decide, by decide⟩,
  ⟨![3, 4, 2, 1, 0], ![4, 3, 2, 0, 1], by decide, by decide⟩,
  ⟨![4, 0, 1, 2, 3], ![1, 2, 3, 4, 0], by decide, by decide⟩,
  ⟨![4, 0, 1, 3, 2], ![1, 2, 4, 3, 0], by decide, by decide⟩,
  ⟨![4, 0, 2, 1, 3], ![1, 3, 2, 4, 0], by decide, by decide⟩,
  ⟨![4, 0, 2, 3, 1], ![1, 4, 2, 3, 0], by decide, by decide⟩,
  ⟨![4, 0, 3, 1, 2], ![1, 3, 4, 2, 0], by decide, by decide⟩,
  ⟨![4, 0, 3, 2, 1], ![1, 4, 3, 2, 0], by decide, by decide⟩,
  ⟨![4, 1, 0, 2, 3], ![2, 1, 3, 4, 0], by decide, by decide⟩,
  ⟨![4, 1, 0, 3, 2], ![2, 1, 4, 3, 0], by decide, by decide⟩,
  ⟨![4, 1, 2, 0, 3], ![3, 1, 2, 4, 0], by decide, by decide⟩,
  ⟨![4, 1, 2, 3, 0], ![4, 1, 2, 3, 0], by decide, by decide⟩,
  ⟨![4, 1, 3, 0, 2], ![3, 1, 4, 2, 0], by decide, by decide⟩,
  ⟨![4, 1, 3, 2, 0], ![4, 1, 3, 2, 0], by decide, by decide⟩,
  ⟨![4, 2, 0, 1, 3], ![2, 3, 1, 4, 0], by decide, by decide⟩,
  ⟨![4, 2, 0, 3, 1], ![2, 4, 1, 3, 0], by decide, by decide⟩,
  ⟨![4, 2, 1, 0, 3], ![3, 2, 1, 4, 0], by decide, by decide⟩,
  ⟨![4, 2, 1, 3, 0], ![4, 2, 1, 3, 0], by decide, by decide⟩,
  ⟨![4, 2, 3, 0, 1], ![3, 4, 1, 2, 0], by decide, by decide⟩,
  ⟨![4, 2, 3, 1, 0], ![4, 3, 1, 2, 0], by decide, by decide⟩,
  ⟨![4, 3, 0, 1, 2], ![2, 3, 4, 1, 0], by decide, by decide⟩,
  ⟨![4, 3, 0, 2, 1], ![2, 4, 3, 1, 0], by decide, by decide⟩,
  ⟨![4, 3, 1, 0, 2], ![3, 2, 4, 1, 0], by decide, by decide⟩,
  ⟨![4, 3, 1, 2, 0], ![4, 2, 3, 1, 0], by decide, by decide⟩,
  ⟨![4, 3, 2, 0, 1], ![3, 4, 2, 1, 0], by decide, by decide⟩,
  ⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩]

set_option maxHeartbeats 4000000 in
theorem allPerms_nodup : allPerms.Nodup := by
  decide +kernel

theorem univ_eq : (Finset.univ : Finset (Perm (Fin 5))) = allPerms.toFinset := by
  refine (Finset.eq_univ_of_card _ ?_).symm
  rw [List.toFinset_card_of_nodup allPerms_nodup, Fintype.card_perm, Fintype.card_fin]
  decide +kernel

theorem factCount_eq (π : Perm (Fin 5)) (k : ℕ) :
    factCount π k = (allPerms.map fun s => numOrbits s (s⁻¹ * π)).count k := by
  unfold factCount
  have h : allPerms.toFinset.filter (fun s => numOrbits s (s⁻¹ * π) = k)
      = (allPerms.filter fun s => decide (numOrbits s (s⁻¹ * π) = k)).toFinset := by
    ext s
    simp
  rw [univ_eq, h, List.toFinset_card_of_nodup (allPerms_nodup.filter _),
    ← List.countP_eq_length_filter, List.count_eq_countP, List.countP_map]
  refine List.countP_congr fun s _ => ?_
  simp

set_option maxHeartbeats 4000000 in
theorem vals0 : (allPerms.map fun s => numOrbits s (s⁻¹ * rep 0)) = [
    5, 4, 4, 3, 3, 4, 4, 3, 3, 2, 2, 3, 3, 2, 4, 3, 3, 2, 2, 3, 3, 4, 2, 3, 4, 3, 3, 2, 2, 3,
    3, 2, 2, 1, 1, 2, 2, 1, 3, 2, 2, 1, 1, 2, 2, 3, 1, 2, 3, 2, 2, 1, 1, 2, 4, 3, 3, 2, 2, 3,
    3, 2, 2, 1, 1, 2, 2, 3, 1, 2, 2, 1, 2, 1, 3, 2, 2, 1, 3, 2, 4, 3, 3, 2, 2, 1, 3, 2, 2, 1,
    1, 2, 2, 1, 3, 2, 1, 2, 2, 3, 1, 2, 2, 3, 3, 4, 2, 3, 1, 2, 2, 3, 1, 2, 2, 1, 1, 2, 2, 3] := by
  decide +kernel

theorem row0 : ∀ k : Fin 5, factCount (rep 0) (k.val + 1) = table 0 k := by
  intro k
  rw [factCount_eq, vals0]
  revert k
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem vals1 : (allPerms.map fun s => numOrbits s (s⁻¹ * rep 1)) = [
    4, 3, 3, 2, 2, 3, 3, 2, 2, 1, 1, 2, 2, 1, 3, 2, 2, 1, 1, 2, 2, 3, 1, 2, 4, 3, 3, 2, 2, 3,
    3, 2, 2, 1, 1, 2, 2, 1, 3, 2, 2, 1, 1, 2, 2, 3, 1, 2, 3, 2, 2, 1, 1, 2, 3, 2, 2, 1, 1, 2,
    2, 1, 2, 1, 1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 2, 2, 1, 2, 2, 3, 1, 2, 1, 2, 2, 3, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 2, 2] := by
  decide +kernel

theorem row1 : ∀ k : Fin 5, factCount (rep 1) (k.val + 1) = table 1 k := by
  intro k
  rw [factCount_eq, vals1]
  revert k
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem vals2 : (allPerms.map fun s => numOrbits s (s⁻¹ * rep 2)) = [
    3, 2, 3, 2, 2, 2, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 2, 3, 2, 3, 2, 2, 2,
    2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1,
    2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  decide +kernel

theorem row2 : ∀ k : Fin 5, factCount (rep 2) (k.val + 1) = table 2 k := by
  intro k
  rw [factCount_eq, vals2]
  revert k
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem vals3 : (allPerms.map fun s => numOrbits s (s⁻¹ * rep 3)) = [
    3, 2, 2, 1, 1, 2, 3, 2, 2, 1, 1, 2, 2, 1, 2, 1, 1, 1, 1, 2, 1, 2, 1, 1, 3, 2, 2, 1, 1, 2,
    3, 2, 2, 1, 1, 2, 2, 1, 2, 1, 1, 1, 1, 2, 1, 2, 1, 1, 3, 2, 2, 1, 1, 2, 3, 2, 2, 1, 1, 2,
    2, 1, 2, 1, 1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1] := by
  decide +kernel

theorem row3 : ∀ k : Fin 5, factCount (rep 3) (k.val + 1) = table 3 k := by
  intro k
  rw [factCount_eq, vals3]
  revert k
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem vals4 : (allPerms.map fun s => numOrbits s (s⁻¹ * rep 4)) = [
    2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1,
    2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  decide +kernel

theorem row4 : ∀ k : Fin 5, factCount (rep 4) (k.val + 1) = table 4 k := by
  intro k
  rw [factCount_eq, vals4]
  revert k
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem vals5 : (allPerms.map fun s => numOrbits s (s⁻¹ * rep 5)) = [
    2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1,
    2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1,
    2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  decide +kernel

theorem row5 : ∀ k : Fin 5, factCount (rep 5) (k.val + 1) = table 5 k := by
  intro k
  rw [factCount_eq, vals5]
  revert k
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem vals6 : (allPerms.map fun s => numOrbits s (s⁻¹ * rep 6)) = [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  decide +kernel

theorem row6 : ∀ k : Fin 5, factCount (rep 6) (k.val + 1) = table 6 k := by
  intro k
  rw [factCount_eq, vals6]
  revert k
  decide +kernel

end MO295285

theorem OMA.solution : type_of% @OMA.S_mo_295285.main := by
  intro r
  fin_cases r
  · exact MO295285.row0
  · exact MO295285.row1
  · exact MO295285.row2
  · exact MO295285.row3
  · exact MO295285.row4
  · exact MO295285.row5
  · exact MO295285.row6
