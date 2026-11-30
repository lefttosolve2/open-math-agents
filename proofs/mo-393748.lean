import OMAStatements.S_mo_393748

open OMA.S_mo_393748

/-- Use the explicit list of permutations so the kernel can reduce each sum. -/
private theorem sum_by_list (n : ℕ) :
    (∑ π : Equiv.Perm (Fin n), maxcyc π) =
      ((permsOfList (List.finRange n)).map (@maxcyc n)).sum := by
  let s : Finset (Equiv.Perm (Fin n)) :=
    ⟨permsOfList (List.finRange n),
      nodup_permsOfList (List.nodup_finRange n)⟩
  have hs : Finset.univ = s := by
    ext p
    simp only [Finset.mem_univ, true_iff, s]
    exact mem_permsOfList_of_mem (fun x _ => List.mem_finRange x)
  rw [hs]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_393748.main := by
  have h1 : (∑ π : Equiv.Perm (Fin 1), maxcyc π) = 1 := by rw [sum_by_list]; rfl
  have h2 : (∑ π : Equiv.Perm (Fin 2), maxcyc π) = 3 := by rw [sum_by_list]; rfl
  have h3 : (∑ π : Equiv.Perm (Fin 3), maxcyc π) = 13 := by rw [sum_by_list]; rfl
  have h4 : (∑ π : Equiv.Perm (Fin 4), maxcyc π) = 67 := by rw [sum_by_list]; rfl
  have h5 : (∑ π : Equiv.Perm (Fin 5), maxcyc π) = 411 := by rw [sum_by_list]; rfl
  rw [h1, h2, h3, h4, h5]
  norm_num [Nat.factorial]
