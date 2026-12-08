import OMAStatements.S_mo_194606

namespace OMA.S_mo_194606.Proof

private lemma nth_prime_12 : Nat.nth Nat.Prime 12 = 41 := by
  have hcount : Nat.count Nat.Prime 41 = 12 := by decide
  rw [← hcount]
  exact Nat.nth_count (by decide : Nat.Prime 41)

private lemma primorial_41_gt : 13 ^ 13 < primorial 41 := by
  have hset : (Finset.range 42).filter Nat.Prime =
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} := by decide
  unfold primorial
  rw [hset]
  norm_num

end OMA.S_mo_194606.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194606.main) := by
  intro hmain
  have h13 := hmain 13 (by norm_num)
  simp only [show 13 - 1 = 12 by rfl, OMA.S_mo_194606.Proof.nth_prime_12] at h13
  exact not_le_of_gt OMA.S_mo_194606.Proof.primorial_41_gt h13
