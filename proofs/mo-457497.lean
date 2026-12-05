import OMAStatements.S_mo_457497

/-!
# Binary codes of length two (proof of OMA.S_mo_457497.main)
-/

namespace OMA.Proof_mo_457497

open OMA.S_mo_457497

private def parityXor (u : Fin 2 → Bool) : Bool :=
  Bool.xor (u 0) (u 1)

private lemma distance_eq_ite (u v : Fin 2 → Bool) :
    distance u v = (if u 0 ≠ v 0 then 1 else 0) + (if u 1 ≠ v 1 then 1 else 0) := by
  rw [distance, Finset.card_filter, Fin.sum_univ_two]

private lemma parityXor_ne_of_distance_eq_one {u v : Fin 2 → Bool}
    (hd : distance u v = 1) : parityXor u ≠ parityXor v := by
  rw [distance_eq_ite] at hd
  dsimp [parityXor]
  cases hu0 : u 0 <;> cases hu1 : u 1 <;> cases hv0 : v 0 <;> cases hv1 : v 1 <;>
    simp_all

lemma main_proof : type_of% @OMA.S_mo_457497.main := by
  refine ⟨?_, ?_⟩
  · intro s hs
    have hinj : Set.InjOn parityXor (s : Set (Fin 2 → Bool)) := by
      intro u hu v hv hEq
      by_contra hne
      have hval := hs u hu v hv hne
      have hd1 : distance u v = 1 := by omega
      exact parityXor_ne_of_distance_eq_one hd1 hEq
    calc
      s.card = (s.image parityXor).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card Bool := Finset.card_le_univ _
      _ = 2 := by decide
  · let u₀ : Fin 2 → Bool := fun _ => false
    let u₁ : Fin 2 → Bool := fun i => decide (i = 0)
    have hne : u₀ ≠ u₁ := by
      intro h
      have h0 : u₀ 0 = u₁ 0 := congrFun h 0
      simp [u₀, u₁] at h0
    refine ⟨{u₀, u₁}, ?_, Finset.card_pair hne⟩
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · have hd : distance u₀ u₁ = 1 := by
        rw [distance_eq_ite]
        simp [u₀, u₁]
      omega
    · have hd : distance u₁ u₀ = 1 := by
        rw [distance_eq_ite]
        simp [u₀, u₁]
      omega
    · exact (huv rfl).elim

end OMA.Proof_mo_457497

theorem OMA.solution : type_of% @OMA.S_mo_457497.main :=
  OMA.Proof_mo_457497.main_proof
