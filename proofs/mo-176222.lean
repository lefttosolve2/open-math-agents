import OMAStatements.S_mo_176222

namespace OMA.P_mo_176222

open OMA.S_mo_176222

theorem solution : type_of% @OMA.S_mo_176222.main := by
  have hle : ∀ {n : ℕ} (f : Fin n → Fin n), StrictMono f → ∀ i : Fin n, i ≤ f i := by
    intro n f hf
    have aux : ∀ k (hk : k < n), k ≤ (f ⟨k, hk⟩).val := by
      intro k
      induction k with
      | zero => intro hk; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hk' : k < n := Nat.lt_of_succ_lt hk
        have hlt : (f ⟨k, hk'⟩).val < (f ⟨k + 1, hk⟩).val :=
          hf (show (⟨k, hk'⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
        have hih := ih hk'
        omega
    intro i
    exact aux i.val i.isLt
  have hrow : ∀ n, rowCount n = 1 := by
    intro n
    unfold rowCount
    classical
    haveI : Unique {f : Fin n → Fin n // StrictMono f} :=
      { default := ⟨id, strictMono_id⟩
        uniq := fun ⟨f, hf⟩ => by
          ext i
          apply le_antisymm
          · let g : Fin n → Fin n := fun j => Fin.rev (f (Fin.rev j))
            have hg : StrictMono g := fun a b hab => by
              exact Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab))
            have h1 : i.rev ≤ g i.rev := hle g hg i.rev
            dsimp [g] at h1
            rw [Fin.rev_rev] at h1
            exact Fin.rev_le_rev.mp h1
          · exact hle f hf i }
    exact Fintype.card_unique
  refine ⟨hrow, ?_⟩
  intro q hq
  simp_rw [hrow, Nat.cast_one, one_mul]
  rw [tsum_geometric_of_norm_lt_one hq, one_div]


end OMA.P_mo_176222

theorem OMA.solution : type_of% @OMA.S_mo_176222.main :=
  OMA.P_mo_176222.solution
