import OMAStatements.S_mo_294648

open OMA.S_mo_294648

def mo294648Dim (a : L) : ℕ :=
  match a.card with
  | 2 => if a = ({0, 1} : L) then 0 else 1
  | 3 => 2
  | 4 => 4
  | _ => 0

set_option maxHeartbeats 1000000 in
lemma mo294648Mono : Monotone mo294648Dim := by
  change ∀ a b : L, a ≤ b → mo294648Dim a ≤ mo294648Dim b
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma mo294648Super : ∀ a b : L,
    mo294648Dim a + mo294648Dim b ≤
      mo294648Dim (a ⊔ b) + mo294648Dim (a ⊓ b) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_294648.main := by
  intro K hK
  refine ⟨mo294648Dim, mo294648Mono, mo294648Super, ?_⟩
  intro E hE hModule
  rintro ⟨V, hfin, hrank, hinf⟩
  letI : ∀ a : L, FiniteDimensional K (V a) := hfin
  have hvle {a b : L} (h : a ≤ b) : V a ≤ V b := by
    exact inf_eq_left.mp ((hinf a b).symm.trans (congrArg V (inf_eq_left.mpr h)))
  have hsum (a b : L) :
      Module.finrank K (V a ⊔ V b : Submodule K E) =
        mo294648Dim a + mo294648Dim b - mo294648Dim (a ⊓ b) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (V a) (V b)
    rw [← hinf, hrank, hrank, hrank] at h
    omega
  have hSpan {a b c : L} (ha : a ≤ c) (hb : b ≤ c)
      (hd : mo294648Dim c ≤ mo294648Dim a + mo294648Dim b -
        mo294648Dim (a ⊓ b)) : V a ⊔ V b = V c := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le (hvle ha) (hvle hb))
    rw [hsum, hrank]
    exact hd
  have habd : V ({0, 3} : L) ⊔ V ({1, 3} : L) = V ({0, 1, 3} : L) :=
    hSpan (by decide) (by decide) (by decide)
  have habc : V ({0, 2} : L) ⊔ V ({1, 2} : L) = V ({0, 1, 2} : L) :=
    hSpan (by decide) (by decide) (by decide)
  have hbound :
      V ({0, 1, 3} : L) ⊔ V ({0, 1, 2} : L) ≤
        V ({0, 2, 3} : L) ⊔ V ({1, 2, 3} : L) := by
    rw [← habd, ← habc]
    exact sup_le
      (sup_le (le_sup_of_le_left (hvle (by decide)))
        (le_sup_of_le_right (hvle (by decide))))
      (sup_le (le_sup_of_le_left (hvle (by decide)))
        (le_sup_of_le_right (hvle (by decide))))
  have h := Submodule.finrank_mono hbound
  rw [hsum, hsum] at h
  exact (by decide : ¬ (mo294648Dim ({0, 1, 3} : L) + mo294648Dim ({0, 1, 2} : L) -
      mo294648Dim (({0, 1, 3} : L) ⊓ {0, 1, 2}) ≤
    mo294648Dim ({0, 2, 3} : L) + mo294648Dim ({1, 2, 3} : L) -
      mo294648Dim (({0, 2, 3} : L) ⊓ {1, 2, 3}))) h
