import OMAStatements.S_arxiv_2409_04735
import Mathlib

open MulAction in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_04735.main := by
  intro G X _ _ _ _ s n hyp
  have e : stabilizer (stabilizer G s) n ≃ stabilizer G (s + n) :=
    { toFun := fun h => ⟨h.1.1, by
        rw [mem_stabilizer_iff, smul_add]
        have h1 := h.1.2
        have h2 := h.2
        rw [mem_stabilizer_iff] at h1 h2
        rw [h1]
        exact congrArg (s + ·) h2⟩
      invFun := fun g => ⟨⟨g.1, (hyp g.1 g.2).1⟩, (hyp g.1 g.2).2⟩
      left_inv := fun h => rfl
      right_inv := fun g => rfl }
  have hK := Nat.card_congr e
  have h1 := Subgroup.index_mul_card (stabilizer G (s + n))
  have h2 := Subgroup.index_mul_card (stabilizer (stabilizer G s) n)
  rw [index_stabilizer, ← Nat.card_coe_set_eq] at h1 h2
  have hk : 0 < Nat.card (stabilizer G (s + n)) := Nat.card_pos
  have : Nonempty (orbit (stabilizer G s) n) := ⟨⟨n, mem_orbit_self n⟩⟩
  have : Finite (orbit (stabilizer G s) n) :=
    inferInstanceAs (Finite (Set.range fun h : stabilizer G s => h • n))
  have ho : 0 < Nat.card (orbit (stabilizer G s) n) := Nat.card_pos
  rw [← h1, ← h2, hK]
  set O := Nat.card (orbit G (s + n))
  set o := Nat.card (orbit (stabilizer G s) n)
  set k := Nat.card (stabilizer G (s + n))
  have : O * k * o = O * (o * k) := by ring
  rw [this, Nat.mul_div_cancel _ (Nat.mul_pos ho hk)]
