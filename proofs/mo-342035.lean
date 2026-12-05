import OMAStatements.S_mo_342035

open OMA.S_mo_342035

namespace OMA.P_mo_342035

lemma exists_gen (G : Type*) [Group G] [Finite G] : ∀ k : ℕ, ∃ S : Finset G,
    2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set G)) ∧
    (Subgroup.closure (S : Set G) = ⊤ ∨ S.card = k) := by
  classical
  intro k
  induction k with
  | zero => exact ⟨∅, by simp, Or.inr rfl⟩
  | succ k ih =>
    obtain ⟨S, hS, h | h⟩ := ih
    · exact ⟨S, hS, Or.inl h⟩
    · by_cases htop : Subgroup.closure (S : Set G) = ⊤
      · exact ⟨S, hS, Or.inl htop⟩
      · obtain ⟨g, hg⟩ : ∃ g, g ∉ Subgroup.closure (S : Set G) := by
          by_contra hcon
          push_neg at hcon
          exact htop (eq_top_iff.2 fun x _ => hcon x)
        have hgS : g ∉ S := fun hgS => hg (Subgroup.subset_closure hgS)
        refine ⟨insert g S, ?_, Or.inr (by rw [Finset.card_insert_of_notMem hgS, h])⟩
        rw [Finset.card_insert_of_notMem hgS, pow_succ]
        have hle : Subgroup.closure (S : Set G) ≤
            Subgroup.closure ((insert g S : Finset G) : Set G) :=
          Subgroup.closure_mono (by simp)
        obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hle
        have hpos : 0 < Nat.card (Subgroup.closure ((insert g S : Finset G) : Set G)) :=
          Nat.card_pos
        have hm1 : m ≠ 1 := by
          rintro rfl
          have heq : Subgroup.closure (S : Set G) =
              Subgroup.closure ((insert g S : Finset G) : Set G) :=
            Subgroup.eq_of_le_of_card_ge hle (by rw [hm]; simp)
          apply hg
          rw [heq]
          exact Subgroup.subset_closure (by simp)
        have hm0 : m ≠ 0 := by
          rintro rfl
          rw [hm] at hpos
          simp at hpos
        have h2 : 2 ≤ m := by omega
        calc 2 ^ S.card * 2 ≤ Nat.card (Subgroup.closure (S : Set G)) * m :=
              Nat.mul_le_mul hS h2
          _ = _ := hm.symm

end OMA.P_mo_342035

theorem OMA.solution : type_of% @OMA.S_mo_342035.main := by
  intro G _ _ H _ _
  obtain ⟨S, hS, h⟩ := OMA.P_mo_342035.exists_gen G (Nat.log 2 (Nat.card G) + 1)
  have hcard : Nat.card (Subgroup.closure (S : Set G)) ≤ Nat.card G :=
    Subgroup.card_le_card_group _
  have hSle : S.card ≤ Nat.log 2 (Nat.card G) :=
    Nat.le_log_of_pow_le (by norm_num) (hS.trans hcard)
  have htop : Subgroup.closure (S : Set G) = ⊤ := by
    rcases h with h | h
    · exact h
    · omega
  refine ⟨S, hSle, fun f => ⟨fun hf => ⟨?_, fun x s _ => hf x s⟩, ?_⟩⟩
  · have := hf 1 1
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  · rintro ⟨h1, hs⟩ x y
    let T : Subgroup G :=
      { carrier := {y | ∀ x, f (x * y) = f x * f y}
        mul_mem' := by
          intro a b ha hb x
          rw [← mul_assoc, hb (x * a), ha x, hb a, mul_assoc]
        one_mem' := by
          intro x
          simp [h1]
        inv_mem' := by
          intro a ha x
          have e1 := ha (x * a⁻¹)
          have e2 := ha a⁻¹
          rw [inv_mul_cancel_right] at e1
          rw [inv_mul_cancel, h1] at e2
          rw [eq_inv_of_mul_eq_one_left e2.symm]
          exact eq_mul_inv_of_mul_eq e1.symm }
    have hT : Subgroup.closure (S : Set G) ≤ T :=
      (Subgroup.closure_le T).2 (fun s hs' x => hs x s hs')
    have hy : y ∈ T := hT (htop ▸ Subgroup.mem_top y)
    exact hy x
