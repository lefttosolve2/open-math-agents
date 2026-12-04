import OMAStatements.S_mo_60829

namespace OMA.P_mo_60829

open OMA.S_mo_60829
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_60829.main := by
  intro V _ _ E
  constructor
  · -- Prove by strong induction on s.card!
    suffices h : ∀ k : ℕ, ∀ s : Finset (V × V), s.card = k → s ⊆ E → ∀ v : V,
        Finite (Trail E s v) ∧
          (if ∀ w, (v, w) ∉ E then Nat.card (Trail E s v) = 1
           else Nat.card (Trail E s v) =
            ∑ w : Outgoing s v, Nat.card (Trail E (s.erase (v, w.val)) w.val)) by
      intro s hs v
      exact h s.card s rfl hs v
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro s hcard hs v
      by_cases hsink : ∀ w, (v, w) ∉ E
      · -- At a sink, only Trail.stop hsink exists (since s ⊆ E means no outgoing edge in s)!
        have huniq : Unique (Trail E s v) :=
          { default := Trail.stop hsink
            uniq := fun t => by
              cases t with
              | stop h => rfl
              | step w hw _ => exact (hsink w (hs hw)).elim }
        refine ⟨Finite.of_subsingleton, ?_⟩
        rw [if_pos hsink]
        let _ : Unique (Trail E s v) := huniq
        exact Nat.card_unique
      · -- Not a sink: Trail E s v ≃ Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val!
        let e : Trail E s v ≃ Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val :=
          { toFun := fun t =>
              match t with
              | Trail.stop h => (hsink h).elim
              | Trail.step w hw rest => ⟨⟨w, hw⟩, rest⟩
            invFun := fun ⟨⟨w, hw⟩, rest⟩ => Trail.step w hw rest
            left_inv := fun t => by
              cases t with
              | stop h => exact (hsink h).elim
              | step w hw rest => rfl
            right_inv := fun ⟨⟨w, hw⟩, rest⟩ => rfl }
        have hfiber_fin : ∀ w : Outgoing s v, Finite (Trail E (s.erase (v, w.val)) w.val) := by
          intro w
          have hlt : (s.erase (v, w.val)).card < k := by
            rw [Finset.card_erase_of_mem w.2, hcard]
            have hpos : 0 < s.card := Finset.card_pos.mpr ⟨(v, w.val), w.2⟩
            omega
          exact (ih _ hlt (s.erase (v, w.val)) rfl ((Finset.erase_subset _ _).trans hs) w.val).1
        let _ : ∀ w : Outgoing s v, Fintype (Trail E (s.erase (v, w.val)) w.val) :=
          fun w => Fintype.ofFinite _
        have hfin : Finite (Trail E s v) := Finite.of_equiv _ e.symm
        refine ⟨hfin, ?_⟩
        rw [if_neg hsink, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
        refine Finset.sum_congr rfl fun w _ => (Nat.card_eq_fintype_card).symm
  · rw [Finset.card_powerset]

end OMA.P_mo_60829

theorem OMA.solution : type_of% @OMA.S_mo_60829.main :=
  OMA.P_mo_60829.solution
