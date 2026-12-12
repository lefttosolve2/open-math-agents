import OMAStatements.S_mse_69325
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_69325.main := by
  constructor
  · let g (d : Option (ZMod 5)) (p : OMA.S_mse_69325.Golfer) : ZMod 5 :=
      match d with
      | none => p.1
      | some a => a * p.1 + p.2
    refine ⟨g, ?_, ?_⟩
    · intro d b
      cases d with
      | none =>
        let e : {p : OMA.S_mse_69325.Golfer // g none p = b} ≃ ZMod 5 :=
          { toFun := fun p => p.1.2
            invFun := fun y => ⟨(b, y), rfl⟩
            left_inv := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext h.symm rfl)
            right_inv := fun _ => rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr e, ZMod.card]
      | some a =>
        let e : {p : OMA.S_mse_69325.Golfer // g (some a) p = b} ≃ ZMod 5 :=
          { toFun := fun p => p.1.1
            invFun := fun x => ⟨(x, b - a * x), by change a * x + (b - a * x) = b; ring⟩
            left_inv := fun ⟨⟨x, y⟩, h⟩ => by
              change a * x + y = b at h
              refine Subtype.ext (Prod.ext rfl ?_)
              change b - a * x = y
              rw [← h]
              ring
            right_inv := fun _ => rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr e, ZMod.card]
    · have : Fact (Nat.Prime 5) := ⟨by decide⟩
      intro d e hne p q hd he
      rcases d with _ | a <;> rcases e with _ | b
      · exact absurd rfl hne
      · change p.1 = q.1 at hd
        change b * p.1 + p.2 = b * q.1 + q.2 at he
        rw [hd] at he
        exact Prod.ext hd (add_left_cancel he)
      · change a * p.1 + p.2 = a * q.1 + q.2 at hd
        change p.1 = q.1 at he
        rw [he] at hd
        exact Prod.ext he (add_left_cancel hd)
      · change a * p.1 + p.2 = a * q.1 + q.2 at hd
        change b * p.1 + p.2 = b * q.1 + q.2 at he
        have hmul : (a - b) * (p.1 - q.1) = 0 := by
          calc (a - b) * (p.1 - q.1)
              = (a * p.1 + p.2 - (b * p.1 + p.2)) - (a * q.1 + q.2 - (b * q.1 + q.2)) := by ring
            _ = 0 := by rw [hd, he]; ring
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd (congrArg some (sub_eq_zero.mp h)) hne
        · have hx : p.1 = q.1 := sub_eq_zero.mp h
          rw [hx] at hd
          exact Prod.ext hx (add_left_cancel hd)
  · intro D _ g ⟨hcard, hpair⟩
    let p₀ : OMA.S_mse_69325.Golfer := (0, 0)
    let S (d : D) : Finset OMA.S_mse_69325.Golfer :=
      (Finset.univ.filter fun p => g d p = g d p₀).erase p₀
    have hScard : ∀ d, (S d).card = 4 := fun d => by
      have hp₀ : p₀ ∈ Finset.univ.filter fun p => g d p = g d p₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, rfl⟩
      have h1 : (S d).card = (Finset.univ.filter fun p => g d p = g d p₀).card - 1 :=
        Finset.card_erase_of_mem hp₀
      have h2 := hcard d (g d p₀)
      omega
    have hdisj : ((Finset.univ : Finset D) : Set D).PairwiseDisjoint S := by
      intro d _ e _ hne
      change Disjoint (S d) (S e)
      rw [Finset.disjoint_left]
      intro p hpd hpe
      rw [Finset.mem_erase, Finset.mem_filter] at hpd hpe
      exact hpd.1 (hpair d e hne p p₀ hpd.2.2 hpe.2.2)
    have hsub : Finset.univ.biUnion S ⊆ Finset.univ.erase p₀ := by
      rw [Finset.biUnion_subset]
      intro d _ p hp
      rw [Finset.mem_erase] at hp ⊢
      exact ⟨hp.1, Finset.mem_univ p⟩
    have hle := Finset.card_le_card hsub
    have hsum : Fintype.card D * 4 = ∑ d : D, (S d).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ => by rw [hScard d, Nat.one_mul]
    rw [Finset.card_biUnion hdisj, ← hsum,
      Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ,
      Fintype.card_prod, ZMod.card] at hle
    omega
