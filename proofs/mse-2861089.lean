import OMAStatements.S_mse_2861089
import Mathlib

-- Erdos-Szekeres induction on a + b: pick v in s and split the other vertices by the colour
-- of their edge to v. Pascal's rule C(a+b, a) = C(a+b-1, a-1) + C(a+b-1, a) shows one side is
-- large enough for the induction hypothesis, and v extends the clique found there. The second
-- part is the case a = b = n, since C(2n, n) <= 2^(2n) = 4^n.

namespace OMA.P_mse_2861089

open OMA.S_mse_2861089

theorem ramsey {V : Type} [DecidableEq V] (colour : V → V → Bool)
    (hsym : ∀ x y, colour x y = colour y x) :
    ∀ N : ℕ, ∀ a b : ℕ, a + b = N → ∀ s : Finset V, (a + b).choose a ≤ s.card →
      (∃ t ⊆ s, a + 1 ≤ t.card ∧ monochromatic colour true t) ∨
      (∃ t ⊆ s, b + 1 ≤ t.card ∧ monochromatic colour false t) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a b hN s hs
    have hpos : 0 < s.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) hs
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · left
      refine ⟨{v}, by simpa using hv, by simp, ?_⟩
      intro x hx y hy hxy
      simp at hx hy; subst hx; subst hy; exact absurd rfl hxy
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · right
      refine ⟨{v}, by simpa using hv, by simp, ?_⟩
      intro x hx y hy hxy
      simp at hx hy; subst hx; subst hy; exact absurd rfl hxy
    set R := (s.erase v).filter (fun w => colour v w = true) with hR
    set B := (s.erase v).filter (fun w => ¬ colour v w = true) with hB
    have hRB : R.card + B.card = s.card - 1 := by
      rw [hR, hB, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
    have hpascal : (a + b).choose a = (a - 1 + b).choose (a - 1) + (a - 1 + b).choose a := by
      have key := Nat.choose_succ_succ (a - 1 + b) (a - 1)
      have e1 : a - 1 + b + 1 = a + b := by omega
      have e2 : a - 1 + 1 = a := by omega
      simp only [Nat.succ_eq_add_one] at key
      rw [e1, e2] at key
      exact key
    have h3 : a - 1 + b = a + (b - 1) := by omega
    by_cases hRc : (a - 1 + b).choose (a - 1) ≤ R.card
    · rcases ih (a - 1 + b) (by omega) (a - 1) b rfl R hRc with ⟨t, htR, htc, htm⟩ | ⟨t, htR, htc, htm⟩
      · left
        have hvt : v ∉ t := by
          intro h; have := htR h; simp [hR] at this
        refine ⟨insert v t, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with hxv | hx
          · rw [hxv]; exact hv
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (htR hx))
        · rw [Finset.card_insert_of_notMem hvt]; omega
        · intro x hx y hy hxy
          have hcol : ∀ w ∈ t, colour v w = true := fun w hw => (Finset.mem_filter.mp (htR hw)).2
          rcases Finset.mem_insert.mp hx with hxv | hx' <;>
            rcases Finset.mem_insert.mp hy with hyv | hy'
          · exact absurd (hxv.trans hyv.symm) hxy
          · rw [hxv]; exact hcol y hy'
          · rw [hyv, hsym]; exact hcol x hx'
          · exact htm x hx' y hy' hxy
      · right
        exact ⟨t, fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (htR hx)), htc, htm⟩
    · have hBc : (a + (b - 1)).choose a ≤ B.card := by rw [← h3]; omega
      rcases ih (a + (b - 1)) (by omega) a (b - 1) rfl B hBc with ⟨t, htB, htc, htm⟩ | ⟨t, htB, htc, htm⟩
      · left
        exact ⟨t, fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (htB hx)), htc, htm⟩
      · right
        have hvt : v ∉ t := by
          intro h; have := htB h; simp [hB] at this
        refine ⟨insert v t, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with hxv | hx
          · rw [hxv]; exact hv
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (htB hx))
        · rw [Finset.card_insert_of_notMem hvt]; omega
        · intro x hx y hy hxy
          have hcol : ∀ w ∈ t, colour v w = false := fun w hw => by
            have := (Finset.mem_filter.mp (htB hw)).2
            simpa using this
          rcases Finset.mem_insert.mp hx with hxv | hx' <;>
            rcases Finset.mem_insert.mp hy with hyv | hy'
          · exact absurd (hxv.trans hyv.symm) hxy
          · rw [hxv]; exact hcol y hy'
          · rw [hyv, hsym]; exact hcol x hx'
          · exact htm x hx' y hy' hxy

end OMA.P_mse_2861089

theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V _ colour hsym
  have h1 := fun a b => OMA.P_mse_2861089.ramsey colour hsym (a + b) a b rfl
  refine ⟨h1, ?_⟩
  intro n s hs
  have hc : (n + n).choose n ≤ s.card := by
    have : (n + n).choose n ≤ 2 ^ (n + n) := Nat.choose_le_two_pow _ _
    have e : 2 ^ (n + n) = 4 ^ n := by rw [← two_mul, pow_mul]; norm_num
    omega
  rcases h1 n n s hc with ⟨t, hts, htc, htm⟩ | ⟨t, hts, htc, htm⟩
  · exact ⟨true, t, hts, htc, htm⟩
  · exact ⟨false, t, hts, htc, htm⟩
