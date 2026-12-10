import OMAStatements.S_mo_169010

open OMA.S_mo_169010

namespace OMA.P_mo_169010

lemma payoff_eq {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ) (b : A) :
    payoff p b = p b := by
  unfold payoff
  simp

lemma ind_policy {A : Type} [Fintype A] [DecidableEq A] (b : A) :
    IsPolicy (fun a : A => if a = b then (1 : ℝ) else 0) := by
  refine ⟨fun a => ?_, ?_⟩
  · show (0:ℝ) ≤ if a = b then 1 else 0
    split_ifs <;> norm_num
  · simp

lemma le_one {A : Type} [Fintype A] (p : A → ℝ) (hp : IsPolicy p) (b : A) : p b ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun a _ => hp.1 a) (Finset.mem_univ b)

end OMA.P_mo_169010

theorem OMA.solution : type_of% @OMA.S_mo_169010.main := by
  intro A _ _ hcard
  refine ⟨fun b => ⟨fun a => if a = b then (1 : ℝ) else 0, OMA.P_mo_169010.ind_policy b, ?_, ?_⟩, ?_⟩
  · rw [OMA.P_mo_169010.payoff_eq]; simp
  · intro p hp
    rw [OMA.P_mo_169010.payoff_eq, OMA.P_mo_169010.payoff_eq]
    simpa using OMA.P_mo_169010.le_one p hp b
  · rintro ⟨p, hp, hall⟩
    have h1 : ∀ b, (1 : ℝ) ≤ p b := by
      intro b
      have := hall b _ (OMA.P_mo_169010.ind_policy b)
      rw [OMA.P_mo_169010.payoff_eq, OMA.P_mo_169010.payoff_eq] at this
      simpa using this
    have hs : ∑ a : A, (1 : ℝ) ≤ ∑ a, p a := Finset.sum_le_sum (fun a _ => h1 a)
    rw [hp.2] at hs
    simp at hs
    have : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hcard
    linarith
