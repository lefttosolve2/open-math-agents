import OMAStatements.S_wp_rendezvous_problem

-- Credit: @dogaozden

namespace OMA.AuxRendezvous
open OMA.S_wp_rendezvous_problem

theorem loc_true {n : ℕ} (p : Plan n) : ∀ t, location p true t = !location p false t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [location, ih]
    cases location p false t <;> cases flipAt p t <;> rfl

theorem card_plan (n : ℕ) : (Fintype.card (Plan n) : ℝ) = 2 ^ n := by
  simp [Plan, Fintype.card_fun]

end OMA.AuxRendezvous

open OMA.S_wp_rendezvous_problem OMA.AuxRendezvous in
theorem OMA.solution : type_of% @OMA.S_wp_rendezvous_problem.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    constructor
    · intro h
      have hrel : ∀ t ≤ n, location q true t = !location p false t := by
        intro t ht
        have := h t ht
        cases hA : location p false t <;> cases hB : location q true t <;> simp_all
      funext i
      have h1 := hrel i.val (le_of_lt i.isLt)
      have h2 := hrel (i.val + 1) i.isLt
      simp only [location] at h2
      rw [h1] at h2
      have hp : flipAt p i.val = p i := by simp [flipAt, i.isLt]
      have hq : flipAt q i.val = q i := by simp [flipAt, i.isLt]
      rw [hp, hq] at h2
      cases location p false i.val <;> cases hpi : p i <;> cases hqi : q i <;> simp_all
    · rintro rfl t _
      rw [loc_true]
      cases location p false t <;> simp
  · intro p hp
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Plan n))) (f := p)
    rw [hp, Finset.card_univ, card_plan] at hcs
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    rw [div_le_iff₀ h2]
    linarith
  · refine ⟨fun _ => 1 / (2 : ℝ) ^ n, fun _ => by positivity, ?_, ?_⟩
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_plan]
      field_simp
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_plan]
      field_simp
