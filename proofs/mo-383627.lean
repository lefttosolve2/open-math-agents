import OMAStatements.S_mo_383627
import Mathlib

-- Problem: Relation between root subgroups and the root system in unitary groups
-- Upstream: formal-conjectures statements/mo-383627.lean:0 (declaration OMA.S_mo_383627.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_383627

lemma cnt_fin : Fintype.card {u : Fin 4 → Fin 4 // u ≠ 0 ∧ 2 ∣ (Finset.univ.filter fun i => u i ≠ 0).card} = 135 := by
  decide +kernel

lemma char_two (F : Type) [Field F] [Fintype F] (h : Fintype.card F = 4) : CharP F 2 := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  have hdvd : ringChar F ∣ 2 ^ 2 := by
    rw [show (2:ℕ) ^ 2 = 4 by norm_num, ← h, hn]
    exact dvd_pow_self _ (PNat.ne_zero n)
  have h2 : ringChar F = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)
  rw [← h2]; exact ringChar.charP F

lemma cube_eq (F : Type) [Field F] [Fintype F] [DecidableEq F] (h : Fintype.card F = 4) (x : F) :
    x * x ^ 2 = if x ≠ 0 then 1 else 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_pos hx]
    have := FiniteField.pow_card_sub_one_eq_one x hx
    rw [h] at this
    calc x * x ^ 2 = x ^ 3 := by ring
      _ = 1 := this

theorem solution_aux :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 4 →
      Fintype.card {v : Fin 4 → F // v ≠ 0 ∧ ∑ i, v i * v i ^ 2 = 0} = 45 * 3 := by
  intro F _ _ _ h
  have hc := char_two F h
  let e0 : F ≃ Fin 4 := Fintype.equivFinOfCardEq h
  let e : F ≃ Fin 4 := e0.trans (Equiv.swap (e0 0) 0)
  have he0 : ∀ x, e x = 0 ↔ x = 0 := by
    intro x
    have : e 0 = 0 := by simp [e]
    rw [← this, e.apply_eq_iff_eq]
  have key : ∀ v : Fin 4 → F, (v ≠ 0 ∧ ∑ i, v i * v i ^ 2 = 0) ↔
      ((e ∘ v) ≠ 0 ∧ 2 ∣ (Finset.univ.filter fun i => (e ∘ v) i ≠ 0).card) := by
    intro v
    have hfil : (Finset.univ.filter fun i => (e ∘ v) i ≠ 0) = Finset.univ.filter fun i => v i ≠ 0 := by
      ext i; simp [he0]
    have hsum : ∑ i, v i * v i ^ 2 = ((Finset.univ.filter fun i => v i ≠ 0).card : F) := by
      simp_rw [cube_eq F h]
      exact Finset.sum_boole _ _
    have hne : v ≠ 0 ↔ (e ∘ v) ≠ 0 := by
      apply not_congr
      constructor
      · rintro rfl; funext i; simp [he0]
      · intro hv; funext i; have := congrFun hv i; simpa [he0] using this
    rw [hfil, hsum, CharP.cast_eq_zero_iff F 2, hne]
  rw [Fintype.card_congr (Equiv.subtypeEquiv (q := fun u : Fin 4 → Fin 4 => u ≠ 0 ∧ 2 ∣ (Finset.univ.filter fun i => u i ≠ 0).card) (Equiv.arrowCongr (Equiv.refl (Fin 4)) e) (fun v => key v))]
  exact cnt_fin

end OMA.S_mo_383627

theorem OMA.solution : type_of% @OMA.S_mo_383627.main := OMA.S_mo_383627.solution_aux
