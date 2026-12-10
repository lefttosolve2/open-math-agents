import OMAStatements.S_mo_181336
import Mathlib

-- Problem: mo-181336
-- Upstream: https://mathoverflow.net/questions/181336
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_181336

open OMA.S_mo_181336

def identGraph (V L : Type) : RotationGraph V L :=
  ⟨id, fun _ => rfl⟩

theorem adjIdent (V L : Type) [Fintype L] [Nonempty L] [DecidableEq V] :
    normalizedAdjacency (identGraph V L) = fun u v => if u = v then 1 else 0 := by
  funext u v
  change (∑ i : L, if u = v then (1 : ℝ) else 0) / Fintype.card L =
    if u = v then 1 else 0
  by_cases h : u = v
  · simp [h, Fintype.card_ne_zero]
  · simp [h]

theorem zigIdent :
    zigZagAdjacency (identGraph (Fin 2) (Fin 2)) (identGraph (Fin 2) (Fin 1)) =
      fun u v => if u = v then 1 else 0 := by
  funext u v
  change (∑ i : Fin 2, if u.1 = v.1 then
    normalizedAdjacency (identGraph (Fin 2) (Fin 1)) u.2 i *
    normalizedAdjacency (identGraph (Fin 2) (Fin 1)) i v.2 else 0) = _
  rw [adjIdent]
  by_cases h : u.1 = v.1
  · simp [h, Prod.ext_iff, Finset.sum_ite_eq', eq_comm]
  · simp [h, Prod.ext_iff]

theorem eigenIdent (V : Type) [Fintype V] [DecidableEq V] (a b : V) (hab : a ≠ b) :
    secondEigenvalue (fun u v : V => if u = v then 1 else 0) = 1 := by
  classical
  have ray (f : V → ℝ) (hf : ∑ v, (f v)^2 = 1) :
      |∑ u, ∑ v, f u * (if u = v then 1 else 0) * f v| = 1 := by
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    simpa only [pow_two, abs_of_nonneg zero_le_one] using congrArg abs hf
  have hs : {r : ℝ | ∃ f : V → ℝ, (∑ v, f v) = 0 ∧
      (∑ v, (f v)^2) = 1 ∧ r = |∑ u, ∑ v, f u *
        (if u = v then 1 else 0) * f v|} = {1} := by
    ext r
    constructor
    · rintro ⟨f, _, hf, rfl⟩
      simpa using ray f hf
    · intro hr
      have hr' : r = 1 := by simpa using hr
      subst r
      let c : ℝ := Real.sqrt 2 / 2
      have hc : c^2 = 1/2 := by
        dsimp [c]
        have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
        nlinarith
      let f : V → ℝ := fun v => if v = a then c else if v = b then -c else 0
      have hsum : ∑ v, f v = 0 := by
        have he : f = fun v => (if v = a then c else 0) + (if v = b then -c else 0) := by
          funext v
          dsimp [f]
          split_ifs <;> simp_all
        rw [he, Finset.sum_add_distrib]
        simp
      have hsq : ∑ v, (f v)^2 = 1 := by
        have he : (fun v => (f v)^2) = fun v => (if v = a then c^2 else 0) +
            (if v = b then c^2 else 0) := by
          funext v
          dsimp [f]
          split_ifs <;> simp_all
        rw [he, Finset.sum_add_distrib]
        simp [hc]
        norm_num
      exact ⟨f, hsum, hsq, (ray f hsq).symm⟩
  unfold secondEigenvalue
  rw [hs, csSup_singleton]

end OMA.Aux_mo_181336

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181336.main) := by
  open OMA.S_mo_181336 OMA.Aux_mo_181336 in
  intro h
  have hh := h (n := 2) (D := 2) (d := 1) (by decide) (by decide) (by decide)
    (identGraph (Fin 2) (Fin 2)) (identGraph (Fin 2) (Fin 1))
  rw [adjIdent, zigIdent, eigenIdent (Fin 2) 0 1 (by decide),
    eigenIdent (Fin 2 × Fin 2) (0, 0) (1, 0) (by decide)] at hh
  exact (lt_irrefl _ hh)
