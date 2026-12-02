import OMAStatements.S_mo_268216
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_268216.main := by
  intro r s hr hs
  let label : Fin s × Fin r ≃ Fin (r * s) := (Equiv.prodComm _ _).trans finProdFinEquiv
  have hlab : ∀ u : Fin s × Fin r, (label u).val % s = u.1.val := by
    intro u
    simp only [label, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      finProdFinEquiv_apply_val]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.1.2]
  let G : SimpleGraph (Fin s × Fin r) :=
    { Adj := fun u v => u.1 ≠ v.1
      symm := ⟨fun u v h => Ne.symm h⟩
      loopless := ⟨fun u h => h rfl⟩ }
  have hadj : ∀ u v, G.Adj u v ↔ (label u).val % s ≠ (label v).val % s := by
    intro u v
    rw [hlab, hlab]
    exact ⟨fun h e => h (Fin.ext e), fun h e => h (congrArg Fin.val e)⟩
  refine ⟨G, label, hadj, ?_, ?_⟩
  · -- upper bound: block matrix
    refine ⟨fun u v => if u.1 = v.1 then 1 else 0, ?_, ?_, ?_⟩
    · intro u v
      by_cases h : u.1 = v.1
      · simp [h]
      · have h' : ¬ v.1 = u.1 := fun e => h e.symm
        simp [h, h']
    · intro u v h
      have : u.1 = v.1 := by
        by_contra hne
        exact h hne
      simp [this]
    · intro x
      have key : (∑ u, x u * ∑ v, (if u.1 = v.1 then (1:ℝ) else 0) * x v)
          = ∑ i : Fin s, (∑ j : Fin r, x (i, j)) ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        have inner : ∀ j : Fin r, (∑ v : Fin s × Fin r,
            (if (i, j).1 = v.1 then (1:ℝ) else 0) * x v) = ∑ j' : Fin r, x (i, j') := by
          intro j
          rw [Fintype.sum_prod_type]
          simp
        simp_rw [inner]
        rw [sq, Finset.sum_mul]
      rw [key, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r)))
        (f := fun j => x (i, j))
      simpa using this
  · -- lower bound: indicator of one part
    rintro t ⟨M, _, hM1, hMt⟩
    let i0 : Fin s := ⟨0, hs⟩
    let x : Fin s × Fin r → ℝ := fun u => if u.1 = i0 then 1 else 0
    have h := hMt x
    have hR : (∑ u, (x u) ^ 2) = (r : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp [x]
    have hL : (∑ u, x u * ∑ v, M u v * x v) = (r : ℝ) * r := by
      have e : ∀ u v, x u * (M u v * x v) = x u * x v := by
        intro u v
        by_cases hu : u.1 = i0
        · by_cases hv : v.1 = i0
          · have : ¬ G.Adj u v := by
              intro hh
              exact hh (hu.trans hv.symm)
            simp [x, hu, hv, hM1 u v this]
          · simp [x, hv]
        · simp [x, hu]
      simp_rw [Finset.mul_sum, e, ← Finset.mul_sum, ← Finset.sum_mul]
      have hsq : ∀ u, x u = x u ^ 2 := by
        intro u
        by_cases hu : u.1 = i0
        · simp [x, hu]
        · simp [x, hu]
      have : (∑ u, x u) = r := by
        rw [Finset.sum_congr rfl (fun u _ => hsq u), hR]
      rw [this]
    rw [hL, hR] at h
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    nlinarith
