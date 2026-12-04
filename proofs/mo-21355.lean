import OMAStatements.S_mo_21355

namespace OMA.X_mo_21355

open Polynomial Filter OMA.S_mo_21355

private theorem mem_iff (p : Polynomial (Polynomial ℤ)) :
    p ∈ lineRing ↔ ∃ c : ℤ, C c = p.coeff 0 := Iff.rfl

private theorem bounded_iff (p : Polynomial (Polynomial ℤ)) :
    p ∈ lineRing ↔
      ∃ M : ℝ, ∀ x : ℝ, |((p.coeff 0).map (Int.castRingHom ℝ)).eval x| ≤ M := by
  rw [mem_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨|(c : ℝ)|, fun x => ?_⟩
    simp [← hc]
  · rintro ⟨M, hM⟩
    have hdegree : (p.coeff 0).degree ≤ 0 := by
      by_contra! h
      have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
      have hdeg : 0 < ((p.coeff 0).map (Int.castRingHom ℝ)).degree := by
        rwa [degree_map_eq_of_injective hinj]
      have htop : Tendsto (fun x : ℝ => ‖x‖) atTop atTop :=
        tendsto_atTop_mono (fun x => le_abs_self x) tendsto_id
      have he := ((p.coeff 0).map (Int.castRingHom ℝ)).tendsto_norm_atTop hdeg htop
      obtain ⟨x, hx⟩ := (tendsto_atTop.mp he (M+1)).exists
      have hh := hM x
      rw [Real.norm_eq_abs] at hx
      linarith
    exact ⟨_, (eq_C_of_degree_le_zero hdegree).symm⟩

private theorem mul_first (p q : Polynomial (Polynomial ℤ)) :
    (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul]
  have he : Finset.HasAntidiagonal.antidiagonal 1 = {(0,1),(1,0)} := by decide
  rw [he]
  simp

private theorem not_finitely_generated :
    ¬ ∃ t : Finset (Polynomial (Polynomial ℤ)),
      Subring.closure (t : Set (Polynomial (Polynomial ℤ))) = lineRing := by
  classical
  rintro ⟨t, ht⟩
  let d := t.sup (fun p => (p.coeff 1).natDegree) + 1
  have vanish (p : Polynomial (Polynomial ℤ))
      (hp : p ∈ Subring.closure (t : Set (Polynomial (Polynomial ℤ)))) :
      (p.coeff 1).coeff d = 0 := by
    induction hp using Subring.closure_induction with
    | mem f hf =>
      have hh : (f.coeff 1).natDegree ≤ t.sup (fun p => (p.coeff 1).natDegree) :=
        Finset.le_sup (f := fun p => (p.coeff 1).natDegree) hf
      exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hh)
    | zero => simp
    | one => simp [coeff_one]
    | add p q _ _ ihp ihq => simp [ihp, ihq]
    | neg p _ ih => simp [ih]
    | mul p q hp hq ihp ihq =>
      obtain ⟨a, ha⟩ := (mem_iff p).mp (ht ▸ hp)
      obtain ⟨b, hb⟩ := (mem_iff q).mp (ht ▸ hq)
      rw [mul_first, ← ha, ← hb, coeff_add, coeff_C_mul, coeff_mul_C, ihp, ihq]
      simp
  let f : Polynomial (Polynomial ℤ) := monomial 1 (X^d)
  have hf : f ∈ lineRing := (mem_iff f).mpr ⟨0, by simp [f]⟩
  have h := vanish f (ht.symm ▸ hf)
  simp [f] at h

end OMA.X_mo_21355

theorem OMA.solution : type_of% @OMA.S_mo_21355.main := by
  exact ⟨OMA.X_mo_21355.bounded_iff, OMA.X_mo_21355.not_finitely_generated⟩
