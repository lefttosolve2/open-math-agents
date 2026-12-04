import OMAStatements.S_mo_21355
import Mathlib

open Polynomial OMA.S_mo_21355

private lemma boundedLine (p : (ℤ[X])[X]) : p ∈ lineRing ↔ ∃ M : ℝ, ∀ x : ℝ, |((p.coeff 0).map (Int.castRingHom ℝ)).eval x| ≤ M := by
  change (∃ z : ℤ, C z = p.coeff 0) ↔ _
  constructor
  · rintro ⟨z,h⟩
    exact ⟨|(z : ℝ)|, by simp [← h]⟩
  · rintro ⟨M,h⟩
    let q := p.coeff 0
    have hd : q.natDegree = 0 := by
      by_contra hn
      have hd' : (q.map (Int.castRingHom ℝ)).natDegree ≠ 0 := by simpa [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int] using hn
      have hpos : 0 < (q.map (Int.castRingHom ℝ)).degree := by
        rw [degree_eq_natDegree (fun he => hd' (by simp [he]))]
        exact_mod_cast Nat.pos_of_ne_zero hd'
      have hz : Filter.Tendsto (fun x : ℝ => ‖x‖) Filter.atTop Filter.atTop := Filter.tendsto_atTop_mono (fun x => le_abs_self x) Filter.tendsto_id
      have ht := (q.map (Int.castRingHom ℝ)).tendsto_norm_atTop hpos hz |> id
      obtain ⟨x,hx⟩ := (ht.eventually (Filter.eventually_gt_atTop M)).exists
      exact (not_lt_of_ge (h x)) (by simpa [Real.norm_eq_abs] using hx)
    exact ⟨q.coeff 0, (eq_C_of_natDegree_eq_zero hd).symm⟩

private lemma noGen : ¬ ∃ t : Finset ((ℤ[X])[X]), Subring.closure (t : Set ((ℤ[X])[X])) = lineRing := by
  classical
  rintro ⟨t,ht⟩
  let N := t.sup (fun p => (p.coeff 1).natDegree)
  let S : Subring ((ℤ[X])[X]) := {
    carrier := {p | p ∈ lineRing ∧ (p.coeff 1).natDegree ≤ N}
    one_mem' := ⟨lineRing.one_mem, by change ((1 : (ℤ[X])[X]).coeff 1).natDegree ≤ N; rw [coeff_one]; norm_num⟩
    zero_mem' := ⟨lineRing.zero_mem, by change ((0 : (ℤ[X])[X]).coeff 1).natDegree ≤ N; simp⟩
    neg_mem' := by rintro a ⟨ha,ha'⟩; exact ⟨lineRing.neg_mem ha, by simpa using ha'⟩
    add_mem' := by rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩; exact ⟨lineRing.add_mem ha hb, by simpa using (natDegree_add_le_of_degree_le ha' hb')⟩
    mul_mem' := by
      rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
      obtain ⟨i,hi⟩ := (show ∃ i : ℤ, C i = a.coeff 0 from ha)
      obtain ⟨j,hj⟩ := (show ∃ j : ℤ, C j = b.coeff 0 from hb)
      refine ⟨lineRing.mul_mem ha hb, ?_⟩
      rw [mul_coeff_one, ← hi, ← hj]
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hb') ((natDegree_mul_C_le _ _).trans ha') }
  have hs : lineRing ≤ S := ht ▸ Subring.closure_le.mpr (fun p hp => show p ∈ lineRing ∧ _ from ⟨ht ▸ Subring.subset_closure hp, Finset.le_sup (f := fun p : (ℤ[X])[X] => (p.coeff 1).natDegree) hp⟩)
  let v : (ℤ[X])[X] := monomial 1 (X^(N+1))
  have hv : v ∈ lineRing := by change ∃ z : ℤ, C z = v.coeff 0; exact ⟨0, by simp [v, coeff_monomial]⟩
  have hbad := (show v ∈ lineRing ∧ (v.coeff 1).natDegree ≤ N from hs hv).2
  simp [v, coeff_monomial] at hbad

theorem OMA.solution : type_of% @OMA.S_mo_21355.main := ⟨boundedLine, noGen⟩
