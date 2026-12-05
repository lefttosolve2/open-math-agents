import OMAStatements.S_mo_419675

namespace OMA.P_mo_419675

open OMA.S_mo_419675

private lemma inc_eq_sub_of_avoid (k : Fin 3) :
    ∃ φ : Fin 3 → ℤ, ∀ a b : Fin 3, a ≠ k → b ≠ k → inc a b = φ b - φ a := by
  fin_cases k
  · refine ⟨fun x => if x = 1 then 0 else 1, fun a b ha hb => ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [inc]
  · refine ⟨fun x => if x = 2 then 0 else 1, fun a b ha hb => ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [inc]
  · refine ⟨fun x => if x = 0 then 0 else 1, fun a b ha hb => ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [inc]

theorem solution : type_of% @OMA.S_mo_419675.main := by
  intro D V F _ _ _ flip rot vertex face c outer _ _ hrot_v _ hc_flip houter hother
  classical
  -- Total sum over all darts equals sum over all faces = outer face sum ≠ 0
  have htot_ne : (∑ d : D, inc (c d) (c (rot (flip d)))) ≠ 0 := by
    have hpart : (∑ d : D, inc (c d) (c (rot (flip d)))) =
        ∑ f : F, ∑ d : D, if face d = f then inc (c d) (c (rot (flip d))) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single (face d)]
      · simp
      · intro f _ hf; simp [Ne.symm hf]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hpart, Finset.sum_eq_single outer]
    · exact houter
    · intro f _ hf; exact hother f hf
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Reindex by flip: since c (flip d) = c d, ∑ d, inc (c d) (c (rot d)) ≠ 0
  have hrot_ne : (∑ d : D, inc (c d) (c (rot d))) ≠ 0 := by
    have heq : (∑ d : D, inc (c d) (c (rot (flip d)))) =
        ∑ d : D, inc (c d) (c (rot d)) := by
      have h1 : ∀ d : D, inc (c d) (c (rot (flip d))) = inc (c (flip d)) (c (rot (flip d))) :=
        fun d => by rw [hc_flip d]
      simp_rw [h1]
      exact Equiv.sum_comp flip (fun d => inc (c d) (c (rot d)))
    rwa [← heq]
  -- Group by vertex v = vertex d
  let vs : Finset V := Finset.univ.image vertex
  have hgroup : (∑ d : D, inc (c d) (c (rot d))) =
      ∑ v ∈ vs, ∑ d ∈ Finset.univ.filter (fun d => vertex d = v), inc (c d) (c (rot d)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun d _ => Finset.mem_image_of_mem vertex (Finset.mem_univ d))]
  rw [hgroup] at hrot_ne
  obtain ⟨v, _, hv_ne⟩ : ∃ v ∈ vs,
      (∑ d ∈ Finset.univ.filter (fun d => vertex d = v), inc (c d) (c (rot d))) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrot_ne (Finset.sum_eq_zero hall)
  refine ⟨v, fun k => ?_⟩
  by_contra hmiss
  push Not at hmiss
  obtain ⟨φ, hφ⟩ := inc_eq_sub_of_avoid k
  let S : Finset D := Finset.univ.filter (fun d => vertex d = v)
  have hS_rot : ∀ d ∈ S, rot d ∈ S := by
    intro d hd
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [hrot_v d, hd]
  have hsum_zero : (∑ d ∈ S, inc (c d) (c (rot d))) = 0 := by
    have hrew : (∑ d ∈ S, inc (c d) (c (rot d))) =
        ∑ d ∈ S, (φ (c (rot d)) - φ (c d)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hv1 : vertex d = v := (Finset.mem_filter.mp hd).2
      have hv2 : vertex (rot d) = v := by rw [hrot_v d, hv1]
      exact hφ (c d) (c (rot d)) (hmiss d hv1) (hmiss (rot d) hv2)
    rw [hrew, Finset.sum_sub_distrib]
    have hbij : (∑ d ∈ S, φ (c (rot d))) = ∑ d ∈ S, φ (c d) := by
      refine Finset.sum_bij (fun d _ => rot d) hS_rot (fun a _ b _ h => rot.injective h)
        (fun d hd => ⟨rot.symm d, ?_, rot.apply_symm_apply d⟩) (fun _ _ => rfl)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      have h1 := hrot_v (rot.symm d)
      rw [rot.apply_symm_apply] at h1
      exact h1.symm.trans hd
    rw [hbij, sub_self]
  exact hv_ne hsum_zero

end OMA.P_mo_419675

theorem OMA.solution : type_of% @OMA.S_mo_419675.main :=
  OMA.P_mo_419675.solution
