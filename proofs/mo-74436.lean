import OMAStatements.S_mo_74436
import Mathlib
open OMA.S_mo_74436
theorem OMA.solution : type_of% @OMA.S_mo_74436.main := by
  classical
  refine ⟨fun m n L => ⟨fun h => ?_, ?_⟩, fun _ _ => rfl, fun m n k f g hg x => funext fun i => ?_⟩
  · let e (j : Fin n) : E n := fun k => if j = k then 1 else 0
    have c (x : E n) (i) : L x i = ∑ j, x j * L (e j) i := by
      conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ L x]
      simp [Finset.sum_apply, e]
    have v (j : Fin n) : vertex (e j) := fun k => by by_cases h : j = k <;> simp [e, h]
    have row (i : Fin m) : ∃ a : P n, ∀ x, L x i = (a.map x).getD 0 := by
      by_cases he : ∃ j, L (e j) i = 1
      · obtain ⟨j, hj⟩ := he
        refine ⟨some j, fun x => ?_⟩
        rw [c, Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)]
        · simp [hj]
        rcases h _ (v k) i with hh | hh
        · simp [hh]
        have := h (e j + e k) (fun t => by by_cases a : j = t <;> by_cases b : k = t <;> simp [e, a, b] <;> exact hk (b.trans a.symm)) i
        simp [hj, hh] at this
      · exact ⟨none, fun x => by rw [c]; simp [fun j => (h _ (v j) i).resolve_right fun hh => he ⟨j, hh⟩]⟩
    choose a ha using row
    refine ⟨Option.elim' none a, ⟨rfl, fun x => funext fun i => ha i x⟩, fun g hg => funext fun t => ?_⟩
    rcases t with _ | i
    · exact hg.1
    have H := fun x => (congrFun (hg.2 x) i).symm.trans (ha i x)
    simp only [pull, Option.elim'] at H ⊢
    generalize g (some i) = G at H ⊢
    generalize a i = A at H ⊢
    rcases G with _ | j <;> rcases A with _ | l
    · rfl
    · simpa [e] using H (e l)
    · simpa [e] using H (e j)
    · by_contra hn; simpa [e, show j ≠ l by rintro rfl; exact hn rfl] using H (e j)
  · rintro ⟨f, ⟨-, hf⟩, -⟩ x hx i
    rw [hf]
    unfold pull
    rcases f (some i) with _ | j
    · simp
    · exact hx j
  · change ((g (f (some i))).map x).getD 0 = ((f (some i)).map (pull g x)).getD 0
    rcases f (some i) with _ | j
    · simp [hg]
    · rfl
