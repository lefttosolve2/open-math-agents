import OMAStatements.S_mo_90596

namespace OMA.S_mo_90596

variable {I : Type} [Fintype I] (Ω : Option I → Option I → ℤ) (a : Arr I)

private def fill : Arr (Option I)
  | some i, some j, some k => a i j k
  | some i, some j, none | some i, none, some j | none, some i, some j => u Ω a i j
  | some i, none, none | none, some i, none | none, none, some i => v Ω a i
  | none, none, none => w Ω a

private theorem forced {b : Arr (Option I)} (h : Extends Ω a b) : b = fill Ω a := by
  obtain ⟨⟨⟨s,t⟩, _, hm⟩, ha⟩ := h
  have hu (i j : I) : b (some i) (some j) none = u Ω a i j := by
    have e := hm (some i) (some j)
    rw [Fintype.sum_option] at e
    simp only [ha] at e
    unfold u; omega
  have hu' (i j : I) : b (some i) none (some j) = u Ω a i j :=
    (t _ _ _).trans (hu _ _)
  have hu'' (i j : I) : b none (some i) (some j) = u Ω a i j :=
    (s _ _ _).trans (hu' _ _)
  have hv (i : I) : b (some i) none none = v Ω a i := by
    have e := hm (some i) none
    rw [Fintype.sum_option] at e
    simp only [hu'] at e
    unfold v; omega
  have hv' (i : I) : b none (some i) none = v Ω a i := (s _ _ _).trans (hv _)
  have hv'' (i : I) : b none none (some i) = v Ω a i := (t _ _ _).trans (hv' _)
  have hw : b none none none = w Ω a := by
    have e := hm none none
    rw [Fintype.sum_option] at e
    simp only [hv''] at e
    unfold w; omega
  funext i j k
  cases i <;> cases j <;> cases k <;> simp only [fill] <;> solve_by_elim [ha, hu, hu', hu'', hv, hv', hv'', hw]

end OMA.S_mo_90596

open OMA.S_mo_90596 hiding main

theorem OMA.solution : type_of% @OMA.S_mo_90596.main := by
  classical
  intro I inst Ω a
  constructor
  · constructor
    · rintro ⟨hΩ, ⟨s,t⟩, ba, bu, bv, bw⟩
      have us (i j : I) : u Ω a i j = u Ω a j i := by
        unfold u; rw [hΩ (some i) (some j)]; congr 1
        exact Finset.sum_congr rfl (fun k _ => s i j k)
      refine ⟨OMA.S_mo_90596.fill Ω a, ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun _ _ _ => rfl⟩
      · intro i j k; cases i <;> cases j <;> cases k <;> simp only [OMA.S_mo_90596.fill] <;> solve_by_elim [s,us]
      · intro i j k; cases i <;> cases j <;> cases k <;> simp only [OMA.S_mo_90596.fill] <;> solve_by_elim [t,us]
      · intro i j k; cases i <;> cases j <;> cases k <;> simp only [OMA.S_mo_90596.fill] <;> solve_by_elim [ba,bu,bv,bw]
      · intro i j; rw [Fintype.sum_option]
        cases i <;> cases j <;> simp only [OMA.S_mo_90596.fill]
        all_goals first | (unfold w; omega) | (unfold v; omega) | (unfold u; omega) | (rw [hΩ none (some _)]; unfold v; omega)
    · rintro ⟨b,h⟩
      have eqb := OMA.S_mo_90596.forced Ω a h
      obtain ⟨⟨⟨s,t⟩, bb, hm⟩, ha⟩ := h
      refine ⟨?_, ⟨?_,?_⟩, ?_, ?_, ?_, ?_⟩
      · intro i j; rw [← hm, ← hm]; exact Finset.sum_congr rfl (fun k _ => s i j k)
      · intro i j k; simpa only [ha] using s (some i) (some j) (some k)
      · intro i j k; simpa only [ha] using t (some i) (some j) (some k)
      · intro i j k; simpa only [ha] using bb (some i) (some j) (some k)
      · intro i j; simpa only [eqb, OMA.S_mo_90596.fill] using bb (some i) (some j) none
      · intro i; simpa only [eqb, OMA.S_mo_90596.fill] using bb (some i) none none
      · simpa only [eqb, OMA.S_mo_90596.fill] using bb none none none
  · intro b c hb hc; exact (OMA.S_mo_90596.forced Ω a hb).trans (OMA.S_mo_90596.forced Ω a hc).symm
