import OMAStatements.S_mo_419675

namespace OMA.S_mo_419675

def colourPotential (missing k : Fin 3) : ℤ :=
  if k = missing + 2 then 1 else 0

lemma inc_eq_potential_sub : ∀ missing a b : Fin 3, a ≠ missing → b ≠ missing →
    inc a b = colourPotential missing b - colourPotential missing a := by
  decide +kernel

end OMA.S_mo_419675

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := by
  classical
  intro D V F _ _ _ flip rot vertex face c outer _ _ hvertex _ hcolour houter hinner
  by_contra h
  have hmissing (v : V) : ∃ k : Fin 3, ∀ d, vertex d = v → c d ≠ k := by
    push Not at h
    exact h v
  choose missing hmiss using hmissing
  let potential (d : D) : ℤ := S_mo_419675.colourPotential (missing (vertex d)) (c d)
  have hrotInc (d : D) :
      S_mo_419675.inc (c d) (c (rot d)) = potential (rot d) - potential d := by
    simpa only [potential, hvertex d] using
      S_mo_419675.inc_eq_potential_sub (missing (vertex d)) (c d) (c (rot d))
        (hmiss (vertex d) d rfl) (hmiss (vertex d) (rot d) (hvertex d))
  let faceInc (d : D) : ℤ := S_mo_419675.inc (c d) (c (rot (flip d)))
  have htotal : (∑ d, faceInc d) = 0 := by
    calc
      _ = ∑ d, S_mo_419675.inc (c (flip d)) (c (rot (flip d))) := by
        simp only [faceInc, hcolour]
      _ = ∑ d, S_mo_419675.inc (c d) (c (rot d)) :=
        Equiv.sum_comp flip (fun d => S_mo_419675.inc (c d) (c (rot d)))
      _ = 0 := by
        simp only [hrotInc, Finset.sum_sub_distrib]
        rw [Equiv.sum_comp rot potential, sub_self]
  let faceSum (f : F) : ℤ := ∑ d, if face d = f then faceInc d else 0
  have hgroup : (∑ f, faceSum f) = ∑ d, faceInc d := by
    unfold faceSum
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Fintype.sum_ite_eq (face d) (fun _ => faceInc d)
  have houterEq : (∑ f, faceSum f) = faceSum outer := by
    exact Fintype.sum_eq_single outer hinner
  exact houter (houterEq.symm.trans (hgroup.trans htotal))
