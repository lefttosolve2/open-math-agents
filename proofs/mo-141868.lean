import OMAStatements.S_mo_141868
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_141868.main := by
  constructor
  · intro H iH iS K push v dv hder hcont
    dsimp
    constructor
    · intro t
      have he : (fun t => (push t).symm (push t (v t))) = v := by
        funext s
        simp
      rw [he]
      exact hder t
    · have he : (fun t => (push t).symm (push t (v t))) = v := by
        funext s
        simp
      rw [he, deriv_eq hder]
      exact hcont
  · constructor
    · intro X E iG iS D V u v du dv huv hD hu hV hcont
      have heq : ∀ t x, du t x (1, 0) + du t x (0, V t x) = dv t x := by
        intro t x
        have hphi := (hasDerivAt_id t).prodMk (hD t x)
        have hc := (hu t x).comp (x := t) hphi.hasFDerivAt
        have hc0 := (hasFDerivAt_iff_hasDerivAt.mp hc)
        have hc' : HasDerivAt (fun s => u (s, D s x))
            (du t x (1, V t x)) t := by
          simpa [Function.comp_def] using hc0
        have hc'' : HasDerivAt (fun s => u (s, D s x))
            (du t x (1, 0) + du t x (0, V t x)) t := by
          convert hc' using 1
          symm
          rw [← map_add]
          congr 1
          ext <;> simp
        have hf : (fun s => u (s, D s x)) = (fun s => v s x) := by
          funext s
          exact huv s x
        rw [hf] at hc''
        exact hc''.unique (hV t x)
      constructor
      · exact heq
      · intro x
        rw [show (fun t => du t x (1, 0) + du t x (0, V t x)) = (fun t => dv t x) by
          funext t
          exact heq t x]
        exact hcont x
    · intro d w hd hder hn
      dsimp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x; simp [hd]
      · intro t x; simp
      · intro t x; simpa using hder t
      · intro t x
        change HasDerivAt ((fun _ : ℝ => x) - d) (-w t) t
        simpa using (hasDerivAt_const (x := t) x).sub (hder t)
      · intro t x
        simpa using (hasDerivAt_id x).sub_const (d t)
      · intro h
        apply hn
        have he : (fun t => -(-w t)) = w := by funext t; simp
        rw [← he]
        exact h.neg
      · simpa only [neg_add_cancel] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
