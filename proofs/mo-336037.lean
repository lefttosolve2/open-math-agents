import OMAStatements.S_mo_336037

-- Problem: the graph polynomial of the total graph (MathOverflow 336037)
-- Upstream: statements/mo-336037.lean (declaration OMA.S_mo_336037.main)
-- Disproof: one vertex, no edges, so Δ = 0 and the ideal is (X^2 - 1). It contains
-- (X - 1)(X + 1) but neither factor: evaluating at -1 and at 1 kills the ideal.

namespace OMA.P336037

open MvPolynomial OMA.S_mo_336037

theorem eval_mem (c : ℂ) (hc : c ^ 2 = 1) (p : MvPolynomial Unit ℂ)
    (hp : p ∈ Ideal.span (Set.range fun _ : Unit => (X () ^ 2 - 1 : MvPolynomial Unit ℂ))) :
    eval (fun _ => c) p = 0 := by
  have hle : Ideal.span (Set.range fun _ : Unit => (X () ^ 2 - 1 : MvPolynomial Unit ℂ)) ≤
      RingHom.ker (eval (fun _ : Unit => c)) := by
    rw [Ideal.span_le]
    rintro _ ⟨u, rfl⟩
    simp [hc]
  exact hle hp

theorem not_prime :
    ¬ (Ideal.span (Set.range fun _ : Unit => (X () ^ 2 - 1 : MvPolynomial Unit ℂ))).IsPrime := by
  intro h
  have hmem : (X () - 1) * (X () + 1) ∈
      Ideal.span (Set.range fun _ : Unit => (X () ^ 2 - 1 : MvPolynomial Unit ℂ)) := by
    have : (X () - 1) * (X () + 1) = (X () ^ 2 - 1 : MvPolynomial Unit ℂ) := by ring
    rw [this]
    exact Ideal.subset_span ⟨(), rfl⟩
  rcases h.mem_or_mem hmem with h1 | h1
  · have := eval_mem (-1) (by norm_num) _ h1
    norm_num at this
  · have := eval_mem 1 (by norm_num) _ h1
    norm_num at this

end OMA.P336037

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336037.main) := by
  intro h
  have hP := h Unit (⊥ : SimpleGraph Unit)
  have hd : (⊥ : SimpleGraph Unit).maxDegree = 0 := SimpleGraph.maxDegree_bot_eq_zero
  unfold OMA.S_mo_336037.colorIdeal at hP
  rw [hd] at hP
  exact OMA.P336037.not_prime hP
