import OMAStatements.S_arxiv_2103_09177
import Mathlib

/-!
Both oracle inequalities reduce to a pointwise bound `risk (erm chosen) ≤ risk f + c * penalty r`
for every `r` and every `f` in `classes r` (with `c = 2`, resp. `c = 3`), by the definition of
the two infima. For the first, chain the deviation bound, the selection rule and empirical
minimality. For the second, the hypothesis at `f = opt r` shows that penalties are nonnegative;
then compare `chosen` and `r`: if `chosen ≤ r` the selected function lies in `classes r`, and if
`r ≤ chosen` the optimum of `classes r` lies in `classes chosen`; in both cases the stated
inequalities combine linearly.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_09177.main := by
  intro F ι _ classes risk empirical penalty erm chosen _ herm hmin hsel best
  have hne : Nonempty ι := ⟨chosen⟩
  have key : ∀ c : ℝ, (∀ r f, f ∈ classes r → risk (erm chosen) ≤ risk f + c * penalty r) →
      risk (erm chosen) - best
        ≤ sInf (Set.range fun r => sInf (risk '' classes r) - best + c * penalty r) := by
    intro c h
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨r, rfl⟩
    have h2 : risk (erm chosen) - c * penalty r ≤ sInf (risk '' classes r) := by
      refine le_csInf ⟨_, Set.mem_image_of_mem risk (herm r)⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      linarith [h r f hf]
    show risk (erm chosen) - best ≤ sInf (risk '' classes r) - best + c * penalty r
    linarith
  refine ⟨fun H => key 2 fun r f hf => ?_,
    fun hmc _ opt hom hopt hcond => key 3 fun r f hf => ?_⟩
  · have b1 := abs_le.mp (H chosen (erm chosen) (herm chosen))
    have b2 := abs_le.mp (H r f hf)
    have b3 := hsel r
    have b4 := hmin r f hf
    linarith [b1.1, b1.2, b2.1, b2.2]
  · have hpen : ∀ r, 0 ≤ penalty r := by
      intro r
      have h := (hcond r (opt r) (hom r)).1
      linarith
    have hf2 := hopt r f hf
    rcases le_total chosen r with hle | hle
    · have hc : erm chosen ∈ classes r := hmc hle (herm chosen)
      have c1 := (hcond r (erm chosen) hc).1
      have c2 := hsel r
      have c3 := hmin r (opt r) (hom r)
      have c4 := hpen chosen
      have c5 := hpen r
      linarith
    · have ho : opt r ∈ classes chosen := hmc hle (hom r)
      have a1 := (hcond chosen (erm chosen) (herm chosen)).1
      have a2 := (hcond chosen (opt r) ho).2
      have a3 := hmin chosen (opt chosen) (hom chosen)
      have a4 := hopt chosen (opt r) ho
      have a5 := hsel r
      have a6 := hmin r (opt r) (hom r)
      have a7 := hpen r
      linarith
