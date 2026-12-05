import OMAStatements.S_mo_484326

/-!
# Proof for MathOverflow 484326

Proves `OMA.S_mo_484326.main`: a continuous `2`-cochain `g` on the `2`-simplex `Δ₂ T` satisfies
`(∂g)(s, u, t) = g(s, t) - g(s, u) - g(u, t) = 0` on all `0 ≤ s ≤ u ≤ t ≤ T` if and only if
`g(s, t) = f(t) - f(s)` for a continuous function `f : [0, T] → V` (explicitly `f(t) = g(0, t)`
when `0 ≤ T`, and `0` when `T < 0`).
-/

/-- Exactness of closed continuous `1`-increments on the simplex `Δ₂ T`. -/
theorem OMA.solution : type_of% @OMA.S_mo_484326.main := by
  intro V _ _ T g hg
  constructor
  · intro hclosed
    by_cases hT : 0 ≤ T
    · refine ⟨fun t => g (0, t), ?_, ?_⟩
      · refine hg.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousOn ?_
        intro t ht
        exact ⟨le_rfl, ht.1, ht.2⟩
      · intro s t hs hst htT
        have h0 := hclosed 0 s t le_rfl hs hst htT
        calc
          g (s, t) = g (0, t) - g (0, s) - (g (0, t) - g (0, s) - g (s, t)) := by abel
          _ = g (0, t) - g (0, s) - 0 := by rw [h0]
          _ = g (0, t) - g (0, s) := sub_zero _
    · refine ⟨fun _ => 0, continuousOn_const, ?_⟩
      intro s t hs hst htT
      exfalso
      linarith
  · rintro ⟨f, _, hf⟩ s u t hs hsu hut htT
    rw [hf s t hs (hsu.trans hut) htT, hf s u hs hsu (hut.trans htT),
      hf u t (hs.trans hsu) hut htT]
    abel
