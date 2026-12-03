import OMAStatements.S_mo_161877
import Mathlib

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5_order4 : ∀ σ : Equiv.Perm (Fin 5), σ ^ 4 = 1 → σ ^ 2 = 1 ∨ Equiv.Perm.sign σ = -1 := by
  decide

theorem c2_sq : ∀ a : Multiplicative (ZMod 2), a ^ 2 = 1 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_161877.main := by
  rintro ⟨f, hf⟩
  have hr4 : (DihedralGroup.r (1 : ZMod 4)) ^ 4 = 1 := by decide
  have hr2 : (DihedralGroup.r (1 : ZMod 4)) ^ 2 ≠ 1 := by decide
  set g := f (DihedralGroup.r (1 : ZMod 4)) with hg
  have h4 : g ^ 4 = 1 := by rw [hg, ← map_pow, hr4, map_one]
  have h2 : g ^ 2 ≠ 1 := by
    intro h
    rw [hg, ← map_pow, ← map_one f] at h
    exact hr2 (hf h)
  have hb4 : ((g.2 : Equiv.Perm (Fin 5))) ^ 4 = 1 := by
    have := congrArg Prod.snd h4
    simp only [Prod.pow_snd, Prod.snd_one] at this
    rw [← Subgroup.coe_pow, this, Subgroup.coe_one]
  have hsign : Equiv.Perm.sign (g.2 : Equiv.Perm (Fin 5)) = 1 :=
    Equiv.Perm.mem_alternatingGroup.mp g.2.2
  rcases s5_order4 _ hb4 with hb2 | hs
  · apply h2
    refine Prod.ext ?_ ?_
    · simp only [Prod.pow_fst, Prod.fst_one]
      exact c2_sq _
    · apply Subtype.ext
      rw [Prod.pow_snd, Subgroup.coe_pow, hb2, Prod.snd_one, Subgroup.coe_one]
  · rw [hsign] at hs
    exact absurd hs (by decide)
