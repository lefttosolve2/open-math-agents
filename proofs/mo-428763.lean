import OMAStatements.S_mo_428763
open OMA.S_mo_428763 MeasureTheory Filter
open scoped InnerProductSpace NNReal
noncomputable section

private instance : CompleteSpace Z :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private lemma zh : Z ≤ H := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro u ⟨f, hf, hu, -⟩
  exact ⟨f, hf, hu⟩

private abbrev P := Z.starProjection
private lemma pMem (x : E) : P x ∈ Z :=
  (Z.orthogonalProjectionOnto x).property

private lemma pZero (x : E) : P x = 0 ↔ x ∈ Zᗮ := by
  rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [P, Submodule.starProjection_apply, h]; rfl⟩

variable {b : ℂ → ℂ} {q : ℝ≥0} (hb : LipschitzWith q b) (hz : b 0 = 0)

private def force (u : E) : E :=
  PiLp.single 2 0 (hb.compLp hz (u 0))

private def step (g u : E) : E := g - P g + P (force hb hz u)

private lemma forceLip (u v : E) :
    ‖force hb hz u - force hb hz v‖ ≤ (q : ℝ) * ‖u - v‖ := by
  unfold force
  rw [← PiLp.single_sub, PiLp.norm_single]
  exact ((hb.lipschitzWith_compLp hz).norm_sub_le _ _).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u - v) 0) q.coe_nonneg)

private lemma projected (u v : E) :
    ‖P (force hb hz u) - P (force hb hz v)‖ ≤ (q : ℝ) * ‖u - v‖ := by
  rw [← map_sub]
  exact (Z.norm_starProjection_apply_le _).trans (forceLip hb hz u v)

private lemma contract (hq : q < 1) (g : E) : ContractingWith q (step hb hz g) := by
  refine ⟨hq, lipschitzWith_iff_norm_sub_le.mpr ?_⟩
  intro u v
  unfold step
  rw [add_sub_add_left_eq_sub]
  exact projected hb hz u v

private lemma jetResidual (u v : E) :
    ⟪v, u - force hb hz u⟫_ℂ =
    ⟪v 1, u 1⟫_ℂ + ⟪v 2, u 2⟫_ℂ + ⟪v 0, u 0 - hb.compLp hz (u 0)⟫_ℂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, force, PiLp.single_apply, inner_sub_right]
  abel

private lemma reactionAE (u : E) :
    ∀ᵐ x ∂μ, (u 0 - hb.compLp hz (u 0)) x = u 0 x - b (u 0 x) := by
  filter_upwards [Lp.coeFn_sub (u 0) (hb.compLp hz (u 0)),
    hb.coeFn_compLp hz (u 0)] with x hx hy
  exact hx.trans (congrArg (fun z => u 0 x - z) hy)

private lemma weakFixed (g u : E) (hg : g ∈ H) :
    weak b g u ↔ Function.IsFixedPt (step hb hz g) u := by
  change weak b g u ↔ g - P g + P (force hb hz u) = u
  constructor
  · rintro ⟨-, hu, r, hr, he⟩
    have er : r = u 0 - hb.compLp hz (u 0) := by
      apply Lp.ext
      filter_upwards [hr, reactionAE hb hz u] with x hx hy
      exact hx.trans hy.symm
    subst r
    have hp := Submodule.starProjection_eq_self_iff.mpr hu
    have ho : P (u - force hb hz u) = 0 := by
      apply (pZero _).mpr
      apply (Submodule.mem_orthogonal _ _).mpr
      intro v hv
      rw [jetResidual]
      exact he v hv
    rw [map_sub] at hp ho
    rw [← sub_eq_zero.mp ho]
    change P u - P g = u - g at hp
    calc
      _ = g + (P u - P g) := by abel
      _ = u := by rw [hp]; abel
  · intro h
    have hu : u - g ∈ Z := by
      rw [← h, show g - P g + P (force hb hz u) - g =
        P (force hb hz u) - P g by abel]
      exact Z.sub_mem (pMem _) (pMem _)
    have hp : P u - P g = u - g := by
      rw [← map_sub]
      exact Submodule.starProjection_eq_self_iff.mpr hu
    have ho : u - force hb hz u ∈ Zᗮ := by
      apply (pZero _).mp
      rw [map_sub]
      calc
        _ = (P u - P g) - (P (force hb hz u) - P g) := by abel
        _ = u - (g - P g + P (force hb hz u)) := by rw [hp]; abel
        _ = 0 := sub_eq_zero.mpr h.symm
    refine ⟨by simpa using H.add_mem (zh hu) hg, hu, _, reactionAE hb hz u, ?_⟩
    intro v hv
    rw [← jetResidual]
    exact (Submodule.mem_orthogonal _ _).mp ho v hv

private lemma traceBound (g h w : E) (hw : w ∈ Z) :
    ‖(g - P g) - (h - P h)‖ ≤ ‖g - h - w‖ := by
  have e : P w = w := Submodule.starProjection_eq_self_iff.mpr hw
  have a := Zᗮ.norm_starProjection_apply_le (g - h - w)
  rw [Submodule.starProjection_orthogonal_val, map_sub, map_sub, e] at a
  rwa [show (g - P g) - (h - P h) = g - h - w - (P g - P h - w) by
    abel]

theorem OMA.solution : type_of% @OMA.S_mo_428763.main := by
  intro b q hz hq hb
  constructor
  · intro g hg
    have hc := contract hb hz hq g
    refine ⟨_, (weakFixed hb hz g _ hg).mpr hc.fixedPoint_isFixedPt, ?_⟩
    intro u hu
    exact hc.fixedPoint_unique ((weakFixed hb hz g u hg).mp hu)
  · intro g hg h hh u v hu hv w hw
    have eu : g - P g + P (force hb hz u) = u := (weakFixed hb hz g u hg).mp hu
    have ev : h - P h + P (force hb hz v) = v := (weakFixed hb hz h v hh).mp hv
    have e : u - v = ((g - P g) - (h - P h)) +
        (P (force hb hz u) - P (force hb hz v)) := by
      calc
        _ = (g - P g + P (force hb hz u)) - (h - P h + P (force hb hz v)) :=
          congrArg₂ (· - ·) eu.symm ev.symm
        _ = _ := by abel
    have a : ‖u - v‖ ≤ ‖g - h - w‖ + (q : ℝ) * ‖u - v‖ := by
      exact (congrArg norm e).le.trans ((norm_add_le _ _).trans
        (add_le_add (traceBound g h w hw) (projected hb hz u v)))
    linarith
