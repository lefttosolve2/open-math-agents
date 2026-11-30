import OMAStatements.S_mo_94599

open Set Bornology
open scoped ContDiff Laplacian

namespace OMA.MO94599

open OMA.S_mo_94599

lemma boundForPair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} {F G : ℝ → ℝ → ℝ} {u v : E → ℝ}
    (hΩ : Domain Ω) (h : Solves Ω F G u v) {C : ℝ} (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ Bound Ω u v ε C := by
  rcases h with ⟨_, _, hu, hv, hfront, hpos⟩
  let K := {x ∈ closure Ω | C ≤ v x}
  have hKclosed : IsClosed K := isClosed_closure.isClosed_le continuousOn_const hv
  have hKsubset : K ⊆ closure Ω := fun _ hx => hx.1
  have hKcompact : IsCompact K :=
    (hΩ.2.2.isCompact_closure).of_isClosed_subset hKclosed hKsubset
  have huPos : ∀ x ∈ K, 0 < u x := by
    intro x hx
    have hxΩ : x ∈ Ω := by
      by_contra hn
      have hb : x ∈ frontier Ω := ⟨hx.1, fun hi => hn (interior_subset hi)⟩
      have hvx := (hfront x hb).2
      exact hC.not_ge (hvx ▸ hx.2)
    exact (hpos x hxΩ).1
  obtain ⟨ε, hε, hLower⟩ := hKcompact.exists_forall_le' (hu.mono hKsubset) huPos
  refine ⟨ε, hε, fun x hx hxε => ?_⟩
  by_contra! hvx
  exact hxε.not_ge (hLower x ⟨subset_closure hx, hvx.le⟩)

lemma negLaplacianSinMul (a x : ℝ) : -(Δ (fun t : ℝ => a * Real.sin t)) x = a * Real.sin x := by
  have hfirst : deriv (fun t : ℝ => a * Real.sin t) = fun t => a * Real.cos t := by
    funext t
    exact ((Real.hasDerivAt_sin t).const_mul a).deriv
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
    iteratedDeriv_one, hfirst, ((Real.hasDerivAt_cos x).const_mul a).deriv]
  ring

lemma intervalDomain : Domain (Ioo 0 Real.pi) :=
  ⟨isOpen_Ioo, (convex_Ioo 0 Real.pi).isConnected (nonempty_Ioo.mpr Real.pi_pos),
    Metric.isBounded_Ioo _ _⟩

lemma intervalSolves {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Solves (Ioo 0 Real.pi) (fun s _ => s) (fun _ t => t)
      (fun x => a * Real.sin x) (fun x => b * Real.sin x) := by
  have hSmooth (c : ℝ) : ContDiff ℝ ∞ (fun x => c * Real.sin x) :=
    contDiff_const.mul Real.contDiff_sin
  refine ⟨(hSmooth a).contDiffOn, (hSmooth b).contDiffOn,
    (hSmooth a).continuous.continuousOn, (hSmooth b).continuous.continuousOn, ?_, ?_⟩
  · intro x hx
    rw [frontier_Ioo Real.pi_pos] at hx
    rcases (show x = 0 ∨ x = Real.pi from by simpa using hx) with rfl | rfl <;> simp
  · intro x hx
    have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    exact ⟨mul_pos ha hs, mul_pos hb hs, negLaplacianSinMul a x, negLaplacianSinMul b x⟩

end OMA.MO94599

open OMA.S_mo_94599 OMA.MO94599

theorem OMA.solution : type_of% @OMA.S_mo_94599.main := by
  constructor
  · intro E _ _ _ Ω F G hΩ u v h C hC
    exact boundForPair hΩ h hC
  · intro h
    obtain ⟨C, ε, hC, hε, hBound⟩ :=
      h ℝ (Ioo 0 Real.pi) (fun s _ => s) (fun _ t => t) intervalDomain
    have hSolve := intervalSolves (a := ε / 2) (b := C + 1) (by linarith) (by linarith)
    have hmid : Real.pi / 2 ∈ Ioo 0 Real.pi := by
      constructor <;> linarith [Real.pi_pos]
    have hsmall : ε / 2 * Real.sin (Real.pi / 2) < ε := by
      rw [Real.sin_pi_div_two, mul_one]
      linarith
    have hle := hBound _ _ hSolve _ hmid hsmall
    change (C + 1) * Real.sin (Real.pi / 2) ≤ C at hle
    rw [Real.sin_pi_div_two, mul_one] at hle
    linarith

