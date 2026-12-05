import OMAStatements.S_mo_515081
import Mathlib

/-!
# MathOverflow 515081: the incompressible hypothesis is contradictory as formalized

The hypothesis asks for `ContDiffOn ℝ ⊤ u (slab 1)` where the smoothness exponent lives in `WithTop ℕ∞`,
so `⊤` is the analytic exponent: `u` is real-analytic on the slab `[0, 1) × ℝ³`. It also asks that `u`
vanishes outside a compact set `K` of space for every time in `[0, 1)`, and that `‖u‖` is unbounded on `K`
as the time tends to `1`.

* For a time `0 < t < 1` the slab is a neighbourhood of every point `(t, y)`, so `y ↦ u (t, y)` is
  analytic on all of `ℝ³`.
* `K` is compact and `ℝ³` is not, so the complement of `K` is open and nonempty; the slice vanishes there.
* By the identity principle on the connected space `ℝ³` the slice is identically zero.
* The unboundedness clause with `M = 0`, `δ = 1` gives a time `0 < t < 1` and a point with `0 < ‖u (t, x)‖`:
  contradiction.

So no data satisfy the hypothesis and the implication holds vacuously; the forcing term, the pressure and the
compressible equations are never used.
-/

-- Credit: @minilozio

open Set Filter Topology

/-- An analytic function on `Fin 3 → ℝ` that vanishes outside a compact set is zero. -/
theorem M515081_zero_of_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin 3 → ℝ) → E) (hg : AnalyticOnNhd ℝ g Set.univ) (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (h0 : ∀ x, x ∉ K → g x = 0) : ∀ x, g x = 0 := by
  have hne : K ≠ Set.univ := hK.ne_univ
  obtain ⟨z, hz⟩ : ∃ z, z ∉ K := by
    by_contra h
    exact hne (Set.eq_univ_of_forall fun y => by_contra fun hy => h ⟨y, hy⟩)
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hev : g =ᶠ[𝓝 z] 0 := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact h0 y hy
  intro x
  exact hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) hev
    (Set.mem_univ x)

/-- A slice at an interior time of a function analytic on the slab is analytic on the whole space. -/
theorem M515081_slice_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ × (Fin 3 → ℝ) → E)
    (hu : ContDiffOn ℝ ⊤ u (Set.Ico (0:ℝ) 1 ×ˢ (Set.univ : Set (Fin 3 → ℝ))))
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    AnalyticOnNhd ℝ (fun y : Fin 3 → ℝ => u (t, y)) Set.univ := by
  intro y _
  have hnhd : (Set.Ico (0:ℝ) 1 ×ˢ (Set.univ : Set (Fin 3 → ℝ))) ∈ 𝓝 (t, y) :=
    prod_mem_nhds (Ico_mem_nhds_iff.2 ⟨ht0, ht1⟩) Filter.univ_mem
  have h1 : AnalyticAt ℝ u (t, y) := (hu.contDiffAt hnhd).analyticAt
  have h2 : AnalyticAt ℝ (fun y : Fin 3 → ℝ => (t, y)) y := analyticAt_const.prod analyticAt_id
  exact h1.comp h2

theorem OMA.solution : type_of% @OMA.S_mo_515081.main := by
  intro ν f u p hν h
  exfalso
  obtain ⟨-, -, -, hu, -, -, -, -, K, hK, hvan, hblow⟩ := h
  obtain ⟨t, ht, x, hx, hlt⟩ := hblow 0 1 one_pos
  have ht0 : 0 < t := by
    have h1 := ht.1
    simpa using h1
  have ht1 : t < 1 := ht.2
  have han := M515081_slice_analytic u hu t ht0 ht1
  have hz := M515081_zero_of_compact (fun y => u (t, y)) han K hK
    (fun y hy => (hvan t ⟨ht0.le, ht1⟩ y hy).1) x
  have hz' : u (t, x) = 0 := hz
  rw [hz', norm_zero] at hlt
  exact lt_irrefl _ hlt
