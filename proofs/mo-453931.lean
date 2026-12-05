import OMAStatements.S_mo_453931

open Polynomial Filter Set
open scoped Topology

private noncomputable def splitPoly {n : ℕ} (r : Fin n → ℝ) : ℂ[X] :=
  ∏ i, (X - C (r i : ℂ))

private theorem eval_splitPoly {n : ℕ} (r : Fin n → ℝ) (w : ℂ) :
    (splitPoly r).eval w = ∏ i, (w - (r i : ℂ)) := by
  simp [splitPoly, eval_prod]

private theorem continuous_eval_splitPoly (n : ℕ) (w : ℂ) :
    Continuous (fun r : Fin n → ℝ => (splitPoly r).eval w) := by
  simp only [eval_splitPoly]
  exact continuous_finsetProd _ fun i _ =>
    continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply i))

private theorem bound_root {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    |r i| ≤ ‖(splitPoly r).eval Complex.I‖ := by
  rw [eval_splitPoly, norm_prod]
  calc
    |r i| = |(Complex.I - (r i : ℂ)).re| := by simp
    _ ≤ ‖Complex.I - (r i : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ ∏ j, ‖Complex.I - (r j : ℂ)‖ := by
      have h (j : Fin n) : 1 ≤ ‖Complex.I - (r j : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (Complex.I - (r j : ℂ))
      simpa only [max_eq_left (h _)] using
        Finset.le_prod_max_one (Finset.mem_univ i) (fun j => ‖Complex.I - (r j : ℂ)‖)

private theorem sorted_roots {n : ℕ} {r : Fin n → ℝ} (hr : Antitone r) :
    ((splitPoly r).roots.map Complex.re).sort (· ≥ ·) = List.ofFn r := by
  unfold splitPoly
  rw [Polynomial.roots_prod]
  · simp_rw [roots_X_sub_C]
    rw [Multiset.bind_singleton]
    simp_rw [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      Complex.ofReal_re, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simpa only [decide_eq_true_eq] using hr.sortedGE_ofFn.pairwise
  · simp [Finset.prod_ne_zero_iff, X_sub_C_ne_zero]

private theorem select_roots (T : Type) [TopologicalSpace T] (n : ℕ)
    (p : T → ℂ[X]) (hc : ∀ w : ℂ, Continuous (fun t => (p t).eval w))
    (hs : ∀ t, ∃ r : Fin n → ℝ, p t = splitPoly r) :
    ∃ r : T → Fin n → ℝ, Continuous r ∧
      (∀ t, Antitone (r t)) ∧ ∀ t, p t = splitPoly (r t) := by
  classical
  choose raw hr using hs
  let r (t : T) : Fin n → ℝ := raw t ∘ Tuple.sort (α := ℝᵒᵈ) (raw t)
  have ha (t : T) : Antitone (r t) := Tuple.monotone_sort (α := ℝᵒᵈ) (raw t)
  have hp (t : T) : p t = splitPoly (r t) := by
    rw [hr t]
    exact (Equiv.prod_comp (Tuple.sort (α := ℝᵒᵈ) (raw t))
      (fun i => X - C (raw t i : ℂ))).symm
  refine ⟨r, continuous_iff_continuousAt.mpr fun t => ?_, ha, hp⟩
  let B := ‖(p t).eval Complex.I‖ + 1
  have hb : ∀ᶠ s in 𝓝 t, ‖(p s).eval Complex.I‖ < B :=
    ((hc Complex.I).norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))
  have hcompact : IsCompact (univ.pi (fun _ : Fin n => Icc (-B) B)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  apply hcompact.tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [hb] with s hl i _
    apply abs_le.mp
    have hz := bound_root (r s) i
    rw [← hp] at hz
    exact hz.trans hl.le
  · intro q _ hq
    have hqa : Antitone q := isClosed_antitone.mem_of_mapClusterPt hq
      (Eventually.of_forall ha)
    have hqpoly : splitPoly q = p t := by
      apply Polynomial.funext
      intro w
      have hcl := hq.continuousAt_comp (continuous_eval_splitPoly n w).continuousAt
      have he : (fun z => (splitPoly z).eval w) ∘ r = (fun s => (p s).eval w) :=
        funext fun s => congrArg (eval w) (hp s).symm
      rw [he] at hcl
      exact eq_of_nhds_neBot
        (hcl.clusterPt.mono (hc w).continuousAt)
    apply List.ofFn_injective
    rw [← sorted_roots hqa, ← sorted_roots (ha t), hqpoly, ← hp]

theorem OMA.solution : type_of% @OMA.S_mo_453931.main := by
  intro T _ n
  constructor
  · exact select_roots T n
  · intro a ha hherm
    apply select_roots T n (fun t => (a t).charpoly)
    · intro w
      simp only [Matrix.eval_charpoly]
      exact (continuous_const.sub ha).matrix_det
    · exact fun t => ⟨(hherm t).eigenvalues, (hherm t).charpoly_eq⟩
