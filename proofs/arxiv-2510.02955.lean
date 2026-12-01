import OMAStatements.S_arxiv_2510_02955
open Set OMA.S_arxiv_2510_02955
noncomputable section

private def V (x : E) : E := (-4*x.2.1, x.1, 0)
private def P (x : E) : ℝ := 2*(x.1^2+x.2.1^2)
private def H (x : E) : ℝ := (5/2)*(x.1^2+(2*x.2.1)^2)
private def U : Set E := {0}ᶜ
private def I : Set ℝ := Ioi 0
private def W : Set E := U ∩ H ⁻¹' I
private def f (x : E) : E := (x.1,2*x.2.1,x.2.2)
private def g (x : E) : E := (x.1,x.2.1/2,x.2.2)
private theorem inv1 (x : E) : g (f x) = x := by simp [g,f]
private theorem inv2 (x : E) : f (g x) = x := by simp [g,f, Prod.ext_iff]; ring
private theorem H_eq : bernoulliPressure P V = H := by funext x; simp [H, P, V, bernoulliPressure]; ring
private theorem aff (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t*b) b 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a)
private theorem dV (x v : E) : direction V x v = V v :=
  (((aff x.2.1 v.2.1).const_mul (-4)).prodMk ((aff x.1 v.1).prodMk (hasDerivAt_const 0 (0 : ℝ)))).deriv
private theorem dP (x v : E) : direction P x v = 4*x.1*v.1 + 4*x.2.1*v.2.1 := by
  unfold direction P
  convert ((((aff x.1 v.1).fun_pow 2).fun_add ((aff x.2.1 v.2.1).fun_pow 2)).const_mul 2).deriv using 1 <;> simp <;> ring
private theorem dH (x v : E) : direction H x v = 5*x.1*v.1 + 20*x.2.1*v.2.1 := by
  unfold direction H
  convert ((((aff x.1 v.1).fun_pow 2).fun_add (((aff x.2.1 v.2.1).const_mul 2).fun_pow 2)).const_mul (5/2)).deriv using 1 <;> simp <;> ring
private theorem regular (x : E) : grad H x ≠ 0 ↔ x.1 ≠ 0 ∨ x.2.1 ≠ 0 := by
  simp [grad, dH, ex, ey, ez, Prod.ext_iff]; tauto
private theorem reg_pos (x : E) (hx : grad H x ≠ 0) : 0 < H x := by
  unfold H
  rcases (regular x).mp hx with h|h
  · have := sq_pos_of_ne_zero h
    positivity
  · have := sq_pos_of_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) h)
    positivity
private theorem Hmodel (x : E) : H x = (5/2)*radiusParameter false (f x) + 0 := by simp [H, radiusParameter, f]
private theorem fib : pressureFibred U H := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_cases h : grad H x ≠ 0
    · exact subset_closure ⟨hx,h⟩
    · have h1 : x.1 = 0 := by simpa using (show ¬ (x.1 ≠ 0) from fun hn => h ((regular x).mpr (Or.inl hn)))
      rw [Metric.mem_closure_iff]
      intro ε he
      let y : E := (ε/2,x.2)
      have hy : y.1 ≠ 0 := (half_pos he).ne'
      have hyU : y ∈ U := by
        change y ≠ 0
        exact fun hh => hy (congrArg Prod.fst hh)
      refine ⟨y, ⟨hyU, (regular y).mpr (Or.inl hy)⟩, ?_⟩
      simp [Prod.dist_eq, y, h1, Real.dist_eq, abs_of_pos (half_pos he), he]
  · refine ⟨(1,0,0), ?_, (regular _).mpr (Or.inl one_ne_zero)⟩
    norm_num [U, Prod.ext_iff]
  · intro x hx hg
    refine ⟨W, I, false, 5/2, 0, f, g, ?_⟩
    dsimp only
    refine ⟨isOpen_compl_singleton.inter (isOpen_Ioi.preimage (show Continuous H by unfold H; fun_prop)),
      ⟨hx, reg_pos x hg⟩, Subset.rfl, isOpen_Ioi, isPreconnected_Ioi, by norm_num, ?_, ?_, ?_, ?_,
      fun z _ => inv1 z, fun z _ => inv2 z, ?_, ?_, fun z _ => Hmodel z⟩
    · intro c hc
      have : 0 < c := hc
      constructor
      · simp only [sub_zero]; positivity
      · simp
    · intro z hz
      exact connectedComponentIn_subset W z
    · intro z hz
      change 0 < (5/2)*radiusParameter false (f z) + 0
      rw [← Hmodel]
      exact hz.2
    · intro z hz
      change 0 < (5/2)*radiusParameter false z + 0 at hz
      have hh : 0 < H (g z) := by rw [Hmodel, inv2]; exact hz
      refine ⟨?_, hh⟩
      change g z ≠ 0
      intro he
      rw [he] at hh
      norm_num [H] at hh
    · unfold f; fun_prop
    · unfold g; fun_prop
private theorem noSym : ¬ continuousSymmetry U V := by
  rintro ⟨c,w,hn,he,hf⟩
  have he' (x : E) (hx : x ∈ U) := he x hx
  simp only [dV, angularVelocityAt, V] at he'
  have hp : (1,0,0) ∈ U := by norm_num [U, Prod.ext_iff]
  have ht : (0,1,0) ∈ U := by norm_num [U, Prod.ext_iff]
  have hd : (-1,0,0) ∈ U := by norm_num [U, Prod.ext_iff]
  have h1 := congrArg Prod.fst (he' (1,0,0) hp)
  have h2 := congrArg Prod.fst (he' (-1,0,0) hd)
  have h3 := congrArg (fun p : E => p.2.2) (he' (1,0,0) hp)
  have h4 := congrArg (fun p : E => p.2.2) (he' (0,1,0) ht)
  norm_num at h1 h2 h3 h4
  have hw : w = 0 := by
    apply Prod.ext
    · change w.1 = 0; linarith
    · apply Prod.ext
      · change w.2.1 = 0; linarith
      · change w.2.2 = 0; linarith
  subst w
  have hc : c ≠ 0 := hn.resolve_right (not_not_intro rfl)
  have hcU : c ∈ U := hc
  let path : ℝ → E := fun t => c + t • c
  have hg (t : ℝ) : HasDerivAt path (c + angularVelocityAt 0 (path t)) t := by
    have hz : angularVelocityAt 0 (path t) = 0 := by simp [angularVelocityAt, Prod.ext_iff]
    rw [hz, add_zero]
    simpa [path] using (((hasDerivAt_id t).smul_const c).const_add c)
  have hh := hf path hg (by simpa [path] using hcU) (-1)
  simpa [path, U] using hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_02955.main) := by
  intro hm
  apply noSym
  apply hm U V P isOpen_compl_singleton
  · apply (isPathConnected_compl_singleton_of_one_lt_rank (E := E) ?_ 0).isConnected.isPreconnected
    rw [← Module.finrank_eq_rank]
    norm_num [E, Module.finrank_prod]
  · unfold V; fun_prop
  · unfold P; fun_prop
  · intro x hx
    have hh : x ∈ ({0} : Set E) := isClosed_singleton.frontier_subset (by simpa only [U, frontier_compl] using hx)
    have : x = 0 := hh
    subst x
    have : V (0 : E) = 0 := by norm_num [V, Prod.ext_iff]
    rw [this]
    exact zero_mem_tangentConeAt (subset_closure hx)
  · intro x hx
    simp [divergence, dV, V, grad, dP, ex, ey, ez, Prod.ext_iff]
  · rw [H_eq]
    exact fib
