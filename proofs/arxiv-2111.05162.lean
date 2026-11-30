import OMAStatements.S_arxiv_2111_05162

-- Lapid and Mínguez, Lemma 6.6. Statement: @unbowedgod. Lean proof: @my-other-github-account.
open MvPolynomial OMA.S_arxiv_2111_05162

variable {ι R : Type} [CommRing R] [IsDomain R] {g h : MvPolynomial ι R}

private theorem combine (sep : ∀ i ∈ g.vars, i ∉ h.vars) {a b : ι →₀ ℕ}
    (ha : a ∈ g.support) (hb : b ∈ h.support) : a+b ∈ (g*h).support := by
  classical
  rw [mem_support_iff, coeff_mul, Finset.sum_eq_single (a,b)]
  · exact mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb)
  · rintro ⟨u,v⟩ hm hn
    by_contra hc
    have hu := mem_support_iff.mpr (left_ne_zero_of_mul hc)
    have hv := mem_support_iff.mpr (right_ne_zero_of_mul hc)
    have he : u + v = a + b := by simpa using hm
    have eu : u = a := by
      ext i
      have e := DFunLike.congr_fun he i
      change u i + v i = a i + b i at e
      by_cases hi : i ∈ g.vars
      · have e1 := mem_support_notMem_vars_zero hb (sep i hi)
        have e2 := mem_support_notMem_vars_zero hv (sep i hi)
        simpa only [e1,e2,add_zero] using e
      · rw [mem_support_notMem_vars_zero hu hi, mem_support_notMem_vars_zero ha hi]
    apply hn
    exact Prod.ext eu (add_left_cancel (eu ▸ he))
  · simp

omit [IsDomain R] in
private theorem primitiveUnit {f : MvPolynomial ι R} (prim : Ideal.span (Set.range fun d => f.coeff d) = ⊤)
    (eqn : f = g*h) (empty : g.vars = ∅) : IsUnit g := by
  have e := vars_eq_empty_iff_eq_C.mp empty
  suffices IsUnit (g.coeff 0) by simpa only [← e] using this.map (C : R →+* MvPolynomial ι R)
  apply Ideal.span_singleton_eq_top.mp
  apply top_unique
  rw [← prim, Ideal.span_le]
  rintro _ ⟨d,rfl⟩
  change f.coeff d ∈ Ideal.span {g.coeff 0}
  apply Ideal.mem_span_singleton.mpr
  use h.coeff d
  calc
    f.coeff d = (C (g.coeff 0) * h).coeff d := congrArg (coeff d) (eqn.trans (congrArg (· * h) e))
    _ = _ := coeff_C_mul ..

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05162.main := by
  classical
  intro ι R _ _ _ f aff occ conn prim
  obtain ⟨v⟩ := conn.nonempty
  have reach := conn.preconnected v
  have allvars (i : ι) : i ∈ f.vars := by
    obtain ⟨d,hd,hi⟩ := occ i
    exact (mem_vars_iff_mem_support i).mpr ⟨d,hd,Finsupp.mem_support_iff.mpr hi⟩
  have nf : f ≠ 0 := by intro he; simpa [he] using allvars v
  constructor
  · intro u
    obtain ⟨c, _, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u
    have hv := allvars v
    rw [he, vars_C] at hv
    exact Finset.notMem_empty _ hv
  · intro g h eqn
    have ng : g ≠ 0 := by intro e; simp [eqn,e] at nf
    have nh : h ≠ 0 := by intro e; simp [eqn,e] at nf
    have sep (i : ι) (hi : i ∈ g.vars) : i ∉ h.vars := by
      intro hj
      have A := mem_vars_iff_degreeOf_ne_zero.mp hi
      have B := mem_vars_iff_degreeOf_ne_zero.mp hj
      have L : f.degreeOf i ≤ 1 := degreeOf_le_iff.mpr fun m hm => aff m hm i
      rw [eqn,degreeOf_mul_eq ng nh] at L
      omega
    have eitherF (i : ι) : i ∈ g.vars ∨ i ∈ h.vars := by
      have hi := allvars i
      rw [eqn] at hi
      exact Finset.mem_union.mp (vars_mul g h hi)
    have edge {i j : ι} (e : (missingPairs f).Adj i j) (hi : i ∈ g.vars) : j ∈ g.vars := by
      apply (eitherF j).resolve_right
      intro hj
      obtain ⟨a,ha,hai⟩ := (mem_vars_iff_mem_support i).mp hi
      obtain ⟨b,hb,hbj⟩ := (mem_vars_iff_mem_support j).mp hj
      have hm := combine sep ha hb
      rw [← eqn] at hm
      have bad := e.2 _ hm
      simp only [Finsupp.add_apply, Nat.add_eq_zero_iff] at bad
      exact bad.elim (fun z => Finsupp.mem_support_iff.mp hai z.1) (fun z => Finsupp.mem_support_iff.mp hbj z.2)
    have along {i j : ι} (r : (missingPairs f).Reachable i j) : i ∈ g.vars → j ∈ g.vars := by
      have t := (SimpleGraph.reachable_iff_reflTransGen _ _).mp r
      clear r
      induction t with
      | refl => exact id
      | tail _ e ih => exact fun hi => edge e (ih hi)
    by_cases hv : v ∈ g.vars
    · right
      apply primitiveUnit prim (eqn.trans (mul_comm ..))
      exact Finset.eq_empty_iff_forall_notMem.mpr fun j => sep j (along (reach j) hv)
    · left
      apply primitiveUnit prim eqn
      exact Finset.eq_empty_iff_forall_notMem.mpr fun j hj => hv (along (reach j).symm hj)
