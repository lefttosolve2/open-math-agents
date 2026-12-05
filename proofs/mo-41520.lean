import OMAStatements.S_mo_41520

namespace OMA.P_mo_41520

open OMA.S_mo_41520

private lemma energy_disjoint {V W : Type*} (E : Finset (V × V)) (F : Finset (W × W))
    (s : V → Bool) (t : W → Bool) :
    energy (disjoint E F) (Sum.elim s t) = energy E s + energy F t := by
  classical
  unfold energy disjoint
  have hdisj : Disjoint
      (E.map ((Function.Embedding.inl : V ↪ V ⊕ W).prodMap Function.Embedding.inl))
      (F.map ((Function.Embedding.inr : W ↪ V ⊕ W).prodMap Function.Embedding.inr)) := by
    rw [Finset.disjoint_left]
    intro x hxE hxF
    rw [Finset.mem_map] at hxE hxF
    rcases hxE with ⟨e, _, rfl⟩
    rcases hxF with ⟨f, _, hf⟩
    have hf1 := congrArg Prod.fst hf
    simp at hf1
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  simp

private lemma magnetization_sum_elim {V W : Type*} [Fintype V] [Fintype W]
    (s : V → Bool) (t : W → Bool) :
    magnetization (Sum.elim s t) = magnetization s + magnetization t := by
  unfold magnetization
  rw [Fintype.sum_sum_type]
  simp

private lemma partition_disjoint {V W : Type*} [Fintype V] [Fintype W]
    (E : Finset (V × V)) (F : Finset (W × W)) (J h : ℝ) :
    partition (disjoint E F) J h = partition E J h * partition F J h := by
  classical
  unfold partition
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hprod : ∑ p : (V → Bool) × (W → Bool),
      Real.exp (J * energy E p.1 + h * magnetization p.1) *
        Real.exp (J * energy F p.2 + h * magnetization p.2) =
      ∑ s : V → Bool, ∑ t : W → Bool,
        Real.exp (J * energy E s + h * magnetization s) *
          Real.exp (J * energy F t + h * magnetization t) :=
    Fintype.sum_prod_type _
  rw [← hprod]
  have heq_sum := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W Bool)
    (fun st => Real.exp (J * energy (disjoint E F) st + h * magnetization st))
    (fun p => Real.exp (J * energy E p.1 + h * magnetization p.1) *
      Real.exp (J * energy F p.2 + h * magnetization p.2)) fun st => by
    have hst : st = Sum.elim (st ∘ Sum.inl) (st ∘ Sum.inr) := by
      funext x; cases x <;> rfl
    conv_lhs => rw [hst]
    rw [energy_disjoint, magnetization_sum_elim]
    change Real.exp (J * (energy E (st ∘ Sum.inl) + energy F (st ∘ Sum.inr)) +
        h * (magnetization (st ∘ Sum.inl) + magnetization (st ∘ Sum.inr))) =
      Real.exp (J * energy E (st ∘ Sum.inl) + h * magnetization (st ∘ Sum.inl)) *
        Real.exp (J * energy F (st ∘ Sum.inr) + h * magnetization (st ∘ Sum.inr))
    rw [← Real.exp_add]
    congr 1
    ring
  convert heq_sum using 1
  refine Finset.sum_congr (by ext x; simp) fun _ _ => rfl

private lemma partition_isolated {V : Type*} [Fintype V] (E : Finset (V × V)) (J h : ℝ) :
    partition (isolated E) J h = (Real.exp h + Real.exp (-h)) * partition E J h := by
  rw [isolated, partition_disjoint, mul_comm]
  congr 1
  classical
  unfold partition energy magnetization
  have hcard : (∑ s : Unit → Bool, Real.exp (J * 0 + h * spin (s ()))) =
      Real.exp h + Real.exp (-h) := by
    have heq : (∑ s : Unit → Bool, Real.exp (J * 0 + h * spin (s ()))) =
        ∑ b : Bool, Real.exp (J * 0 + h * spin b) := by
      refine Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ _ fun s => rfl
    rw [heq, Fintype.sum_bool]
    simp [spin]
  simpa using hcard.symm ▸ (by
    refine Finset.sum_congr ?_ fun s _ => by simp
    ext s; simp)

private lemma partition_oneEdge {V : Type*} [Fintype V] (E : Finset (V × V)) (J : ℝ) :
    partition (oneEdge E) J 0 = (2 * Real.exp J + 2 * Real.exp (-J)) * partition E J 0 := by
  rw [oneEdge, partition_disjoint, mul_comm]
  congr 1
  classical
  unfold partition energy magnetization
  have heq : (∑ s : Bool → Bool,
      Real.exp (J * (spin (s false) * spin (s true)) + 0 * (spin (s true) + spin (s false)))) =
      ∑ p : Bool × Bool, Real.exp (J * (spin p.1 * spin p.2)) := by
    refine Fintype.sum_equiv
      { toFun := fun s => (s false, s true)
        invFun := fun p b => if b then p.2 else p.1
        left_inv := fun s => by funext b; cases b <;> rfl
        right_inv := fun p => by cases p; rfl } _ _ fun s => by simp
  have h4 : (∑ p : Bool × Bool, Real.exp (J * (spin p.1 * spin p.2))) =
      2 * Real.exp J + 2 * Real.exp (-J) := by
    rw [Fintype.sum_prod_type]
    simp [spin]
    ring
  rw [← h4, ← heq]
  refine Finset.sum_congr (by ext s; simp) fun s _ => by simp

theorem solution : type_of% @OMA.S_mo_41520.main := by
  intro V _ E
  refine ⟨?_, ?_, ?_⟩
  · intro J h hh
    have hdiff : DifferentiableAt ℝ (partition E J) h := by
      classical
      unfold partition
      exact DifferentiableAt.fun_sum fun s _ =>
        ((differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))).exp
    have hdg : HasDerivAt (fun x => Real.exp x + Real.exp (-x)) (Real.exp h - Real.exp (-h)) h := by
      have h1 : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp h) h := Real.hasDerivAt_exp h
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-h)) h := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-h)).comp h (hasDerivAt_neg h)
      simpa [Pi.add_def, sub_eq_add_neg] using h1.add h2
    have hprod : HasDerivAt (partition (isolated E) J)
        ((Real.exp h - Real.exp (-h)) * partition E J h +
          (Real.exp h + Real.exp (-h)) * deriv (partition E J) h) h := by
      have hfun : partition (isolated E) J =
          fun x => (Real.exp x + Real.exp (-x)) * partition E J x :=
        funext fun x => partition_isolated E J x
      rw [hfun]
      exact hdg.mul hdiff.hasDerivAt
    rw [hprod.deriv]
    have hne : Real.exp h - Real.exp (-h) ≠ 0 := by
      intro h0
      have h1 : Real.exp h = Real.exp (-h) := sub_eq_zero.mp h0
      have h2 : h = -h := Real.exp_injective h1
      exact hh (by linarith)
    field_simp [hne]
    ring
  · intro J hJ
    have hdiff : DifferentiableAt ℝ (fun x => partition E x 0) J := by
      classical
      unfold partition
      exact DifferentiableAt.fun_sum fun s _ =>
        ((differentiableAt_id.mul (differentiableAt_const _)).add (differentiableAt_const _)).exp
    have hdg : HasDerivAt (fun x => 2 * Real.exp x + 2 * Real.exp (-x))
        (2 * Real.exp J - 2 * Real.exp (-J)) J := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * Real.exp x) (2 * Real.exp J) J :=
        (Real.hasDerivAt_exp J).const_mul 2
      have h2 : HasDerivAt (fun x : ℝ => 2 * Real.exp (-x)) (-(2 * Real.exp (-J))) J := by
        have h2' : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-J)) J := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-J)).comp J (hasDerivAt_neg J)
        simpa using h2'.const_mul 2
      simpa [Pi.add_def, sub_eq_add_neg] using h1.add h2
    have hprod : HasDerivAt (fun x => partition (oneEdge E) x 0)
        ((2 * Real.exp J - 2 * Real.exp (-J)) * partition E J 0 +
          (2 * Real.exp J + 2 * Real.exp (-J)) * deriv (fun x => partition E x 0) J) J := by
      have hfun : (fun x => partition (oneEdge E) x 0) =
          fun x => (2 * Real.exp x + 2 * Real.exp (-x)) * partition E x 0 :=
        funext fun x => partition_oneEdge E x
      rw [hfun]
      exact hdg.mul hdiff.hasDerivAt
    rw [hprod.deriv]
    have hne : Real.exp J - Real.exp (-J) ≠ 0 := by
      intro h0
      have h1 : Real.exp J = Real.exp (-J) := sub_eq_zero.mp h0
      have h2 : J = -J := Real.exp_injective h1
      exact hJ (by linarith)
    have hne2 : 2 * Real.exp J - 2 * Real.exp (-J) ≠ 0 := by
      intro h0; exact hne (by linarith)
    rw [eq_div_iff hne2]
    ring
  · classical
    unfold partition
    simp

end OMA.P_mo_41520

theorem OMA.solution : type_of% @OMA.S_mo_41520.main :=
  OMA.P_mo_41520.solution
