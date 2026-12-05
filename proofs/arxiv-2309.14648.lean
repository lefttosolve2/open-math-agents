import OMAStatements.S_arxiv_2309_14648

/-!
Measurable signed maximizing coordinate for every matrix/regressor.
Canonical statement: @unbowedgod, PR#141555.
Source: Yingying Li, Jing Yu, Lauren Conger, Taylan Kargin and Adam Wierman,
Learning the Uncertainty Sets of Linear Control Systems via Set Membership:
A Non-asymptotic Analysis, ICML2024,PMLR235,29234-29265 (refereed),
https://proceedings.mlr.press/v235/li24ci.html ,
https://arxiv.org/abs/2309.14648 , LemmaD.6.

The proof is newly authored with measurable least-index selection and
measurable piecewise sign, including ties and zero vectors. It establishes
the full generated-sigma-algebra measurability, not a control uncertainty
convergence-rate theorem. No other agent mathematical note or external
same-target proof code is used.
-/
open OMA.S_arxiv_2309_14648
open scoped Matrix
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_14648.main := by
  classical
  intro Ω nx nz γ z
  letI : MeasurableSpace Ω := MeasurableSpace.comap z inferInstance
  have hz : Measurable z := comap_measurable z
  let V : Ω → Fin (nx+1) → ℝ := fun ω => γ *ᵥ z ω
  have hV : Measurable V := by
    apply measurable_pi_lambda
    intro i
    change Measurable (fun ω => ∑ j : Fin nz, γ i j*z ω j)
    exact Finset.measurable_sum _ (fun j _ => measurable_const.mul (hz.eval))
  let idx : ℕ → Fin (nx+1) := fun n => ⟨n%(nx+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  let P : ℕ → Ω → Prop := fun n ω => ‖V ω‖=‖V ω (idx n)‖
  have hP (n : ℕ) : MeasurableSet {ω | P n ω} :=
    measurableSet_eq_fun hV.norm (hV.eval.norm)
  have hex (ω : Ω) : ∃ n, P n ω := by
    obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin (nx+1) => ‖V ω i‖) Finset.univ_nonempty
    refine ⟨i.val,?_⟩
    have he : idx i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    change ‖V ω‖=‖V ω (idx i.val)‖
    rw [he]
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j => hmax j (Finset.mem_univ j))
    · exact norm_le_pi_norm _ i
  let j : Ω → Fin (nx+1) := fun ω => idx (Nat.find (hex ω))
  have hj : Measurable j := (measurable_of_countable idx).comp (measurable_find hex hP)
  have hval : Measurable (fun ω => V ω (j ω)) :=
    Measurable.find (f:=fun n ω => V ω (idx n)) (fun n => hV.eval) hP hex
  let b : Ω → ℝ := fun ω => if V ω (j ω)<0 then -1 else 1
  have hb : Measurable b := Measurable.ite (measurableSet_lt hval measurable_const)
    measurable_const measurable_const
  refine ⟨b,j,hb,hj,?_⟩
  intro ω
  have he : ‖V ω‖=‖V ω (j ω)‖ := Nat.find_spec (hex ω)
  change (b ω = -1 ∨ b ω=1) ∧ ‖V ω‖=b ω*V ω (j ω)
  by_cases ht : V ω (j ω)<0
  · simp only [b,if_pos ht]
    refine ⟨Or.inl True.intro,?_⟩
    rw [he,Real.norm_eq_abs,abs_of_neg ht]
    ring
  · simp only [b,if_neg ht]
    refine ⟨Or.inr True.intro,?_⟩
    rw [he,Real.norm_eq_abs,abs_of_nonneg (le_of_not_gt ht)]
    ring
