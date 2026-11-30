import OMAStatements.S_arxiv_2604_15288

open scoped BigOperators

namespace OMA.S_arxiv_2604_15288

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : CausalGraph ι} (Q : Query G)

private def evaluate (w : Weights G) : CountPoly G →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) w

omit [Fintype ι] [DecidableEq ι] in
private theorem eval_row (w : Weights G) (i : ι) (r : Partial G (G.parents i)) :
    evaluate w (rowPoly i r) = rowTotal w i r := by
  simp [evaluate, rowPoly, rowTotal]

omit [Fintype ι] in
private theorem eval_nodeDen_pos (w : Weights G)
    (h : ∀ i r, 0 < rowTotal w i r) (i : ι) :
    0 < evaluate w (nodeDen (G := G) i) := by
  rw [nodeDen, map_prod]
  exact Finset.prod_pos fun r _ => by rw [eval_row]; exact h i r

private theorem eval_commonDen_pos (w : Weights G) (h : ∀ i r, 0 < rowTotal w i r) :
    0 < evaluate w (commonDen G) := by
  rw [commonDen, map_prod]
  exact Finset.prod_pos fun i _ => eval_nodeDen_pos w h i

omit [Fintype ι] in
private theorem eval_node_ratio (w : Weights G) (h : ∀ i r, 0 < rowTotal w i r)
    (I : Finset ι) (a : Full G) (i : ι) :
    evaluate w (nodeNum I a i) / evaluate w (nodeDen (G := G) i) =
      if i ∈ I then 1 else conditional w a i := by
  classical
  by_cases hi : i ∈ I
  · simp [nodeNum, hi, (eval_nodeDen_pos w h i).ne']
  · rw [nodeNum, if_neg hi, if_neg hi, nodeDen, map_mul, map_prod, map_prod]
    let r := restr (G.parents i) a
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r)]
    have hX : evaluate w (MvPolynomial.X ⟨i, r, a i⟩ : CountPoly G) = w ⟨i, r, a i⟩ := by
      simp [evaluate]
    rw [hX]
    have hp : (∏ s ∈ Finset.univ.erase r, evaluate w (rowPoly i s)) ≠ 0 :=
      (Finset.prod_pos fun s _ => by rw [eval_row]; exact h i s).ne'
    rw [mul_comm _ (evaluate w (rowPoly i r)), mul_div_mul_right _ _ hp, eval_row]
    rfl

private theorem eval_mass_ratio (w : Weights G) (h : ∀ i r, 0 < rowTotal w i r)
    (I : Finset ι) (E : Full G → Prop) :
    evaluate w (massPoly I E) / evaluate w (commonDen G) = mass w I E := by
  classical
  have hprod (a : Full G) :
      evaluate w (∏ i : ι, nodeNum I a i) / evaluate w (commonDen G) = joint w I a := by
    rw [commonDen, map_prod, map_prod, ← Finset.prod_div_distrib]
    simp_rw [eval_node_ratio w h I a]
    calc
      _ = ∏ i : ι, if i ∉ I then conditional w a i else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ I <;> simp [hi]
      _ = joint w I a := by
        rw [← Finset.prod_filter]
        unfold joint
        congr 1
        ext i
        simp
  simp only [massPoly, mass, map_sum, Finset.sum_div, hprod]

private theorem joint_nonneg (w : Weights G) (h : ∀ u, 0 ≤ w u)
    (hrow : ∀ i r, 0 < rowTotal w i r) (I : Finset ι) (a : Full G) :
    0 ≤ joint w I a :=
  Finset.prod_nonneg fun _ _ => div_nonneg (h _) (hrow _ _).le

omit [Fintype ι] [DecidableEq ι] in
private theorem observed_congr {S : Finset ι} (hS : S ⊆ G.observed)
    {a b : Full G} (h : restr G.observed a = restr G.observed b) :
    restr S a = restr S b := by
  funext i
  exact congrFun h ⟨i.val, hS i.property⟩

private theorem mass_restriction_pos (w : Weights G) (hw : Admissible w)
    (E : Full G → Prop)
    (hE : ∀ a b, restr G.observed a = restr G.observed b → E b → E a)
    {b : Full G} (hb : E b) : 0 < mass w ∅ E := by
  classical
  refine (hw.2.2 (restr G.observed b)).trans_le ?_
  unfold mass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact hE a b ha hb
  · intro a _ _
    exact joint_nonneg w hw.1 hw.2.1 ∅ a

private def complete {S : Finset ι} (x : Partial G S) : Full G :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else 0

omit [Fintype ι] in
private theorem complete_restr {S : Finset ι} (x : Partial G S) :
    restr S (complete x) = x := by
  funext i
  simp [complete, restr, i.property]

private theorem mass_x_pos (w : Weights G) (hw : Admissible w) (x : Partial G Q.X) :
    0 < mass w ∅ (eventX Q x) := by
  apply mass_restriction_pos w hw
  · intro a b hab hb
    exact (observed_congr Q.treatment_observed hab).trans hb
  · exact complete_restr x

private theorem mass_xz_pos (w : Weights G) (hw : Admissible w) (p : Pair Q) :
    0 < mass w ∅ (eventXZ Q p.1 p.2) := by
  let a : Full G := fun i => if h : i ∈ Q.X then p.1 ⟨i, h⟩ else complete p.2 i
  apply mass_restriction_pos w hw
  · intro b c hbc hc
    exact ⟨(observed_congr Q.treatment_observed hbc).trans hc.1,
      (observed_congr Q.mediator_observed hbc).trans hc.2⟩
  · show restr Q.X a = p.1 ∧ restr Q.Z a = p.2
    constructor
    · funext i
      simp [a, restr, i.property]
    · funext i
      have hi : i.val ∉ Q.X := fun h => (Finset.disjoint_left.mp Q.treatment_mediator) h i.property
      simp [a, restr, hi, complete, i.property]

private theorem positive_weights_admissible (w : Weights G) (h : ∀ u, 0 < w u) :
    Admissible w := by
  classical
  have hrow (i : ι) (r : Partial G (G.parents i)) : 0 < rowTotal w i r := by
    unfold rowTotal
    exact Finset.sum_pos (fun v _ => h ⟨i, r, v⟩) Finset.univ_nonempty
  refine ⟨fun u => (h u).le, hrow, fun o => ?_⟩
  have hj (a : Full G) : 0 < joint w ∅ a :=
    Finset.prod_pos fun i _ => div_pos (h _) (hrow _ _)
  unfold mass
  refine Finset.sum_pos (fun a _ => hj a) ⟨complete o, ?_⟩
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using complete_restr o

private theorem eval_mass (w : Weights G) (hw : Admissible w)
    (I : Finset ι) (E : Full G → Prop) :
    evaluate w (massPoly I E) = mass w I E * evaluate w (commonDen G) :=
  (div_eq_iff (eval_commonDen_pos w hw.2.1).ne').mp (eval_mass_ratio w hw.2.1 I E)

private theorem frontDoor_pair (w : Weights G) (x₀ : Partial G Q.X) (y : Partial G Q.Y) :
    frontDoor Q w x₀ y =
      ∑ p : Pair Q, (mass w ∅ (eventXZ Q x₀ p.2) / mass w ∅ (eventX Q x₀)) *
        (mass w ∅ (eventXYZ Q p.1 y p.2) / mass w ∅ (eventXZ Q p.1 p.2)) *
        mass w ∅ (eventX Q p.1) := by
  rw [Fintype.sum_prod_type_right]
  unfold frontDoor
  simp only [Finset.mul_sum, mul_assoc]

private theorem cancel_term (a c e d s x z : ℝ) (hx : x ≠ 0) (hz : z ≠ 0) :
    (a * d) * (c * d) * (e * d) * s =
      (a / x) * (c / z) * e * (d * (x * d) * (s * (z * d))) := by
  field_simp [hx, hz]

private theorem counts_test (w : Weights G) (hw : Admissible w)
    (x₀ : Partial G Q.X) (y : Partial G Q.Y) :
    evaluate w (leftCount Q x₀ y) = evaluate w (rightCount Q x₀ y) ↔
      intervention Q w x₀ y = frontDoor Q w x₀ y := by
  classical
  let ev := evaluate w
  let D := ev (commonDen G)
  let DX := ev (massPoly ∅ (eventX Q x₀))
  let P : Pair Q → ℝ := fun p => ev (pairPoly Q p)
  let B := ∏ p : Pair Q, P p
  have hD : 0 < D := eval_commonDen_pos w hw.2.1
  have hx : 0 < mass w ∅ (eventX Q x₀) := mass_x_pos Q w hw x₀
  have hDX : DX = mass w ∅ (eventX Q x₀) * D := eval_mass w hw _ _
  have hP (p : Pair Q) : P p = mass w ∅ (eventXZ Q p.1 p.2) * D := eval_mass w hw _ _
  have hB : 0 < B := Finset.prod_pos fun p _ => by
    rw [hP]
    exact mul_pos (mass_xz_pos Q w hw p) hD
  have hDB : D * DX * B ≠ 0 := by
    rw [hDX]
    exact (mul_pos (mul_pos hD (mul_pos hx hD)) hB).ne'
  have hl : ev (leftCount Q x₀ y) = intervention Q w x₀ y * (D * DX * B) := by
    simp only [leftCount, map_mul, map_prod]
    change evaluate w (massPoly Q.X (eventXY Q x₀ y)) * DX * B = _
    rw [eval_mass w hw]
    change intervention Q w x₀ y * D * DX * B = _
    simp only [mul_assoc]
  have hr : ev (rightCount Q x₀ y) = frontDoor Q w x₀ y * (D * DX * B) := by
    simp only [rightCount, map_sum, map_mul, map_prod, frontDoor_pair, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    change evaluate w (massPoly ∅ (eventXZ Q x₀ p.2)) *
      evaluate w (massPoly ∅ (eventXYZ Q p.1 y p.2)) *
      evaluate w (massPoly ∅ (eventX Q p.1)) * (∏ q ∈ Finset.univ.erase p, P q) = _
    have hp : 0 < mass w ∅ (eventXZ Q p.1 p.2) := mass_xz_pos Q w hw p
    have hB' : B = (∏ q ∈ Finset.univ.erase p, P q) * P p :=
      (Finset.prod_erase_mul Finset.univ P (Finset.mem_univ p)).symm
    rw [eval_mass w hw, eval_mass w hw, eval_mass w hw, hB', hDX, hP]
    exact cancel_term _ _ _ D _ _ _ hx.ne' hp.ne'
  change ev _ = ev _ ↔ _
  rw [hl, hr, mul_left_inj' hDB]

omit [Fintype ι] [DecidableEq ι] in
private theorem equality_of_positive_evals {p q : CountPoly G}
    (h : ∀ w : Weights G, (∀ i, 0 < w i) → evaluate w p = evaluate w q) : p = q := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  apply MvPolynomial.map_injective f Int.cast_injective
  apply MvPolynomial.funext_set (fun _ : Entry G => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite _)
  intro w hw
  simpa [f, evaluate, MvPolynomial.eval_map] using h w (fun i => hw i (Set.mem_univ _))

theorem graph_criterion_correct : GraphCriterion Q ↔
    ∀ w : Weights G, Admissible w → ∀ x₀ y, intervention Q w x₀ y = frontDoor Q w x₀ y := by
  constructor
  · intro h w hw x₀ y
    exact (counts_test Q w hw x₀ y).mp (congrArg (evaluate w) (h x₀ y))
  · intro h x₀ y
    apply equality_of_positive_evals
    intro w hw
    have ha := positive_weights_admissible w hw
    exact (counts_test Q w ha x₀ y).mpr (h w ha x₀ y)

end

end OMA.S_arxiv_2604_15288

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15288.main := by
  exact OMA.S_arxiv_2604_15288.graph_criterion_correct
