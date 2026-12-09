import OMAStatements.S_mo_376349

open scoped BigOperators InnerProductSpace
open OMA.S_mo_376349

namespace OMA.S_mo_376349_Proof

private lemma pair_projection
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ℝ) (a b : V) (hR0 : 0 ≤ R) :
    let c := correction R a b
    let p := a - c
    let q := b + c
    ‖p - q‖ ≤ R ∧ ∀ x y : V, ‖x - y‖ ≤ R →
      ‖p - a‖ ^ 2 + ‖q - b‖ ^ 2 + ‖x - p‖ ^ 2 + ‖y - q‖ ^ 2 ≤ ‖x - a‖ ^ 2 + ‖y - b‖ ^ 2 := by
  intro c p q
  set d : V := a - b
  have hpq : p - q = clip R d := by
    change (a - (1 / 2 : ℝ) • (d - clip R d)) - (b + (1 / 2 : ℝ) • (d - clip R d)) = clip R d
    have hsub : a - b = d := rfl
    calc
      (a - (1 / 2 : ℝ) • (d - clip R d)) - (b + (1 / 2 : ℝ) • (d - clip R d))
          = (a - b) - ((1 / 2 : ℝ) • (d - clip R d) + (1 / 2 : ℝ) • (d - clip R d)) := by abel
      _ = d - ((1 / 2 : ℝ) • (d - clip R d) + (1 / 2 : ℝ) • (d - clip R d)) := by rw [hsub]
      _ = clip R d := by module
  by_cases hdle : ‖d‖ ≤ R
  · have hclip : clip R d = d := if_pos hdle
    have hc : c = 0 := by
      change (1 / 2 : ℝ) • (d - clip R d) = 0
      rw [hclip, sub_self, smul_zero]
    have hp : p = a := by change a - c = a; rw [hc, sub_zero]
    have hq : q = b := by change b + c = b; rw [hc, add_zero]
    refine ⟨?_, ?_⟩
    · rw [hpq, hclip]
      exact hdle
    · intro x y _
      rw [hp, hq, sub_self, sub_self, norm_zero]
      linarith
  · have hRlt : R < ‖d‖ := not_le.mp hdle
    have hdpos : 0 < ‖d‖ := lt_of_le_of_lt hR0 hRlt
    have hdne : ‖d‖ ≠ 0 := ne_of_gt hdpos
    have hclip : clip R d = (R / ‖d‖) • d := if_neg hdle
    refine ⟨?_, ?_⟩
    · rw [hpq, hclip, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR0 (le_of_lt hdpos)),
        div_mul_cancel₀ R hdne]
    · intro x y hxy
      have hpa : ‖p - a‖ = ‖c‖ := by
        have : p - a = -c := by change (a - c) - a = -c; abel
        rw [this, norm_neg]
      have hqb : ‖q - b‖ = ‖c‖ := by
        have : q - b = c := by change (b + c) - b = c; abel
        rw [this]
      have hxa : ‖x - a‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, c⟫_ℝ + ‖c‖ ^ 2 := by
        have h : x - a = (x - p) - c := by change x - a = (x - (a - c)) - c; abel
        rw [h, norm_sub_sq_real]
      have hyb : ‖y - b‖ ^ 2 = ‖y - q‖ ^ 2 + 2 * ⟪y - q, c⟫_ℝ + ‖c‖ ^ 2 := by
        have h : y - b = (y - q) + c := by change y - b = (y - (b + c)) + c; abel
        rw [h, norm_add_sq_real]
      have hdiff_inner : ⟪y - q, c⟫_ℝ - ⟪x - p, c⟫_ℝ = ⟪c, clip R d - (x - y)⟫_ℝ := by
        rw [← inner_sub_left, real_inner_comm]
        congr 1
        rw [← hpq]
        abel
      have hc_eq : c = ((1 - R / ‖d‖) / 2) • d := by
        change (1 / 2 : ℝ) • (d - clip R d) = ((1 - R / ‖d‖) / 2) • d
        rw [hclip]
        module
      have ht_nonneg : 0 ≤ (1 - R / ‖d‖) / 2 := by
        have h1 : R / ‖d‖ ≤ 1 := (div_le_one hdpos).2 (le_of_lt hRlt)
        linarith
      have hinner_d : 0 ≤ ⟪d, clip R d - (x - y)⟫_ℝ := by
        rw [hclip, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have h1 : (R / ‖d‖) * ‖d‖ ^ 2 = R * ‖d‖ := by
          field_simp [hdne]
        have h2 : ⟪d, x - y⟫_ℝ ≤ ‖d‖ * ‖x - y‖ := real_inner_le_norm d (x - y)
        have h3 : ‖d‖ * ‖x - y‖ ≤ ‖d‖ * R := mul_le_mul_of_nonneg_left hxy (le_of_lt hdpos)
        linarith
      have hinner_c : 0 ≤ ⟪c, clip R d - (x - y)⟫_ℝ := by
        rw [hc_eq, inner_smul_left]
        exact mul_nonneg ht_nonneg hinner_d
      rw [hpa, hqb, hxa, hyb]
      linarith

private lemma sum_inner_adjoint
    {I E V : Type} [DecidableEq I] [Fintype I] [Fintype E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l r : E → I) (p : E → V) (w : I → V) :
    ∑ i, ⟪adjoint l r p i, w i⟫_ℝ = pairSum l r p w := by
  unfold adjoint pairSum
  simp_rw [sum_inner, inner_sub_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_sub_distrib, inner_sub_right]
  have hl : (∑ i : I, ⟪if l e = i then p e else 0, w i⟫_ℝ) = ⟪p e, w (l e)⟫_ℝ := by
    trans (∑ i : I, if l e = i then ⟪p e, w i⟫_ℝ else 0)
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · simp
  have hr : (∑ i : I, ⟪if r e = i then p e else 0, w i⟫_ℝ) = ⟪p e, w (r e)⟫_ℝ := by
    trans (∑ i : I, if r e = i then ⟪p e, w i⟫_ℝ else 0)
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · simp
  rw [hl, hr]

private lemma gap_decomposition
    (I E V : Type) [DecidableEq I] [Fintype I] [Fintype E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l r : E → I) (R : E → ℝ) (g : I → V) (p : E → V) (z : I → V) :
    (loss g z - lowerBound l r R g p = loss (dualPoint l r g p) z +
      (∑ e, (R e * ‖p e‖ - ⟪p e, z (l e) - z (r e)⟫_ℝ))) ∧
    (feasible l r R z → lowerBound l r R g p + loss (dualPoint l r g p) z ≤ loss g z) := by
  set a := dualPoint l r g p
  have hloss_diff : loss g z - loss g a - loss a z =
      pairSum l r p a - pairSum l r p z := by
    have hpt : ∀ i : I,
        ‖z i - g i‖ ^ 2 / 2 - ‖a i - g i‖ ^ 2 / 2 - ‖z i - a i‖ ^ 2 / 2 =
        -⟪adjoint l r p i, z i - a i⟫_ℝ := by
      intro i
      have hzg : z i - g i = (z i - a i) + (a i - g i) := by abel
      have hag : a i - g i = -adjoint l r p i := by
        change (g i - adjoint l r p i) - g i = -adjoint l r p i
        abel
      rw [hzg, norm_add_sq_real, hag, norm_neg, inner_neg_right, real_inner_comm]
      ring
    have hsum : loss g z - loss g a - loss a z =
        -(∑ i : I, ⟪adjoint l r p i, z i - a i⟫_ℝ) := by
      unfold loss
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => hpt i
    rw [hsum, sum_inner_adjoint]
    unfold pairSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hsub : (z (l e) - a (l e)) - (z (r e) - a (r e)) =
        (z (l e) - z (r e)) - (a (l e) - a (r e)) := by abel
    rw [hsub, inner_sub_right]
    ring
  have heq : loss g z - lowerBound l r R g p = loss a z +
      (∑ e, (R e * ‖p e‖ - ⟪p e, z (l e) - z (r e)⟫_ℝ)) := by
    have hlb : lowerBound l r R g p = loss g a + pairSum l r p a - ∑ e, R e * ‖p e‖ := rfl
    rw [hlb, Finset.sum_sub_distrib]
    change loss g z - (loss g a + pairSum l r p a - ∑ e, R e * ‖p e‖) =
      loss a z + ((∑ e, R e * ‖p e‖) - pairSum l r p z)
    linarith
  refine ⟨heq, fun hfeas => ?_⟩
  have hgap_nonneg : 0 ≤ ∑ e, (R e * ‖p e‖ - ⟪p e, z (l e) - z (r e)⟫_ℝ) := by
    refine Finset.sum_nonneg fun e _ => ?_
    have h1 : ⟪p e, z (l e) - z (r e)⟫_ℝ ≤ ‖p e‖ * ‖z (l e) - z (r e)‖ :=
      real_inner_le_norm _ _
    have h2 : ‖p e‖ * ‖z (l e) - z (r e)‖ ≤ ‖p e‖ * R e :=
      mul_le_mul_of_nonneg_left (hfeas e) (norm_nonneg _)
    linarith
  linarith

private lemma single_edge_update
    (I E V : Type) [DecidableEq I] [DecidableEq E] [Fintype E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l r : E → I) (R : E → ℝ) (g : I → V) (p : E → V) (e : E) (hne : l e ≠ r e) :
    let z := dualPoint l r g p
    let yₗ := z (l e) + p e
    let yᵣ := z (r e) - p e
    let c := correction (R e) yₗ yᵣ
    let z' := dualPoint l r g (Function.update p e c)
    z' (l e) = yₗ - c ∧ z' (r e) = yᵣ + c ∧
    (∀ i, i ≠ l e → i ≠ r e → z' i = z i) := by
  intro z yₗ yᵣ c z'
  have hadj : ∀ i : I,
      adjoint l r (Function.update p e c) i - adjoint l r p i =
      ((if l e = i then c else 0) - (if r e = i then c else 0)) -
      ((if l e = i then p e else 0) - (if r e = i then p e else 0)) := by
    intro i
    unfold adjoint
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    have hrest :
        (∑ x ∈ Finset.univ.erase e,
          ((if l x = i then Function.update p e c x else 0) -
           (if r x = i then Function.update p e c x else 0))) =
        (∑ x ∈ Finset.univ.erase e,
          ((if l x = i then p x else 0) - (if r x = i then p x else 0))) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
      rw [Function.update_of_ne hxe]
    rw [hrest, Function.update_self]
    abel
  have hdiff : ∀ i : I,
      z' i = z i - (adjoint l r (Function.update p e c) i - adjoint l r p i) := by
    intro i
    change g i - adjoint l r (Function.update p e c) i =
      (g i - adjoint l r p i) - (adjoint l r (Function.update p e c) i - adjoint l r p i)
    abel
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiff (l e), hadj (l e), if_pos rfl, if_neg (Ne.symm hne), if_pos rfl, if_neg (Ne.symm hne)]
    change z (l e) - ((c - 0) - (p e - 0)) = (z (l e) + p e) - c
    abel
  · rw [hdiff (r e), hadj (r e), if_neg hne, if_pos rfl, if_neg hne, if_pos rfl]
    change z (r e) - ((0 - c) - (0 - p e)) = (z (r e) - p e) + c
    abel
  · intro i hil hir
    rw [hdiff i, hadj i, if_neg (Ne.symm hil), if_neg (Ne.symm hir),
        if_neg (Ne.symm hil), if_neg (Ne.symm hir)]
    abel

private lemma uniform_shrink
    (I E V : Type) [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l r : E → I) (R : E → ℝ) (c : V) (rho err : ℝ) (z : I → V)
    (hrho : 0 < rho) (herr : 0 ≤ err) (hR : ∀ e, rho ≤ R e)
    (hviol : ∀ e, ‖z (l e) - z (r e)‖ ≤ R e + err) :
    feasible l r R (shrink c rho err z) ∧
    loss z (shrink c rho err z) = (err / (rho + err)) ^ 2 * loss (fun _ => c) z := by
  have hden : 0 < rho + err := by linarith
  have hden_ne : rho + err ≠ 0 := ne_of_gt hden
  refine ⟨?_, ?_⟩
  · intro e
    have hdiff : shrink c rho err z (l e) - shrink c rho err z (r e) =
        (rho / (rho + err)) • (z (l e) - z (r e)) := by
      unfold shrink
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_of_lt hrho) (le_of_lt hden))]
    have h1 : (rho / (rho + err)) * ‖z (l e) - z (r e)‖ ≤
        (rho / (rho + err)) * (R e + err) :=
      mul_le_mul_of_nonneg_left (hviol e) (div_nonneg (le_of_lt hrho) (le_of_lt hden))
    have h2 : (rho / (rho + err)) * (R e + err) ≤ R e := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      have hmul : rho * err ≤ R e * err := mul_le_mul_of_nonneg_right (hR e) herr
      linarith
    exact le_trans h1 h2
  · unfold loss
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hstep : shrink c rho err z i - z i = (-(err / (rho + err))) • (z i - c) := by
      unfold shrink
      have hcoef : rho / (rho + err) - 1 = -(err / (rho + err)) := by
        field_simp [hden_ne]
        ring
      calc
        c + (rho / (rho + err)) • (z i - c) - z i
            = (rho / (rho + err) - 1) • (z i - c) := by module
        _ = (-(err / (rho + err))) • (z i - c) := by rw [hcoef]
    rw [hstep, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
    ring

end OMA.S_mo_376349_Proof

theorem OMA.solution : type_of% @OMA.S_mo_376349.main := by
  exact ⟨OMA.S_mo_376349_Proof.pair_projection,
         OMA.S_mo_376349_Proof.gap_decomposition,
         OMA.S_mo_376349_Proof.single_edge_update,
         OMA.S_mo_376349_Proof.uniform_shrink⟩
