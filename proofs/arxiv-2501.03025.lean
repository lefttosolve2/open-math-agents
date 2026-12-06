import OMAStatements.S_arxiv_2501_03025

namespace OMA.P_arxiv_2501_03025

open OMA.S_arxiv_2501_03025
open scoped InnerProductSpace

theorem solution : type_of% @OMA.S_arxiv_2501_03025.main := by
  intro E _ _ _ C _ _ A B A' B' _ _ _ _ hspanA hspanB g q hinner
  -- Extract bases of E from A and from B
  rcases exists_linearIndependent ℝ A with ⟨sA, hsA_sub, hsA_span, hsA_ind⟩
  rcases exists_linearIndependent ℝ B with ⟨sB, hsB_sub, hsB_span, hsB_ind⟩
  let bA : Module.Basis sA ℝ E :=
    Module.Basis.mk hsA_ind (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hsA_span, hspanA])
  let bB : Module.Basis sB ℝ E :=
    Module.Basis.mk hsB_ind (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hsB_span, hspanB])
  -- Define linear maps G_lin and Q_lin on the bases bA, bB
  let G_lin : E →ₗ[ℝ] E := bA.constr ℝ (fun i => (g ⟨i.val, hsA_sub i.property⟩ : E))
  let Q_lin : E →ₗ[ℝ] E := bB.constr ℝ (fun j => (q ⟨j.val, hsB_sub j.property⟩ : E))
  have hbA : ∀ i : sA, bA i = i.val := fun i => by simp [bA]
  have hbB : ∀ j : sB, bB j = j.val := fun j => by simp [bB]
  have hG_basis : ∀ i : sA, G_lin (bA i) = (g ⟨i.val, hsA_sub i.property⟩ : E) :=
    fun i => bA.constr_basis ℝ _ i
  have hQ_basis : ∀ j : sB, Q_lin (bB j) = (q ⟨j.val, hsB_sub j.property⟩ : E) :=
    fun j => bB.constr_basis ℝ _ j
  -- Show ⟪G_lin x, Q_lin y⟫ = ⟪x, y⟫ for all x, y ∈ E
  have hinner_GQ : ∀ x y : E, ⟪G_lin x, Q_lin y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    -- First prove for x = bA i, y = bB j
    have hbasis : ∀ (i : sA) (j : sB), ⟪G_lin (bA i), Q_lin (bB j)⟫_ℝ = ⟪bA i, bB j⟫_ℝ := by
      intro i j
      rw [hG_basis i, hQ_basis j, hbA i, hbB j]
      exact (hinner ⟨i.val, hsA_sub i.property⟩ ⟨j.val, hsB_sub j.property⟩).symm
    -- Extend to all y by bB.repr, then all x by bA.repr
    have hfix_x : ∀ (i : sA) (y : E), ⟪G_lin (bA i), Q_lin y⟫_ℝ = ⟪bA i, y⟫_ℝ := by
      intro i y
      rw [← bB.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
        map_sum, inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, inner_smul_right, inner_smul_right, hbasis i j]
    rw [← bA.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_left, hfix_x i y]
  -- Deduce G_lin and Q_lin are injective, hence bijective
  have hG_inj : Function.Injective G_lin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have horth : ∀ y : E, ⟪x, y⟫_ℝ = 0 := fun y => by
      rw [← hinner_GQ x y, LinearMap.mem_ker.mp hx, inner_zero_left]
    exact inner_self_eq_zero.mp (horth x)
  have hQ_inj : Function.Injective Q_lin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    have horth : ∀ x : E, ⟪x, y⟫_ℝ = 0 := fun x => by
      rw [← hinner_GQ x y, LinearMap.mem_ker.mp hy, inner_zero_right]
    exact inner_self_eq_zero.mp (horth y)
  let G : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective G_lin
    ⟨hG_inj, LinearMap.injective_iff_surjective.mp hG_inj⟩
  let Q : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective Q_lin
    ⟨hQ_inj, LinearMap.injective_iff_surjective.mp hQ_inj⟩
  -- Show G agrees with g on ALL a : A
  have hGa : ∀ a : A, G a = g a := by
    intro a
    apply ext_inner_right ℝ
    intro w
    rcases Q.surjective w with ⟨y, rfl⟩
    change ⟪G_lin a.val, Q_lin y⟫_ℝ = ⟪(g a : E), Q_lin y⟫_ℝ
    rw [hinner_GQ a.val y]
    -- Show ⟪a, y⟫ = ⟪g a, Q_lin y⟫ by expanding y in bB
    rw [← bB.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, inner_smul_right, inner_smul_right]
    rw [hQ_basis j, hbB j, hinner a ⟨j.val, hsB_sub j.property⟩]
  -- Show Q agrees with q on ALL b : B
  have hQb : ∀ b : B, Q b = q b := by
    intro b
    apply ext_inner_left ℝ
    intro w
    rcases G.surjective w with ⟨x, rfl⟩
    change ⟪G_lin x, Q_lin b.val⟫_ℝ = ⟪G_lin x, (q b : E)⟫_ℝ
    rw [hinner_GQ x b.val]
    rw [← bA.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_left]
    rw [hG_basis i, hbA i, hinner ⟨i.val, hsA_sub i.property⟩ b]
  refine ⟨G, Q, hGa, hQb, ?_⟩
  -- Show Q.toLinearMap = G.symm.toLinearMap.adjoint
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro x
  rw [LinearMap.adjoint_inner_right]
  have h1 : ⟪G.symm x, y⟫_ℝ = ⟪G_lin (G.symm x), Q_lin y⟫_ℝ := (hinner_GQ (G.symm x) y).symm
  have h2 : G_lin (G.symm x) = x := G.apply_symm_apply x
  rw [h2] at h1
  exact h1.symm

end OMA.P_arxiv_2501_03025

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_03025.main :=
  OMA.P_arxiv_2501_03025.solution
