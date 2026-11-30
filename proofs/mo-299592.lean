import OMAStatements.S_mo_299592
import Mathlib

open Module.End Polynomial
open scoped BigOperators

private noncomputable def quotientPullback {G : Type*} [Group G] (N : Subgroup G) :
    (G ⧸ N → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun f x := f (QuotientGroup.mk x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def average {G : Type*} [Group G] (N : Subgroup G) [Fintype N] :
    Module.End ℂ (G → ℂ) where
  toFun f x := (Fintype.card N : ℂ)⁻¹ * ∑ n : N, f (n * x)
  map_add' f g := by
    funext x
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    funext x
    simp [Finset.mul_sum, mul_left_comm]

private theorem average_apply {G : Type*} [Group G] (N : Subgroup G) [Fintype N]
    (f : G → ℂ) (x : G) :
    average N f x = (Fintype.card N : ℂ)⁻¹ * ∑ n : N, f (n * x) := rfl

private theorem average_invariant {G : Type*} [Group G] (N : Subgroup G) [Fintype N]
    (f : G → ℂ) (n : N) (x : G) : average N f (n * x) = average N f x := by
  simp only [average_apply]
  congr 1
  calc
    _ = ∑ m : N, f (((Equiv.mulRight n m : N) : G) * x) := by
      apply Finset.sum_congr rfl
      intro m _
      change f ((m : G) * (n * x)) = f (((m * n : N) : G) * x)
      rw [Subgroup.coe_mul, mul_assoc]
    _ = _ := Equiv.sum_comp (Equiv.mulRight n) (fun m : N => f (m * x))

private theorem average_fixed_iff {G : Type*} [Group G] (N : Subgroup G) [Fintype N]
    {f : G → ℂ} : average N f = f ↔ ∀ (n : N) (x : G), f (n * x) = f x := by
  constructor
  · intro h n x
    simpa only [h] using average_invariant N f n x
  · intro h
    have hcard : (Fintype.card N : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    funext x
    simp [average_apply, h, nsmul_eq_mul, hcard]

private theorem average_commute {G : Type*} [Group G] (N K : Subgroup G)
    [N.Normal] [Fintype N] [Fintype K] : Commute (average N) (average K) := by
  apply LinearMap.ext
  intro f
  funext x
  change average N (average K f) x = average K (average N f) x
  simp only [average_apply, ← Finset.mul_sum, ← mul_assoc]
  rw [mul_comm ((Fintype.card N : ℂ)⁻¹), Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  let e := (MulAut.conjNormal (H := N) (k : G)).toEquiv
  calc
    _ = ∑ n : N, f ((e n : G) * (k * x)) := by
      apply Finset.sum_congr rfl
      intro n _
      simp [e, mul_assoc]
    _ = _ := by
      simpa only [← mul_assoc] using Equiv.sum_comp e (fun n : N => f (n * (k * x)))

private theorem average_range {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] [Fintype N] : (average N).eigenspace 1 = LinearMap.range (quotientPullback N) := by
  classical
  ext f
  rw [mem_eigenspace_iff, one_smul, average_fixed_iff]
  constructor
  · intro hf
    let mk : G → G ⧸ N := QuotientGroup.mk
    have hs : Function.Surjective mk := QuotientGroup.mk_surjective
    refine ⟨fun x => f (Function.surjInv hs x), ?_⟩
    funext x
    let y := Function.surjInv hs (mk x)
    have hy : mk y = mk x := Function.surjInv_eq hs _
    have hn : y / x ∈ N := QuotientGroup.eq_iff_div_mem.mp hy
    simpa [quotientPullback, mk, y, div_eq_mul_inv] using hf ⟨y / x, hn⟩ x
  · rintro ⟨g, rfl⟩ n x
    change g (QuotientGroup.mk ((n : G) * x)) = g (QuotientGroup.mk x)
    congr 1
    exact QuotientGroup.eq_iff_div_mem.mpr (by simp [n.property])

private theorem average_semisimple {G : Type*} [Group G] (N : Subgroup G) [Fintype N] :
    (average N).IsSemisimple := by
  have hid : average N * average N = average N := by
    ext f x
    exact congrFun (average_fixed_iff N |>.2 (average_invariant N f)) x
  apply isSemisimple_of_squarefree_aeval_eq_zero (p := (X - C (0 : ℂ)) * (X - C 1))
  · exact (separable_X_sub_C.mul separable_X_sub_C
      (isCoprime_X_sub_C_of_isUnit_sub (by norm_num))).squarefree
  · simp [mul_sub, hid]

private theorem average_order {G : Type*} [Group G] (N K : Subgroup G)
    [N.Normal] [K.Normal] [Fintype N] [Fintype K] :
    (average N).eigenspace 1 ≤ (average K).eigenspace 1 ↔ K ≤ N := by
  classical
  simp_rw [SetLike.le_def, mem_eigenspace_iff, one_smul, average_fixed_iff]
  constructor
  · intro h k hk
    let f (x : G) : ℂ := if QuotientGroup.mk (s := N) x = 1 then 1 else 0
    have hf (n : N) (x : G) : f (n * x) = f x := by
      have he : QuotientGroup.mk (s := N) ((n : G) * x) = QuotientGroup.mk x :=
        QuotientGroup.eq_iff_div_mem.mpr (by simp [n.property])
      simp only [f, he]
    have he := h hf ⟨k, hk⟩ 1
    by_contra hnot
    simp [f, QuotientGroup.eq_one_iff, hnot] at he
  · intro h f hf n x
    exact hf ⟨n, h n.property⟩ x

private theorem average_finrank {G : Type*} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] [Fintype N] : Module.finrank ℂ ((average N).eigenspace 1) = Nat.card (G ⧸ N) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ N)
  rw [average_range]
  have hi : Function.Injective (quotientPullback N) := by
    intro f g h
    funext x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective (s := N) x
    exact congrFun h y
  rw [(LinearEquiv.ofInjective (quotientPullback N) hi).symm.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

theorem OMA.solution : type_of% @OMA.S_mo_299592.main := by
  classical
  intro G _ _
  let _ : Fintype G := Fintype.ofFinite G
  let I := {N : Subgroup G // N.Normal}
  let P (N : I) : Module.End ℂ (G → ℂ) := average N.1
  let W (N : I) := (P N).eigenspace 1
  -- Averaging over normal subgroups gives commuting projections onto the quotient function spaces.
  have hss (N : I) : (P N).IsSemisimple := average_semisimple N.1
  have hcomm : Pairwise (fun N K : I => Commute (P N) (P K)) := by
    intro N K _
    let _ : N.1.Normal := N.2
    exact average_commute N.1 K.1
  have htop : (⨆ c : I → ℂ, ⨅ N : I, (P N).eigenspace (c N)) = ⊤ := by
    simp_rw [← fun N μ => (hss N).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ]
    exact iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute P
      hcomm (fun N => iSup_maxGenEigenspace_eq_top (P N))
  -- Take a common eigenbasis and keep the vectors fixed by each averaging projection.
  let S : Set (G → ℂ) := {v | ∀ N : I, ∃ c : ℂ, P N v = c • v}
  have hspan : ⊤ ≤ Submodule.span ℂ S := by
    rw [← htop]
    refine iSup_le fun c v hv => Submodule.subset_span ?_
    exact fun N => ⟨c N, mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv N)⟩
  let B := Module.Basis.ofSpan hspan
  let J := {v : G → ℂ // v ∈ (linearIndepOn_empty ℂ id).extend (Set.empty_subset S)}
  have hfinite : Finite J := Module.Finite.finite_basis B
  let _ : Fintype J := Fintype.ofFinite J
  let b := B.reindex (Fintype.equivFin J)
  have hb (i : Fin (Fintype.card J)) : b i ∈ S :=
    Module.Basis.ofSpan_subset hspan ⟨(Fintype.equivFin J).symm i, by simp [b, B]⟩
  let f (N : I) := Finset.univ.filter (fun i => b i ∈ W N)
  have hf (N : I) (i : Fin (Fintype.card J)) : i ∈ f N ↔ b i ∈ W N := by simp [f]
  have hw (N : I) : W N = Submodule.span ℂ (Set.range (fun i : f N => b i)) := by
    apply le_antisymm
    · intro v hv
      have hv' : P N v = v := by simpa [W, mem_eigenspace_iff] using hv
      rw [← hv', ← b.sum_repr v, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      apply Submodule.smul_mem
      obtain ⟨c, hc⟩ := hb i N
      have hinv : P N (P N (b i)) = P N (b i) :=
        (average_fixed_iff N.1).2 (average_invariant N.1 (b i))
      by_cases hz : c = 0
      · simp [hc, hz]
      · have heig : P N (b i) = b i := by
          apply (smul_right_injective (G → ℂ) hz)
          calc
            c • P N (b i) = P N (c • b i) := (map_smul _ _ _).symm
            _ = P N (b i) := by rw [← hc, hinv]
            _ = c • b i := hc
        rw [heig]
        have hi : i ∈ f N := (hf N i).2 (by simpa [W, mem_eigenspace_iff] using heig)
        exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      exact (hf N i).1 hi
  refine ⟨Fin (Fintype.card J), f, ?_, ?_⟩
  · intro N K
    let _ : N.1.Normal := N.2
    let _ : K.1.Normal := K.2
    rw [← average_order N.1 K.1]
    change f N ⊆ f K ↔ W N ≤ W K
    constructor
    · intro h
      rw [hw N]
      exact Submodule.span_le.mpr (by rintro _ ⟨⟨i, hi⟩, rfl⟩; exact (hf K i).1 (h hi))
    · exact fun h i hi => (hf K i).2 (h ((hf N i).1 hi))
  · intro N
    let _ : N.1.Normal := N.2
    rw [← average_finrank N.1]
    change (f N).card = Module.finrank ℂ (W N)
    rw [hw]
    symm
    simpa using (finrank_span_eq_card (b := fun i : f N => b i)
      (b.linearIndependent.comp _ Subtype.val_injective))
