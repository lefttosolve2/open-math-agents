import OMAStatements.S_mo_79646
import Mathlib

open Set OMA.S_mo_79646

private theorem polytope_closed (ι : Type*) [PartialOrder ι] :
    IsClosed (polytope ι) := by
  rw [show polytope ι =
      (⋂ i : ι, (fun x : ι → ℝ => x i) ⁻¹' Icc 0 1) ∩
        (⋂ i : ι, ⋂ j : ι, {x : ι → ℝ | i ≤ j → x i ≤ x j}) by
    ext x
    simp [polytope]]
  refine (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)).inter ?_
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  by_cases hij : i ≤ j
  · simpa only [hij, true_implies] using isClosed_le (continuous_apply i) (continuous_apply j)
  · simp [hij]

private theorem boundary_hyperplane {ι : Type*} [Fintype ι] [PartialOrder ι]
    {x : ι → ℝ} (hx : x ∈ frontier (polytope ι)) :
    (∃ i, x i = 0) ∨ (∃ i, x i = 1) ∨ ∃ i j, i < j ∧ x i = x j := by
  classical
  let U : Set (ι → ℝ) :=
    (⋂ i : ι, (fun y : ι → ℝ => y i) ⁻¹' Ioo 0 1) ∩
      (⋂ i : ι, ⋂ j : ι, {y : ι → ℝ | i < j → y i < y j})
  have hU : IsOpen U := by
    refine (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)).inter ?_
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hij : i < j
    · simpa only [hij, true_implies] using isOpen_lt (continuous_apply i) (continuous_apply j)
    · simp [hij]
  have hsub : U ⊆ polytope ι := by
    intro y hy
    simp only [U, mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq] at hy
    refine ⟨fun i => Ioo_subset_Icc_self (hy.1 i), fun i j hij => ?_⟩
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact (hy.2 i j hlt).le
    · exact le_rfl
  have hp := (polytope_closed ι).frontier_subset hx
  by_contra! h
  apply hx.2
  apply interior_maximal hsub hU
  simp only [U, mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq]
  exact ⟨fun i => ⟨lt_of_le_of_ne (hp.1 i).1 (Ne.symm (h.1 i)),
      lt_of_le_of_ne (hp.1 i).2 (h.2.1 i)⟩,
    fun i j hij => lt_of_le_of_ne (hp.2 i j hij.le) (h.2.2 i j hij)⟩

private theorem count_by_restriction {ι : Type*} [Fintype ι] {d k : ℕ}
    (hcard : Fintype.card ι = d + 1) (s : Set (ι → Fin k)) (i : ι)
    (h : ∀ a ∈ s, ∀ b ∈ s, (∀ j, j ≠ i → a j = b j) → a i = b i) :
    s.ncard ≤ k ^ d := by
  classical
  let restrict (a : ι → Fin k) (j : {j : ι // j ≠ i}) : Fin k := a j
  have hinj : InjOn restrict s := by
    intro a ha b hb hab
    have hagree (j : ι) (hj : j ≠ i) : a j = b j := congrFun hab ⟨j, hj⟩
    funext j
    by_cases hj : j = i
    · simpa only [hj] using h a ha b hb hagree
    · exact hagree j hj
  have hsize : Fintype.card {j : ι // j ≠ i} = d := by
    rw [Fintype.card_subtype_compl (· = i), Fintype.card_subtype_eq, hcard]
    simp
  simpa only [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    hsize] using ncard_le_ncard_of_injOn restrict (t := univ) (fun _ _ => mem_univ _) hinj

private theorem boundary_bound {ι : Type*} [Fintype ι] [PartialOrder ι] {d k : ℕ}
    (hcard : Fintype.card ι = d + 1) (hk : 0 < k) :
    ({a : ι → Fin k | (cell a ∩ frontier (polytope ι)).Nonempty}).ncard ≤
      (2 * (d + 1) + 3 * (d + 1) ^ 2) * k ^ d := by
  classical
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  -- A cell meeting a diagonal has grid indices differing by at most one in those coordinates.
  let faces : ι ⊕ (ι ⊕ (ι × ι × Fin 3)) → Set (ι → Fin k)
    | .inl i => {a | (a i : ℕ) = 0}
    | .inr (.inl i) => {a | (a i : ℕ) + 1 = k}
    | .inr (.inr (i, j, r)) => {a | i ≠ j ∧ (a i : ℕ) + (r : ℕ) = (a j : ℕ) + 1}
  have hcover : {a : ι → Fin k | (cell a ∩ frontier (polytope ι)).Nonempty} ⊆
      ⋃ p, faces p := by
    intro a ha
    obtain ⟨x, hcell, hfront⟩ := ha
    rcases boundary_hyperplane hfront with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hij, heq⟩
    · refine mem_iUnion_of_mem (.inl i) ?_
      change (a i : ℕ) = 0
      have h := (div_le_iff₀ hkR).1 (hcell i).1
      rw [hi, zero_mul] at h
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    · refine mem_iUnion_of_mem (.inr (.inl i)) ?_
      change (a i : ℕ) + 1 = k
      have h := (le_div_iff₀ hkR).1 (hcell i).2
      rw [hi, one_mul] at h
      exact le_antisymm (a i).isLt (by exact_mod_cast h)
    · have h₁ : (a i : ℕ) ≤ (a j : ℕ) + 1 := by
        have h := (hcell i).1
        rw [heq] at h
        exact_mod_cast (div_le_div_iff_of_pos_right hkR).1 (h.trans (hcell j).2)
      have h₂ : (a j : ℕ) ≤ (a i : ℕ) + 1 := by
        have h := (hcell j).1
        rw [← heq] at h
        exact_mod_cast (div_le_div_iff_of_pos_right hkR).1 (h.trans (hcell i).2)
      let r : Fin 3 := ⟨(a j : ℕ) + 1 - (a i : ℕ), by omega⟩
      refine mem_iUnion_of_mem (.inr (.inr (i, j, r))) ⟨hij.ne, ?_⟩
      dsimp [r]
      omega
  have hcount (p : ι ⊕ (ι ⊕ (ι × ι × Fin 3))) : (faces p).ncard ≤ k ^ d := by
    rcases p with i | (i | ⟨i, j, r⟩)
    · refine count_by_restriction hcard (faces (.inl i)) i fun a ha b hb _ => ?_
      exact Fin.val_inj.mp ((show (a i : ℕ) = 0 from ha).trans hb.symm)
    · refine count_by_restriction hcard (faces (.inr (.inl i))) i fun a ha b hb _ => ?_
      change (a i : ℕ) + 1 = k at ha
      change (b i : ℕ) + 1 = k at hb
      exact Fin.val_inj.mp (by omega)
    · refine count_by_restriction hcard (faces (.inr (.inr (i, j, r)))) i
        fun a ha b hb hagree => ?_
      change i ≠ j ∧ (a i : ℕ) + (r : ℕ) = (a j : ℕ) + 1 at ha
      change i ≠ j ∧ (b i : ℕ) + (r : ℕ) = (b j : ℕ) + 1 at hb
      apply Fin.val_inj.mp
      have hj := congrArg Fin.val (hagree j ha.1.symm)
      omega
  calc
    _ ≤ (⋃ p, faces p).ncard := ncard_mono hcover
    _ ≤ ∑ p, (faces p).ncard := ncard_iUnion_le_of_fintype faces
    _ ≤ ∑ _p : ι ⊕ (ι ⊕ (ι × ι × Fin 3)), k ^ d :=
      Finset.sum_le_sum fun p _ => hcount p
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, hcard, nsmul_eq_mul, Nat.cast_id]
      ring

private theorem contained_bound {ι : Type*} [Fintype ι] [PartialOrder ι] {d k : ℕ}
    (hcard : Fintype.card ι = d + 1) (hk : 0 < k) :
    (k / (d + 1)) ^ (d + 1) ≤ ({a : ι → Fin k | cell a ⊆ polytope ι}).ncard := by
  classical
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let _ : Fintype (LinearExtension ι) := ‹Fintype ι›
  let e := (Fintype.orderIsoFinOfCardEq (LinearExtension ι) hcard).symm
  let rank (i : ι) : Fin (d + 1) := e (toLinearExtension i)
  have hrank : StrictMono rank := by
    intro i j hij
    exact e.strictMono (lt_of_le_of_ne (toLinearExtension.monotone hij.le)
      (show toLinearExtension i ≠ toLinearExtension j from hij.ne))
  -- Each coordinate uses a block of consecutive grid indices in extension order.
  let m := k / (d + 1)
  have hblock (u : ι → Fin m) (i : ι) :
      (rank i : ℕ) * m + (u i : ℕ) + 1 ≤ ((rank i : ℕ) + 1) * m := by
    rw [Nat.add_mul, one_mul]
    have hi := (u i).isLt
    omega
  let boxes (u : ι → Fin m) (i : ι) : Fin k :=
    ⟨(rank i : ℕ) * m + (u i : ℕ), by
      calc
        _ < ((rank i : ℕ) + 1) * m := Nat.lt_of_succ_le (hblock u i)
        _ ≤ (d + 1) * m := Nat.mul_le_mul_right m (rank i).isLt
        _ ≤ k := by simpa [m, Nat.mul_comm] using Nat.div_mul_le_self k (d + 1)⟩
  have hinj : Function.Injective boxes := by
    intro u v huv
    funext i
    apply Fin.val_inj.mp
    have h := congrArg Fin.val (congrFun huv i)
    change (rank i : ℕ) * m + (u i : ℕ) = (rank i : ℕ) * m + (v i : ℕ) at h
    exact Nat.add_left_cancel h
  have hcontain (u : ι → Fin m) : cell (boxes u) ⊆ polytope ι := by
    intro x hx
    constructor
    · intro i
      refine ⟨(div_nonneg (Nat.cast_nonneg _) hkR.le).trans (hx i).1, (hx i).2.trans ?_⟩
      apply (div_le_iff₀ hkR).2
      rw [one_mul]
      exact_mod_cast (show (boxes u i : ℕ) + 1 ≤ k from (boxes u i).isLt)
    · intro i j hij
      rcases lt_or_eq_of_le hij with hlt | rfl
      · have hindex : (boxes u i : ℕ) + 1 ≤ (boxes u j : ℕ) := by
          calc
            _ ≤ ((rank i : ℕ) + 1) * m := hblock u i
            _ ≤ (rank j : ℕ) * m := Nat.mul_le_mul_right m (hrank hlt)
            _ ≤ _ := Nat.le_add_right _ _
        exact (hx i).2.trans
          (((div_le_div_iff_of_pos_right hkR).2 (by exact_mod_cast hindex)).trans (hx j).1)
      · exact le_rfl
  have hsize : (range boxes).ncard = m ^ (d + 1) := by
    rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, hcard]
  rw [← hsize]
  exact ncard_mono (by rintro _ ⟨u, rfl⟩; exact hcontain u)

theorem OMA.solution : type_of% @OMA.S_mo_79646.main := by
  intro ι _ _ d k hcard hk
  exact ⟨boundary_bound hcard hk, contained_bound hcard hk⟩
