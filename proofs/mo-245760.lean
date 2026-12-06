import OMAStatements.S_mo_245760

open scoped BigOperators TensorProduct LieAlgebra Matrix
open OMA.S_mo_245760

namespace OMA.P_mo_245760

private def eW {n : ℕ} (i : Fin n) : W n := Pi.single i 1

private def dW {n : ℕ} (i : Fin n) : Module.Dual ℂ (W n) := dualDot n (eW i)

private lemma dW_apply {n : ℕ} (i j : Fin n) :
    dW i (eW j) = if i = j then 1 else 0 := by
  simp only [dW, dualDot, eW, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [h]
    · simp [hk]

private def prodW {n : ℕ} (L : List (Fin n)) : S n :=
  (L.map (fun i => ExteriorAlgebra.ι ℂ (eW i))).prod

private def listOf {n : ℕ} (K : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (· ∈ K)

private def basisS {n : ℕ} (K : Finset (Fin n)) : S n :=
  prodW (listOf K)

private lemma ι_W_add_swap {n : ℕ} (u v : W n) :
    ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v +
      ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ u = 0 := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap]
  simp [QuadraticMap.polar]

private lemma ι_W_swap {n : ℕ} (u v : W n) :
    ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v =
      - (ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ u) :=
  eq_neg_of_add_eq_zero_left (ι_W_add_swap u v)

private lemma prodW_nil {n : ℕ} : prodW ([] : List (Fin n)) = 1 := rfl

private lemma prodW_cons {n : ℕ} (i : Fin n) (L : List (Fin n)) :
    prodW (i :: L) = ExteriorAlgebra.ι ℂ (eW i) * prodW L := rfl

private lemma prodW_append {n : ℕ} (L₁ L₂ : List (Fin n)) :
    prodW (L₁ ++ L₂) = prodW L₁ * prodW L₂ := by
  simp [prodW, List.map_append, List.prod_append]

private lemma prodW_eq_ιMulti {n : ℕ} (L : List (Fin n)) :
    prodW L = ExteriorAlgebra.ιMulti ℂ L.length (fun j => eW (L[j])) := by
  rw [ExteriorAlgebra.ιMulti_apply, prodW]
  congr 1
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp

private lemma ι_mul_prodW_mem {n : ℕ} (i : Fin n) (L : List (Fin n)) (hi : i ∈ L) :
    ExteriorAlgebra.ι ℂ (eW i) * prodW L = 0 := by
  induction L with
  | nil => simp at hi
  | cons j L' ih =>
    rw [prodW_cons, ← mul_assoc]
    rcases List.mem_cons.mp hi with rfl | hi'
    · rw [ExteriorAlgebra.ι_sq_zero, zero_mul]
    · rw [ι_W_swap (eW i) (eW j), neg_mul, mul_assoc, ih hi', mul_zero, neg_zero]

private lemma prodW_mul_ι_mem {n : ℕ} (L : List (Fin n)) (i : Fin n) (hi : i ∈ L) :
    prodW L * ExteriorAlgebra.ι ℂ (eW i) = 0 := by
  have hsand : ∀ L' : List (Fin n),
      ExteriorAlgebra.ι ℂ (eW i) * (prodW L' * ExteriorAlgebra.ι ℂ (eW i)) = 0 := by
    intro L'
    induction L' with
    | nil => simp [prodW]
    | cons k L'' ih' =>
      rw [prodW_cons, mul_assoc, ← mul_assoc (ExteriorAlgebra.ι ℂ (eW i)),
        ι_W_swap (eW i) (eW k), neg_mul, mul_assoc, ih', mul_zero, neg_zero]
  induction L with
  | nil => simp at hi
  | cons j L' ih =>
    rw [prodW_cons, mul_assoc]
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact hsand L'
    · rw [ih hi', mul_zero]

private lemma prodW_mul_prodW_not_disjoint {n : ℕ} (L₁ L₂ : List (Fin n))
    (h : ¬ Disjoint L₁.toFinset L₂.toFinset) :
    prodW L₁ * prodW L₂ = 0 := by
  induction L₂ generalizing L₁ with
  | nil => simp at h
  | cons j L₂' ih =>
    rw [prodW_cons, ← mul_assoc]
    by_cases hj : j ∈ L₁
    · rw [prodW_mul_ι_mem L₁ j hj, zero_mul]
    · have hd : ¬ Disjoint (L₁ ++ [j]).toFinset L₂'.toFinset := by
        intro hd'
        apply h
        rw [Finset.disjoint_left] at hd' ⊢
        intro x hx hx2
        rcases List.mem_cons.mp (List.mem_toFinset.mp hx2) with rfl | hx2'
        · exact hj (List.mem_toFinset.mp hx)
        · exact hd' (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))
            (List.mem_toFinset.mpr hx2')
      have heq : prodW L₁ * ExteriorAlgebra.ι ℂ (eW j) = prodW (L₁ ++ [j]) := by
        rw [prodW_append]; simp [prodW]
      rw [heq]
      exact ih (L₁ ++ [j]) hd

private def insertSorted {n : ℕ} (i : Fin n) : List (Fin n) → List (Fin n)
  | [] => [i]
  | j :: L => if i < j then i :: j :: L else if i = j then j :: L else j :: insertSorted i L

private lemma mem_insertSorted {n : ℕ} (i x : Fin n) (L : List (Fin n)) :
    x ∈ insertSorted i L ↔ x = i ∨ x ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons j L' ih =>
    dsimp only [insertSorted]
    split_ifs with h1 h2
    · simp [List.mem_cons]
    · subst h2; simp [List.mem_cons]
    · simp only [List.mem_cons, ih]; tauto

private lemma pairwise_insertSorted {n : ℕ} (i : Fin n) {L : List (Fin n)}
    (hL : L.Pairwise (· < ·)) (hi : i ∉ L) :
    (insertSorted i L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [insertSorted]
  | cons j L' ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [List.pairwise_cons] at hL
    dsimp only [insertSorted]
    split_ifs with h1 h2
    · rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hL⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h1
      · exact h1.trans (hL.1 x hx')
    · exact (hi.1 h2).elim
    · have hji : j < i := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih hL.2 hi.2⟩
      rcases (mem_insertSorted i x L').mp hx with rfl | hx'
      · exact hji
      · exact hL.1 x hx'

private lemma pairwise_lt_ext {α : Type*} [LinearOrder α] :
    ∀ {L₁ L₂ : List α}, L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: L₂, _, _, h => by
    have := (h b).mpr (List.mem_cons_self ..)
    simp at this
  | a :: L₁, [], _, _, h => by
    have := (h a).mp (List.mem_cons_self ..)
    simp at this
  | a :: L₁, b :: L₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      have ha : a ∈ b :: L₂ := (h a).mp (List.mem_cons_self ..)
      have hb : b ∈ a :: L₁ := (h b).mpr (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with hba | hb'
        · exact hba.symm
        · exact absurd ((h₂.1 a ha').trans (h₁.1 b hb')) (lt_irrefl b)
    subst hab
    congr 1
    refine pairwise_lt_ext h₁.2 h₂.2 fun x => ?_
    have hx := h x
    simp only [List.mem_cons] at hx
    constructor
    · intro hx1
      have hne : x ≠ a := ne_of_gt (h₁.1 x hx1)
      rcases hx.mp (Or.inr hx1) with rfl | hx2
      · exact absurd rfl hne
      · exact hx2
    · intro hx2
      have hne : x ≠ a := ne_of_gt (h₂.1 x hx2)
      rcases hx.mpr (Or.inr hx2) with rfl | hx1
      · exact absurd rfl hne
      · exact hx1

private lemma listOf_pairwise {n : ℕ} (K : Finset (Fin n)) :
    (listOf K).Pairwise (· < ·) := by
  unfold listOf
  exact List.Pairwise.filter _ (List.pairwise_lt_finRange n)

private lemma mem_listOf {n : ℕ} (K : Finset (Fin n)) (i : Fin n) :
    i ∈ listOf K ↔ i ∈ K := by
  simp [listOf, List.mem_finRange]

private lemma listOf_nodup {n : ℕ} (K : Finset (Fin n)) : (listOf K).Nodup :=
  (listOf_pairwise K).imp (fun {_ _} h => ne_of_lt h)

private lemma listOf_length {n : ℕ} (K : Finset (Fin n)) : (listOf K).length = K.card := by
  rw [← List.toFinset_card_of_nodup (listOf_nodup K)]
  congr 1
  ext x
  simp [mem_listOf]

private lemma listOf_insert {n : ℕ} (i : Fin n) (K : Finset (Fin n)) (hi : i ∉ K) :
    listOf (insert i K) = insertSorted i (listOf K) := by
  refine pairwise_lt_ext (listOf_pairwise _)
    (pairwise_insertSorted i (listOf_pairwise K) (by simpa [mem_listOf] using hi)) fun x => ?_
  simp only [mem_listOf, Finset.mem_insert, mem_insertSorted]

private lemma listOf_erase {n : ℕ} (i : Fin n) (K : Finset (Fin n)) :
    listOf (K.erase i) = (listOf K).erase i := by
  refine pairwise_lt_ext (listOf_pairwise _) ((listOf_pairwise K).sublist List.erase_sublist)
    fun x => ?_
  rw [mem_listOf, Finset.mem_erase, (listOf_nodup K).mem_erase_iff, mem_listOf]

private lemma ι_mul_prodW_sorted {n : ℕ} (i : Fin n) {L : List (Fin n)}
    (hL : L.Pairwise (· < ·)) (hi : i ∉ L) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      ExteriorAlgebra.ι ℂ (eW i) * prodW L = s • prodW (insertSorted i L) := by
  induction L with
  | nil =>
    exact ⟨1, Or.inl rfl, by simp [insertSorted, prodW]⟩
  | cons j L' ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [List.pairwise_cons] at hL
    obtain ⟨s, hs, ih'⟩ := ih hL.2 hi.2
    dsimp only [insertSorted]
    split_ifs with h1 h2
    · exact ⟨1, Or.inl rfl, by simp [prodW]⟩
    · exact (hi.1 h2).elim
    · refine ⟨-s, by rcases hs with rfl | rfl <;> simp, ?_⟩
      rw [prodW_cons, prodW_cons, ← mul_assoc, ι_W_swap (eW i) (eW j), neg_mul, mul_assoc, ih',
        mul_smul_comm, ← neg_smul]

private lemma ι_mul_basisS {n : ℕ} (i : Fin n) (K : Finset (Fin n)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      ExteriorAlgebra.ι ℂ (eW i) * basisS K =
        if i ∈ K then 0 else s • basisS (insert i K) := by
  by_cases hi : i ∈ K
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [if_pos hi]
    exact ι_mul_prodW_mem i (listOf K) ((mem_listOf K i).mpr hi)
  · obtain ⟨s, hs, h⟩ := ι_mul_prodW_sorted i (listOf_pairwise K) (by simpa [mem_listOf] using hi)
    refine ⟨s, hs, ?_⟩
    rw [if_neg hi]
    unfold basisS
    rw [h, listOf_insert i K hi]

private lemma span_basisS {n : ℕ} :
    Submodule.span ℂ (Set.range (basisS (n := n))) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    refine Submodule.smul_mem _ r (Submodule.subset_span ⟨∅, ?_⟩)
    simp [basisS, listOf, prodW]
  | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
  | ι_mul y w hy =>
    have hy' : y ∈ Submodule.span ℂ (Set.range (basisS (n := n))) := hy trivial
    have hw : w = ∑ i : Fin n, w i • eW i := by
      ext j
      simp [eW, Pi.single_apply]
    rw [hw, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, smul_mul_assoc]
    refine Submodule.smul_mem _ (w i) ?_
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hy'
    rintro z ⟨K, rfl⟩
    obtain ⟨s, _, hs⟩ := ι_mul_basisS i K
    rw [hs]
    split_ifs
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ s (Submodule.subset_span ⟨insert i K, rfl⟩)

private noncomputable def basisSEquiv {n : ℕ} :
    Module.Basis (Finset (Fin n)) ℂ (S n) :=
  let bW := Pi.basisFun ℂ (Fin n)
  have hfin : Module.finrank ℂ (S n) = Fintype.card (Finset (Fin n)) := by
    rw [Module.finrank_eq_card_basis bW.ExteriorAlgebra]
  basisOfTopLeSpanOfCardEqFinrank basisS span_basisS.ge hfin.symm

private lemma basisSEquiv_apply {n : ℕ} (K : Finset (Fin n)) :
    basisSEquiv K = basisS K := by
  simp [basisSEquiv]

private lemma finrank_S {n : ℕ} : Module.finrank ℂ (S n) = 2 ^ n := by
  rw [Module.finrank_eq_card_basis (basisSEquiv (n := n)), Fintype.card_finset, Fintype.card_fin]

private lemma finrank_Clifford {n : ℕ} :
    Module.finrank ℂ (CliffordAlgebra (Q n)) = 2 ^ (2 * n) := by
  classical
  let _ : LinearOrder (Fin n ⊕ Fin n) := linearOrderOfSTO WellOrderingRel
  let bV := (Pi.basisFun ℂ (Fin n ⊕ Fin n)).ExteriorAlgebra
  rw [(CliffordAlgebra.equivExterior (Q n)).finrank_eq, Module.finrank_eq_card_basis bV,
    Fintype.card_finset, Fintype.card_sum, Fintype.card_fin, two_mul]

private lemma contract_prodW_notMem {n : ℕ} (i : Fin n) {L : List (Fin n)} (hi : i ∉ L) :
    CliffordAlgebra.contractLeft (dW i) (prodW L) = 0 := by
  induction L with
  | nil => simp [prodW]
  | cons j L' ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [prodW_cons, CliffordAlgebra.contractLeft_ι_mul, dW_apply, if_neg hi.1,
      zero_smul, zero_sub, ih hi.2, mul_zero, neg_zero]

private lemma contract_prodW_nodup {n : ℕ} (i : Fin n) {L : List (Fin n)} (hL : L.Nodup) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      CliffordAlgebra.contractLeft (dW i) (prodW L) =
        if i ∈ L then s • prodW (L.erase i) else 0 := by
  induction L with
  | nil => exact ⟨1, Or.inl rfl, by simp [prodW]⟩
  | cons j L' ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨s, hs, ih'⟩ := ih hL.2
    rw [prodW_cons, CliffordAlgebra.contractLeft_ι_mul]
    by_cases hij : i = j
    · subst hij
      rw [dW_apply, if_pos rfl, one_smul, contract_prodW_notMem i hL.1, mul_zero, sub_zero]
      exact ⟨1, Or.inl rfl, by simp⟩
    · rw [dW_apply, if_neg hij, zero_smul, zero_sub, ih']
      by_cases hi' : i ∈ L'
      · refine ⟨-s, by rcases hs with rfl | rfl <;> simp, ?_⟩
        rw [if_pos hi']
        have hmem : i ∈ j :: L' := List.mem_cons_of_mem _ hi'
        have her : (j :: L').erase i = j :: L'.erase i := by
          rw [List.erase_cons]
          simp [Ne.symm hij]
        rw [if_pos hmem, her, mul_smul_comm, ← neg_smul, prodW_cons]
      · refine ⟨1, Or.inl rfl, ?_⟩
        have hmem : ¬ i ∈ j :: L' := by simp [hij, hi']
        rw [if_neg hi', mul_zero, neg_zero, if_neg hmem]

private lemma contract_basisS {n : ℕ} (i : Fin n) (K : Finset (Fin n)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      CliffordAlgebra.contractLeft (dW i) (basisS K) =
        if i ∈ K then s • basisS (K.erase i) else 0 := by
  obtain ⟨s, hs, h⟩ := contract_prodW_nodup i (listOf_nodup K)
  refine ⟨s, hs, ?_⟩
  unfold basisS
  rw [h, ← listOf_erase i K]
  simp only [mem_listOf]

private def vacStep {n : ℕ} (i : Fin n) : CliffordAlgebra (Q n) :=
  CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr i)) *
    CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inl i))

private lemma cliffAction_inl {n : ℕ} (i : Fin n) (s : S n) :
    cliffAction n (CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inl i))) s =
      ExteriorAlgebra.ι ℂ (eW i) * s := by
  simp only [cliffAction, CliffordAlgebra.lift_ι_apply, cliffVec, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.add_apply, LinearMap.mulLeft_apply]
  have h1 : (fun j => stdBasis n (Sum.inl i) (Sum.inl j)) = eW i := by
    ext j; simp [stdBasis, eW, Pi.single_apply]
  have h2 : (fun j => stdBasis n (Sum.inl i) (Sum.inr j)) = 0 := by
    ext j; simp [stdBasis]
  rw [h1, h2, map_zero, map_zero, LinearMap.zero_apply, add_zero]

private lemma cliffAction_inr {n : ℕ} (i : Fin n) (s : S n) :
    cliffAction n (CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr i))) s =
      CliffordAlgebra.contractLeft (dW i) s := by
  simp only [cliffAction, CliffordAlgebra.lift_ι_apply, cliffVec, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.add_apply, LinearMap.mulLeft_apply]
  have h1 : (fun j => stdBasis n (Sum.inr i) (Sum.inl j)) = 0 := by
    ext j; simp [stdBasis]
  have h2 : (fun j => stdBasis n (Sum.inr i) (Sum.inr j)) = eW i := by
    ext j; simp [stdBasis, eW, Pi.single_apply]
  rw [h1, h2, map_zero, zero_mul, zero_add]
  rfl

private lemma cliffAction_vacStep {n : ℕ} (i : Fin n) (K : Finset (Fin n)) :
    cliffAction n (vacStep i) (basisS K) = if i ∈ K then 0 else basisS K := by
  rw [vacStep, map_mul, Module.End.mul_apply, cliffAction_inl, cliffAction_inr]
  by_cases hi : i ∈ K
  · rw [if_pos hi]
    obtain ⟨_, _, h⟩ := ι_mul_basisS i K
    rw [if_pos hi] at h
    rw [h, map_zero]
  · rw [if_neg hi, CliffordAlgebra.contractLeft_ι_mul, dW_apply, if_pos rfl, one_smul]
    have h0 : CliffordAlgebra.contractLeft (dW i) (basisS K) = 0 := by
      obtain ⟨_, _, hc⟩ := contract_basisS i K
      rw [if_neg hi] at hc
      exact hc
    rw [h0, mul_zero, sub_zero]

private def vacProj (n : ℕ) : CliffordAlgebra (Q n) :=
  ((List.finRange n).map vacStep).prod

private lemma cliffAction_vacProj_aux {n : ℕ} (L : List (Fin n)) (K : Finset (Fin n)) :
    cliffAction n ((L.map vacStep).prod) (basisS K) =
      if Disjoint L.toFinset K then basisS K else 0 := by
  induction L with
  | nil => simp
  | cons i L' ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih]
    by_cases hd : Disjoint L'.toFinset K
    · rw [if_pos hd, cliffAction_vacStep]
      by_cases hi : i ∈ K
      · rw [if_pos hi, if_neg (by simp [Finset.disjoint_insert_left, hi])]
      · rw [if_neg hi, if_pos (by simp [Finset.disjoint_insert_left, hi, hd])]
    · rw [if_neg hd, map_zero, if_neg]
      intro h
      exact hd (Disjoint.mono_left (by simp) h)

private lemma cliffAction_vacProj {n : ℕ} (K : Finset (Fin n)) :
    cliffAction n (vacProj n) (basisS K) = if K = ∅ then basisS ∅ else 0 := by
  rw [vacProj, cliffAction_vacProj_aux]
  have htop : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  rw [htop]
  by_cases hK : K = ∅
  · subst hK; simp
  · rw [if_neg hK, if_neg]
    intro hd
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hK
    exact Finset.disjoint_left.mp hd (Finset.mem_univ i) hi

private def cliffEList {n : ℕ} (L : List (Fin n)) : CliffordAlgebra (Q n) :=
  (L.map (fun i => CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inl i)))).prod

private def cliffFList {n : ℕ} (L : List (Fin n)) : CliffordAlgebra (Q n) :=
  (L.map (fun i => CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr i)))).prod

private lemma cliffAction_cliffEList {n : ℕ} (L : List (Fin n)) (s : S n) :
    cliffAction n (cliffEList L) s = prodW L * s := by
  induction L generalizing s with
  | nil => simp [cliffEList, prodW]
  | cons i L' ih =>
    unfold cliffEList at ih ⊢
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply,
      cliffAction_inl, ih, prodW_cons, mul_assoc]

private lemma cliffAction_cliffFList {n : ℕ} (L : List (Fin n)) (hL : L.Nodup)
    (K : Finset (Fin n)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      cliffAction n (cliffFList L) (basisS K) =
        if L.toFinset ⊆ K then s • basisS (K \ L.toFinset) else 0 := by
  induction L with
  | nil =>
    exact ⟨1, Or.inl rfl, by simp [cliffFList]⟩
  | cons i L' ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨s, hs, ih'⟩ := ih hL.2
    unfold cliffFList at ih' ⊢
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, cliffAction_inr, ih']
    by_cases hsub : L'.toFinset ⊆ K
    · rw [if_pos hsub, map_smul]
      obtain ⟨s', hs', hcon⟩ := contract_basisS i (K \ L'.toFinset)
      rw [hcon]
      by_cases hi : i ∈ K \ L'.toFinset
      · have hiK : i ∈ K := (Finset.mem_sdiff.mp hi).1
        refine ⟨s * s', by rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp, ?_⟩
        have hsdiff : (K \ L'.toFinset).erase i = K \ (i :: L').toFinset := by
          ext x; simp; tauto
        rw [if_pos hi, if_pos (by simp [Finset.insert_subset_iff, hiK, hsub]), smul_smul, hsdiff]
      · have hiK : ¬ i ∈ K := fun h => hi (Finset.mem_sdiff.mpr ⟨h, by simpa using hL.1⟩)
        refine ⟨1, Or.inl rfl, ?_⟩
        rw [if_neg hi, if_neg (by simp [Finset.insert_subset_iff, hiK]), smul_zero]
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [if_neg hsub, map_zero, if_neg]
      intro h
      exact hsub (Finset.Subset.trans (by simp) h)

private lemma cliffAction_bijective (n : ℕ) : Function.Bijective (cliffAction n) := by
  classical
  have _ : Module.Finite ℂ (S n) := Module.Finite.of_basis (basisSEquiv (n := n))
  have _ : Module.Finite ℂ (CliffordAlgebra (Q n)) := by
    let _ : LinearOrder (Fin n ⊕ Fin n) := linearOrderOfSTO WellOrderingRel
    have _ : Module.Finite ℂ (ExteriorAlgebra ℂ (V n)) :=
      Module.Finite.of_basis (Pi.basisFun ℂ (Fin n ⊕ Fin n)).ExteriorAlgebra
    exact Module.Finite.equiv (CliffordAlgebra.equivExterior (Q n)).symm
  have hfin_dom : Module.finrank ℂ (CliffordAlgebra (Q n)) = 2 ^ (2 * n) := finrank_Clifford
  have hfin_cod : Module.finrank ℂ (Module.End ℂ (S n)) = 2 ^ (2 * n) := by
    rw [Module.finrank_linearMap ℂ ℂ (S n) (S n), finrank_S, ← pow_add, two_mul]
  refine OrzechProperty.bijective_of_surjective_of_finrank_le (cliffAction n).toLinearMap ?_
    (by rw [hfin_dom, hfin_cod])
  intro T
  have hunit (I J : Finset (Fin n)) :
      ∃ x : CliffordAlgebra (Q n), ∀ K : Finset (Fin n),
        cliffAction n x (basisS K) = if K = J then basisS I else 0 := by
    have hndJ : (listOf J).Nodup := listOf_nodup J
    obtain ⟨s, hs, hF⟩ := cliffAction_cliffFList (listOf J) hndJ J
    have hsubJ : (listOf J).toFinset = J := by
      ext x; simp [mem_listOf]
    refine ⟨s • (cliffEList (listOf I) * vacProj n * cliffFList (listOf J)), fun K => ?_⟩
    rw [map_smul, LinearMap.smul_apply, mul_assoc, map_mul,
      Module.End.mul_apply, cliffAction_cliffEList]
    obtain ⟨sK, _, hFK⟩ := cliffAction_cliffFList (listOf J) hndJ K
    rw [map_mul, Module.End.mul_apply, hFK, hsubJ]
    by_cases hJK : J ⊆ K
    · rw [if_pos hJK, map_smul, cliffAction_vacProj]
      by_cases hKJ : K = J
      · subst hKJ
        rw [Finset.sdiff_self, if_pos rfl]
        have hss : s = sK := by
          have h1 := hF.symm.trans hFK
          rw [hsubJ, if_pos Finset.Subset.rfl, Finset.sdiff_self] at h1
          exact smul_left_injective ℂ ((basisSEquiv (n := n)).ne_zero ∅) (by
            simpa [basisSEquiv_apply] using h1)
        rw [if_pos rfl, ← hss, mul_smul_comm, smul_smul]
        have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
        rw [hs2, one_smul]
        simp [basisS, listOf, prodW]
      · have hne : K \ J ≠ ∅ := by
          intro h
          exact hKJ (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h) hJK)
        rw [if_neg hne, if_neg hKJ, smul_zero, mul_zero, smul_zero]
    · have hKJ : K ≠ J := fun h => hJK (h ▸ Finset.Subset.rfl)
      rw [if_neg hJK, map_zero, mul_zero, smul_zero, if_neg hKJ]
  choose x hx using hunit
  refine ⟨∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
      (basisSEquiv.repr (T (basisS J)) I) • x I J, ?_⟩
  apply basisSEquiv.ext
  intro K
  rw [AlgHom.toLinearMap_apply, basisSEquiv_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hx]
  have hinner (I : Finset (Fin n)) :
      (∑ J : Finset (Fin n),
        (basisSEquiv.repr (T (basisS J))) I • (if K = J then basisS I else 0)) =
        (basisSEquiv.repr (T (basisS K))) I • basisS I := by
    rw [Finset.sum_eq_single K]
    · simp
    · intro J _ hJK
      rw [if_neg hJK.symm, smul_zero]
    · intro hK
      exact absurd (Finset.mem_univ K) hK
  simp_rw [hinner]
  simpa [basisSEquiv_apply] using basisSEquiv.sum_repr (T (basisS K))

private lemma topCoeff_ιMulti {n k : ℕ} (v : Fin k → W n) :
    topCoeff n (ExteriorAlgebra.ιMulti ℂ k v) =
      if h : k = n then Matrix.det (Matrix.of (h ▸ v)) else 0 := by
  unfold topCoeff
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma topCoeff_contractLeft {n : ℕ} (d : Module.Dual ℂ (W n)) (s : S n) :
    topCoeff n (CliffordAlgebra.contractLeft d s) = 0 := by
  have hdW (i : Fin n) (w : W n) : dW i w = w i := by
    have hw : w = ∑ j : Fin n, w j • eW j := by
      ext k; simp [eW, Pi.single_apply]
    conv_lhs => rw [hw, map_sum]
    simp only [map_smul, smul_eq_mul, dW_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hd : d = ∑ i : Fin n, d (eW i) • dW i := by
    apply LinearMap.ext; intro w
    have hw : w = ∑ i : Fin n, w i • eW i := by
      ext j; simp [eW, Pi.single_apply]
    conv_lhs => rw [hw, map_sum]
    simp only [map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply, hdW]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hd, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]
  have hs : s ∈ Submodule.span ℂ (Set.range (basisS (n := n))) := by rw [span_basisS]; trivial
  have hzero : topCoeff n (CliffordAlgebra.contractLeft (dW i) s) = 0 := by
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb, add_zero])
      (fun c a _ ha => by rw [map_smul, map_smul, ha, smul_zero]) hs
    rintro z ⟨K, rfl⟩
    obtain ⟨sc, _, hc⟩ := contract_basisS i K
    rw [hc]
    split_ifs with hi
    · rw [map_smul, basisS, prodW_eq_ιMulti, topCoeff_ιMulti, dif_neg, smul_zero]
      rw [listOf_length]
      have hcard : (K.erase i).card < n := by
        calc
          (K.erase i).card < K.card := Finset.card_erase_lt_of_mem hi
          _ ≤ Fintype.card (Fin n) := Finset.card_le_univ K
          _ = n := Fintype.card_fin n
      exact ne_of_lt hcard
    · simp
  rw [hzero, mul_zero]

private lemma spinForm_ι {n : ℕ} (v : V n) (s₁ s₂ : S n) :
    spinForm n (cliffAction n (CliffordAlgebra.ι (Q n) v) s₁) s₂ =
      spinForm n s₁ (cliffAction n (CliffordAlgebra.ι (Q n) v) s₂) := by
  simp only [cliffAction, CliffordAlgebra.lift_ι_apply, cliffVec, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.add_apply, LinearMap.mulLeft_apply, map_add]
  congr 1
  · simp only [spinForm, LinearMap.mk₂_apply, CliffordAlgebra.reverse.map_mul,
      CliffordAlgebra.reverse_ι, mul_assoc]
  · simp only [spinForm, LinearMap.mk₂_apply]
    induction s₁ using CliffordAlgebra.left_induction generalizing s₂ with
    | algebraMap r =>
      rw [CliffordAlgebra.contractLeft_algebraMap, map_zero, zero_mul, map_zero,
        CliffordAlgebra.reverse.commutes, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, map_smul, topCoeff_contractLeft, smul_zero]
    | add a b ha hb =>
      rw [map_add, map_add, add_mul, map_add, map_add, add_mul, map_add, ha, hb]
    | ι_mul y w hy =>
      rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, CliffordAlgebra.reverse.map_mul,
        CliffordAlgebra.reverse_ι, sub_mul, smul_mul_assoc, mul_assoc, map_sub, map_smul,
        hy (ExteriorAlgebra.ι ℂ w * s₂), CliffordAlgebra.contractLeft_ι_mul, mul_sub,
        mul_smul_comm, map_sub, map_smul, CliffordAlgebra.reverse.map_mul,
        CliffordAlgebra.reverse_ι, mul_assoc]
      abel

private lemma spinForm_reverse {n : ℕ} (x : CliffordAlgebra (Q n)) (s₁ s₂ : S n) :
    spinForm n (cliffAction n x s₁) s₂ =
      spinForm n s₁ (cliffAction n (CliffordAlgebra.reverse x) s₂) := by
  induction x using CliffordAlgebra.induction generalizing s₁ s₂ with
  | algebraMap r =>
    rw [CliffordAlgebra.reverse.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul]
  | ι v =>
    rw [CliffordAlgebra.reverse_ι]
    exact spinForm_ι v s₁ s₂
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply, CliffordAlgebra.reverse.map_mul, ha, hb]

private lemma B_skew {n : ℕ} (A : g n) (u v : V n) :
    B n (A.1 *ᵥ u) v = - B n u (A.1 *ᵥ v) := by
  have hM : A.1ᵀ * LieAlgebra.Orthogonal.JD (Fin n) ℂ =
      LieAlgebra.Orthogonal.JD (Fin n) ℂ * (-A.1) :=
    (mem_skewAdjointMatricesSubmodule _ _).mp A.2
  have hBjd (x y : V n) : B n x y = x ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ y) := by
    simp only [B, LinearMap.mk₂_apply, dotProduct, Fintype.sum_sum_type,
      LieAlgebra.Orthogonal.JD, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
      Matrix.one_mulVec, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, Finset.sum_add_distrib]
  rw [hBjd, hBjd]
  calc
    (A.1 *ᵥ u) ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ v)
      = ((A.1ᵀ)ᵀ *ᵥ u) ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ v) := by
          rw [Matrix.transpose_transpose]
    _ = (u ᵥ* A.1ᵀ) ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ v) := by
          rw [Matrix.mulVec_transpose]
    _ = u ⬝ᵥ (A.1ᵀ *ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ v)) :=
          (Matrix.dotProduct_mulVec u A.1ᵀ _).symm
    _ = u ⬝ᵥ ((A.1ᵀ * LieAlgebra.Orthogonal.JD (Fin n) ℂ) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ ((LieAlgebra.Orthogonal.JD (Fin n) ℂ * (-A.1)) *ᵥ v) := by rw [hM]
    _ = - (u ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ (A.1 *ᵥ v))) := by
          rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_neg]

private lemma B_symm {n : ℕ} (u v : V n) : B n u v = B n v u := by
  simp only [B, LinearMap.mk₂_apply]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma polar_Q_eq_B {n : ℕ} (u v : V n) : QuadraticMap.polar (Q n) u v = B n u v := by
  change (∑ i : Fin n, (u + v) (Sum.inl i) * (u + v) (Sum.inr i)) -
      (∑ i : Fin n, u (Sum.inl i) * u (Sum.inr i)) -
      (∑ i : Fin n, v (Sum.inl i) * v (Sum.inr i)) =
    ∑ i : Fin n, (u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i))
  simp only [Pi.add_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma reverse_spinLift {n : ℕ} (A : g n) :
    CliffordAlgebra.reverse (spinLift n A) = - spinLift n A := by
  have htr : ∑ r : Fin n ⊕ Fin n, B n (A.1 *ᵥ stdBasis n r) (dualBasis n r) = 0 := by
    have hsum : (∑ r : Fin n ⊕ Fin n, B n (A.1 *ᵥ stdBasis n r) (dualBasis n r)) =
        - ∑ r : Fin n ⊕ Fin n, B n (stdBasis n r) (A.1 *ᵥ dualBasis n r) := by
      simp_rw [B_skew, Finset.sum_neg_distrib]
    have hsum2 : (∑ r : Fin n ⊕ Fin n, B n (stdBasis n r) (A.1 *ᵥ dualBasis n r)) =
        ∑ r : Fin n ⊕ Fin n, B n (A.1 *ᵥ stdBasis n r) (dualBasis n r) := by
      have hBval (r : Fin n ⊕ Fin n) (w : V n) :
          B n (stdBasis n r) w = w (Sum.swap r) := by
        rcases r with i | i <;> simp [B, stdBasis, Sum.swap, Pi.single_apply, Finset.sum_ite_eq']
      have hBdual (r : Fin n ⊕ Fin n) (w : V n) :
          B n w (dualBasis n r) = w r := by
        rcases r with i | i <;> simp [B, dualBasis, Sum.swap, Pi.single_apply, Finset.sum_ite_eq']
      simp_rw [hBval, hBdual]
      have hL (r : Fin n ⊕ Fin n) : (A.1 *ᵥ dualBasis n r) (Sum.swap r) =
          A.1 (Sum.swap r) (Sum.swap r) := by
        rcases r with i | i <;> simp [dualBasis, Sum.swap, Matrix.mulVec, dotProduct, Pi.single_apply]
      have hR (r : Fin n ⊕ Fin n) : (A.1 *ᵥ stdBasis n r) r = A.1 r r := by
        rcases r with i | i <;> simp [stdBasis, Matrix.mulVec, dotProduct, Pi.single_apply]
      simp_rw [hL, hR]
      rw [← Equiv.sum_comp (Equiv.sumComm (Fin n) (Fin n))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rcases r with i | i <;> rfl
    have h2 : (2 : ℂ) * ∑ r : Fin n ⊕ Fin n, B n (A.1 *ᵥ stdBasis n r) (dualBasis n r) = 0 := by
      rw [two_mul]
      nth_rw 2 [← hsum2]
      rw [hsum, neg_add_cancel]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  simp only [spinLift, LieHom.coe_mk, map_smul, map_sum, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse_ι]
  have hrev (r : Fin n ⊕ Fin n) :
      CliffordAlgebra.ι (Q n) (dualBasis n r) * CliffordAlgebra.ι (Q n) (A.1 *ᵥ stdBasis n r) =
        algebraMap ℂ _ (B n (A.1 *ᵥ stdBasis n r) (dualBasis n r)) -
        CliffordAlgebra.ι (Q n) (A.1 *ᵥ stdBasis n r) * CliffordAlgebra.ι (Q n) (dualBasis n r) := by
    rw [CliffordAlgebra.ι_mul_ι_comm, polar_Q_eq_B, B_symm]
  simp_rw [hrev, Finset.sum_sub_distrib, ← map_sum, htr, map_zero, zero_sub, smul_neg]

private lemma spinForm_inv {n : ℕ} (A : g n) (s₁ s₂ : S n) :
    spinForm n (cliffAction n (spinLift n A) s₁) s₂ +
      spinForm n s₁ (cliffAction n (spinLift n A) s₂) = 0 := by
  rw [spinForm_reverse, reverse_spinLift, map_neg, LinearMap.neg_apply, map_neg, neg_add_cancel]

private lemma prodW_reverse {n : ℕ} (L : List (Fin n)) :
    CliffordAlgebra.reverse (prodW L) = prodW L.reverse := by
  induction L with
  | nil => simp [prodW]
  | cons i L' ih =>
    rw [prodW_cons, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, ih,
      List.reverse_cons, prodW_append, prodW_cons, prodW_nil, mul_one]

private lemma topCoeff_ιMulti_n {n : ℕ} (v : Fin n → W n) :
    topCoeff n (ExteriorAlgebra.ιMulti ℂ n v) =
      Matrix.det (Matrix.of v) := by
  rw [topCoeff_ιMulti, dif_pos rfl]

private lemma spinForm_basisS_diag {n : ℕ} (K : Finset (Fin n)) :
    spinForm n (basisS K) (basisS Kᶜ) ≠ 0 := by
  simp only [spinForm, LinearMap.mk₂_apply, basisS]
  rw [prodW_reverse, ← prodW_append]
  let L := (listOf K).reverse ++ listOf Kᶜ
  have hlen : L.length = n := by
    simp only [L, List.length_append, List.length_reverse, listOf_length]
    have := Finset.card_compl_add_card K
    rw [Fintype.card_fin] at this
    omega
  have hnd : L.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr (listOf_nodup K), listOf_nodup Kᶜ, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [List.mem_reverse, mem_listOf] at ha
    rw [mem_listOf, Finset.mem_compl] at hb
    exact hb ha
  let f : Fin n → Fin n := fun r => L[Fin.cast hlen.symm r]
  have hf_inj : Function.Injective f := by
    intro a b hab
    have := hnd.getElem_inj_iff.mp hab
    exact Fin.cast_injective hlen.symm (Fin.ext this)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hprod : prodW L = ExteriorAlgebra.ιMulti ℂ n (fun j => eW (f j)) := by
    rw [ExteriorAlgebra.ιMulti_apply, prodW]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    simp [f]
  change topCoeff n (prodW L) ≠ 0
  rw [hprod, topCoeff_ιMulti_n]
  have hmat : Matrix.of (fun j => eW (f j)) =
      Matrix.of (fun r c => if σ r = c then (1 : ℂ) else 0) := by
    ext r c
    simp only [Matrix.of_apply, eW, Pi.single_apply, σ, Equiv.ofBijective_apply, eq_comm]
  rw [hmat]
  have hperm : Matrix.det (Matrix.of (fun r c : Fin n => if σ r = c then (1 : ℂ) else 0)) =
      (σ.sign : ℂ) := by
    have : Matrix.of (fun r c : Fin n => if σ r = c then (1 : ℂ) else 0) =
        (1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ id := by
      ext r c; simp [Matrix.one_apply]
    rw [this, Matrix.det_permute, Matrix.det_one, mul_one]
  rw [hperm]
  exact Int.cast_ne_zero.mpr (Units.ne_zero _)

private lemma spinForm_basisS_eq {n : ℕ} (J K : Finset (Fin n)) :
    spinForm n (basisS J) (basisS K) =
      if J = Kᶜ then spinForm n (basisS Kᶜ) (basisS K) else 0 := by
  split_ifs with hJK
  · subst hJK; rfl
  · simp only [spinForm, LinearMap.mk₂_apply, basisS, prodW_reverse, ← prodW_append]
    by_cases hdisj : Disjoint J K
    · have hsub : J ⊂ Kᶜ := by
        rw [Finset.ssubset_iff_subset_ne]
        exact ⟨Finset.subset_compl_iff_disjoint_right.mpr hdisj, hJK⟩
      have hcard : J.card + K.card < n := by
        have := Finset.card_lt_card hsub
        have hkc := Finset.card_compl_add_card K
        rw [Fintype.card_fin] at hkc
        omega
      rw [prodW_eq_ιMulti, topCoeff_ιMulti, dif_neg]
      simp [List.length_append, List.length_reverse, listOf_length, ne_of_lt hcard]
    · have hnd : ¬ Disjoint (listOf J).reverse.toFinset (listOf K).toFinset := by
        rw [List.toFinset_reverse]
        intro hd
        apply hdisj
        rw [Finset.disjoint_left] at hd ⊢
        intro x hxJ hxK
        exact hd ((mem_listOf J x).mpr hxJ |> List.mem_toFinset.mpr)
          ((mem_listOf K x).mpr hxK |> List.mem_toFinset.mpr)
      rw [prodW_append, prodW_mul_prodW_not_disjoint _ _ hnd, map_zero]

private lemma spinForm_nondeg {n : ℕ} (s₁ : S n) (hs : ∀ s₂ : S n, spinForm n s₁ s₂ = 0) :
    s₁ = 0 := by
  have hK (K : Finset (Fin n)) : basisSEquiv.repr s₁ K = 0 := by
    have hs1 : s₁ = ∑ J : Finset (Fin n), basisSEquiv.repr s₁ J • basisS J := by
      simpa [basisSEquiv_apply] using (basisSEquiv.sum_repr s₁).symm
    have hzero := hs (basisS Kᶜ)
    conv at hzero => lhs; rw [hs1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hzero
    have hterm (J : Finset (Fin n)) :
        spinForm n (basisS J) (basisS Kᶜ) =
          if J = K then spinForm n (basisS K) (basisS Kᶜ) else 0 := by
      rw [spinForm_basisS_eq J Kᶜ, compl_compl]
    have hsum : (∑ J : Finset (Fin n), basisSEquiv.repr s₁ J * spinForm n (basisS J) (basisS Kᶜ)) =
        basisSEquiv.repr s₁ K * spinForm n (basisS K) (basisS Kᶜ) := by
      rw [Finset.sum_eq_single K]
      · intro J _ hJK
        rw [hterm J, if_neg hJK, mul_zero]
      · intro hK
        exact absurd (Finset.mem_univ K) hK
    rw [hsum] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right (spinForm_basisS_diag K)
  apply basisSEquiv.repr.injective
  ext K
  simpa using hK K

private lemma spinForm_nondeg_right {n : ℕ} (s₂ : S n) (hs : ∀ s₁ : S n, spinForm n s₁ s₂ = 0) :
    s₂ = 0 := by
  have hK (K : Finset (Fin n)) : basisSEquiv.repr s₂ K = 0 := by
    have hs2 : s₂ = ∑ J : Finset (Fin n), basisSEquiv.repr s₂ J • basisS J := by
      simpa [basisSEquiv_apply] using (basisSEquiv.sum_repr s₂).symm
    have hzero := hs (basisS Kᶜ)
    conv at hzero => lhs; rw [hs2]
    simp only [map_sum, map_smul, smul_eq_mul] at hzero
    have hterm (J : Finset (Fin n)) :
        spinForm n (basisS Kᶜ) (basisS J) =
          if J = K then spinForm n (basisS Kᶜ) (basisS K) else 0 := by
      rw [spinForm_basisS_eq Kᶜ J]
      by_cases hJK : J = K
      · subst hJK; simp
      · rw [if_neg hJK, if_neg]
        intro hc
        exact hJK (by rw [← compl_compl J, ← hc, compl_compl])
    have hsum : (∑ J : Finset (Fin n), basisSEquiv.repr s₂ J * spinForm n (basisS Kᶜ) (basisS J)) =
        basisSEquiv.repr s₂ K * spinForm n (basisS Kᶜ) (basisS K) := by
      rw [Finset.sum_eq_single K]
      · intro J _ hJK
        rw [hterm J, if_neg hJK, mul_zero]
      · intro hK
        exact absurd (Finset.mem_univ K) hK
    rw [hsum] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right (by
      have := spinForm_basisS_diag Kᶜ
      simpa [compl_compl] using this)
  apply basisSEquiv.repr.injective
  ext K
  simpa using hK K

private lemma spinPairing_inv {n : ℕ} (A : g n) (t : ↥(SPlus n) ⊗[ℂ] ↥(SMinus n))
    (x : CliffordAlgebra (Q n)) :
    spinPairing n ⁅A, t⁆ x + spinPairing n t ⁅A, x⁆ = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [lie_add, map_add, LinearMap.add_apply] at ha hb ⊢
    linear_combination ha + hb
  | tmul s₁ s₂ =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, LinearMap.add_apply]
    change spinForm n (cliffAction n (spinLift n A) s₁.1) (cliffAction n x s₂.1) +
        spinForm n s₁.1 (cliffAction n x (cliffAction n (spinLift n A) s₂.1)) +
        spinForm n s₁.1 (cliffAction n (spinLift n A * x - x * spinLift n A) s₂.1) = 0
    rw [map_sub, map_mul, map_mul, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, map_sub]
    have hinv := spinForm_inv A s₁.1 (cliffAction n x s₂.1)
    linear_combination hinv

private lemma bracket_cliff_ι {n : ℕ} (A : g n) (v : V n) :
    ⁅A, CliffordAlgebra.ι (Q n) v⁆ = CliffordAlgebra.ι (Q n) (A.1 *ᵥ v) := by
  have hcomm2 (a b c : V n) :
      CliffordAlgebra.ι (Q n) a * CliffordAlgebra.ι (Q n) b * CliffordAlgebra.ι (Q n) c -
        CliffordAlgebra.ι (Q n) c * (CliffordAlgebra.ι (Q n) a * CliffordAlgebra.ι (Q n) b) =
      B n b c • CliffordAlgebra.ι (Q n) a - B n a c • CliffordAlgebra.ι (Q n) b := by
    have h1 : CliffordAlgebra.ι (Q n) b * CliffordAlgebra.ι (Q n) c =
        algebraMap ℂ _ (B n b c) -
          CliffordAlgebra.ι (Q n) c * CliffordAlgebra.ι (Q n) b := by
      simpa [polar_Q_eq_B] using CliffordAlgebra.ι_mul_ι_comm (Q := Q n) b c
    have h2 : CliffordAlgebra.ι (Q n) c * CliffordAlgebra.ι (Q n) a =
        algebraMap ℂ _ (B n a c) -
          CliffordAlgebra.ι (Q n) a * CliffordAlgebra.ι (Q n) c :=
      eq_sub_of_add_eq'
        (by simpa [polar_Q_eq_B] using CliffordAlgebra.ι_mul_ι_add_swap (Q := Q n) a c)
    calc
      CliffordAlgebra.ι (Q n) a * CliffordAlgebra.ι (Q n) b * CliffordAlgebra.ι (Q n) c -
          CliffordAlgebra.ι (Q n) c * (CliffordAlgebra.ι (Q n) a * CliffordAlgebra.ι (Q n) b)
        = CliffordAlgebra.ι (Q n) a *
            (CliffordAlgebra.ι (Q n) b * CliffordAlgebra.ι (Q n) c) -
          (CliffordAlgebra.ι (Q n) c * CliffordAlgebra.ι (Q n) a) *
            CliffordAlgebra.ι (Q n) b := by simp only [mul_assoc]
      _ = CliffordAlgebra.ι (Q n) a *
            (algebraMap ℂ _ (B n b c) -
              CliffordAlgebra.ι (Q n) c * CliffordAlgebra.ι (Q n) b) -
          (algebraMap ℂ _ (B n a c) -
            CliffordAlgebra.ι (Q n) a * CliffordAlgebra.ι (Q n) c) *
            CliffordAlgebra.ι (Q n) b := by rw [h1, h2]
      _ = algebraMap ℂ _ (B n b c) * CliffordAlgebra.ι (Q n) a -
          algebraMap ℂ _ (B n a c) * CliffordAlgebra.ι (Q n) b := by
        rw [Algebra.commutes (B n b c) (CliffordAlgebra.ι (Q n) a)]
        noncomm_ring
      _ = B n b c • CliffordAlgebra.ι (Q n) a - B n a c • CliffordAlgebra.ι (Q n) b := by
        simp only [Algebra.smul_def]
  have hstd_exp (w : V n) :
      ∑ r : Fin n ⊕ Fin n, B n (dualBasis n r) w • stdBasis n r = w := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis, dualBasis,
      Pi.single_apply]
    have hBdual (r : Fin n ⊕ Fin n) : B n (Pi.single (Sum.swap r) 1) w = w r := by
      rcases r with i | i <;> simp [B, Sum.swap, Pi.single_apply, Finset.sum_ite_eq']
    simp_rw [hBdual]
    simp
  have hdual_exp (w : V n) :
      ∑ r : Fin n ⊕ Fin n, B n (stdBasis n r) w • dualBasis n r = w := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis, dualBasis,
      Pi.single_apply]
    have hBstd (r : Fin n ⊕ Fin n) : B n (Pi.single r 1) w = w (Sum.swap r) := by
      rcases r with i | i <;> simp [B, Sum.swap, Pi.single_apply, Finset.sum_ite_eq']
    simp_rw [hBstd]
    rw [← Equiv.sum_comp (Equiv.sumComm (Fin n) (Fin n))]
    simp only [Sum.swap]
    rcases k with k | k <;> simp
  change spinLift n A * CliffordAlgebra.ι (Q n) v -
      CliffordAlgebra.ι (Q n) v * spinLift n A =
    CliffordAlgebra.ι (Q n) (A.1 *ᵥ v)
  simp only [spinLift, LieHom.coe_mk, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [hcomm2]
  rw [Finset.sum_sub_distrib]
  have hterm1 : (∑ r : Fin n ⊕ Fin n,
      B n (dualBasis n r) v • CliffordAlgebra.ι (Q n) (A.1 *ᵥ stdBasis n r)) =
      CliffordAlgebra.ι (Q n) (A.1 *ᵥ v) := by
    conv_rhs => rw [← hstd_exp v]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul]
  have hterm2 : (∑ r : Fin n ⊕ Fin n,
      B n (A.1 *ᵥ stdBasis n r) v • CliffordAlgebra.ι (Q n) (dualBasis n r)) =
      - CliffordAlgebra.ι (Q n) (A.1 *ᵥ v) := by
    simp_rw [B_skew, neg_smul, Finset.sum_neg_distrib]
    congr 1
    conv_rhs => rw [← hdual_exp (A.1 *ᵥ v)]
    simp only [map_sum, map_smul]
  rw [hterm1, hterm2, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

private lemma extDeriv_algebraMap {n : ℕ} (T : V n →ₗ[ℂ] V n) (r : ℂ) :
    OMA.S_mo_245760.extDeriv T (algebraMap ℂ _ r) = 0 := by
  unfold OMA.S_mo_245760.extDeriv
  rw [CliffordAlgebra.foldr'_algebraMap, smul_zero]

private lemma extDeriv_ι_mul {n : ℕ} (T : V n →ₗ[ℂ] V n) (u : V n)
    (z : ExteriorAlgebra ℂ (V n)) :
    OMA.S_mo_245760.extDeriv T (ExteriorAlgebra.ι ℂ u * z) =
      ExteriorAlgebra.ι ℂ (T u) * z + ExteriorAlgebra.ι ℂ u * OMA.S_mo_245760.extDeriv T z := by
  unfold OMA.S_mo_245760.extDeriv
  rw [CliffordAlgebra.foldr'_ι_mul]
  rfl

private lemma associated_neg_Q {n : ℕ} (x y : V n) :
    QuadraticMap.associated (-Q n) x y = -(1 / 2 : ℂ) * B n x y := by
  have h := LinearMap.congr_fun₂ (QuadraticMap.two_nsmul_associated ℂ (-Q n)) x y
  change (2 : ℕ) • QuadraticMap.associated (-Q n) x y = QuadraticMap.polar (⇑(-Q n)) x y at h
  have hpol : QuadraticMap.polar (⇑(-Q n)) x y = - B n x y := by
    rw [← polar_Q_eq_B x y]
    dsimp [QuadraticMap.polar]
    rw [neg_apply, neg_apply, neg_apply]
    ring
  rw [hpol, nsmul_eq_mul, Nat.cast_ofNat] at h
  linear_combination (1 / 2 : ℂ) * h

private lemma equivExterior_equivariant {n : ℕ} (A : g n) (x : CliffordAlgebra (Q n)) :
    CliffordAlgebra.equivExterior (Q n) ⁅A, x⁆ =
      ⁅A, CliffordAlgebra.equivExterior (Q n) x⁆ := by
  have hderiv_mul (u : V n) (z : ExteriorAlgebra ℂ (V n)) :
      ⁅A, ExteriorAlgebra.ι ℂ u * z⁆ =
        ExteriorAlgebra.ι ℂ (A.1 *ᵥ u) * z + ExteriorAlgebra.ι ℂ u * ⁅A, z⁆ :=
    extDeriv_ι_mul (Matrix.toLin' A.1) u z
  have hderiv_con (v : V n) (z : ExteriorAlgebra ℂ (V n)) :
      ⁅A, CliffordAlgebra.contractLeft (QuadraticMap.associated (-Q n) v) z⁆ =
        CliffordAlgebra.contractLeft (QuadraticMap.associated (-Q n) (A.1 *ᵥ v)) z +
          CliffordAlgebra.contractLeft (QuadraticMap.associated (-Q n) v) ⁅A, z⁆ := by
    have hskew_assoc (a b : V n) :
        QuadraticMap.associated (-Q n) (A.1 *ᵥ a) b +
          QuadraticMap.associated (-Q n) a (A.1 *ᵥ b) = 0 := by
      rw [associated_neg_Q, associated_neg_Q, B_skew]
      ring
    induction z using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [CliffordAlgebra.contractLeft_algebraMap]
      have h0 : ⁅A, (algebraMap ℂ (ExteriorAlgebra ℂ (V n))) r⁆ = 0 :=
        extDeriv_algebraMap (Matrix.toLin' A.1) r
      rw [h0, map_zero, CliffordAlgebra.contractLeft_algebraMap, add_zero]
      exact map_zero _
    | add a b ha hb =>
      simp only [map_add, lie_add] at ha hb ⊢
      rw [ha, hb]; abel
    | ι_mul y u hy =>
      have hι0 : (CliffordAlgebra.ι (0 : QuadraticForm ℂ (V n))) = ExteriorAlgebra.ι ℂ := rfl
      simp only [CliffordAlgebra.contractLeft_ι_mul]
      rw [lie_sub, lie_smul, hderiv_mul, hy, hderiv_mul, map_add]
      simp only [CliffordAlgebra.contractLeft_ι_mul, hι0, mul_add]
      have h1 : QuadraticMap.associated (-Q n) (A.1 *ᵥ v) u =
          - QuadraticMap.associated (-Q n) v (A.1 *ᵥ u) :=
        eq_neg_of_add_eq_zero_left (hskew_assoc v u)
      rw [h1, neg_smul]
      module
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have hL : ⁅A, algebraMap ℂ (CliffordAlgebra (Q n)) r⁆ = 0 := by
      change spinLift n A * algebraMap ℂ _ r - algebraMap ℂ _ r * spinLift n A = 0
      rw [Algebra.commutes, sub_self]
    rw [hL, map_zero, CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply,
      CliffordAlgebra.changeForm_algebraMap]
    exact (extDeriv_algebraMap (Matrix.toLin' A.1) r).symm
  | add a b ha hb =>
    simp only [lie_add, map_add] at ha hb ⊢
    rw [ha, hb]
  | ι_mul y v hy =>
    have hmul : ⁅A, CliffordAlgebra.ι (Q n) v * y⁆ =
        CliffordAlgebra.ι (Q n) (A.1 *ᵥ v) * y + CliffordAlgebra.ι (Q n) v * ⁅A, y⁆ := by
      calc
        ⁅A, CliffordAlgebra.ι (Q n) v * y⁆
          = spinLift n A * (CliffordAlgebra.ι (Q n) v * y) -
              (CliffordAlgebra.ι (Q n) v * y) * spinLift n A := rfl
        _ = (spinLift n A * CliffordAlgebra.ι (Q n) v -
              CliffordAlgebra.ι (Q n) v * spinLift n A) * y +
            CliffordAlgebra.ι (Q n) v * (spinLift n A * y - y * spinLift n A) := by noncomm_ring
        _ = CliffordAlgebra.ι (Q n) (A.1 *ᵥ v) * y + CliffordAlgebra.ι (Q n) v * ⁅A, y⁆ := by
          rw [← bracket_cliff_ι A v]; rfl
    rw [hmul, map_add]
    simp only [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply] at hy ⊢
    rw [CliffordAlgebra.changeForm_ι_mul, CliffordAlgebra.changeForm_ι_mul,
      CliffordAlgebra.changeForm_ι_mul, hy, lie_sub, hderiv_mul, hderiv_con]
    abel

private lemma equivExterior_symm_equivariant {n : ℕ} (A : g n) (z : ExteriorAlgebra ℂ (V n)) :
    (CliffordAlgebra.equivExterior (Q n)).symm ⁅A, z⁆ =
      ⁅A, (CliffordAlgebra.equivExterior (Q n)).symm z⁆ := by
  apply (CliffordAlgebra.equivExterior (Q n)).injective
  rw [LinearEquiv.apply_symm_apply, equivExterior_equivariant, LinearEquiv.apply_symm_apply]

private lemma list_ι_mem_range_pow {n m : ℕ} (f : Fin m → W n) :
    (List.ofFn fun j : Fin m => ExteriorAlgebra.ι ℂ (f j)).prod ∈
      LinearMap.range (ExteriorAlgebra.ι ℂ : W n →ₗ[ℂ] S n) ^ m := by
  induction m with
  | zero => simp [pow_zero]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (ih (f ∘ Fin.succ))

private lemma basisS_mem_evenOdd {n : ℕ} (K : Finset (Fin n)) :
    basisS K ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) (K.card : ZMod 2) := by
  rw [basisS, prodW_eq_ιMulti, ExteriorAlgebra.ιMulti_apply]
  have hpow := list_ι_mem_range_pow (fun j : Fin (listOf K).length => eW (listOf K)[j])
  exact Submodule.mem_iSup_of_mem ⟨(listOf K).length, by rw [listOf_length]⟩ hpow

private lemma halfSpin_eq_span {n : ℕ} (p : ZMod 2) :
    (halfSpin n p).toSubmodule =
      Submodule.span ℂ {z : S n | ∃ K : Finset (Fin n), (K.card : ZMod 2) = p ∧ z = basisS K} := by
  apply le_antisymm
  · intro s hs
    have hs1 : s = ∑ K : Finset (Fin n), basisSEquiv.repr s K • basisS K := by
      simpa [basisSEquiv_apply] using (basisSEquiv.sum_repr s).symm
    let sP := ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin n) => (K.card : ZMod 2) = p),
      basisSEquiv.repr s K • basisS K
    let sQ := ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin n) => (K.card : ZMod 2) ≠ p),
      basisSEquiv.repr s K • basisS K
    have hsplit : s = sP + sQ := by
      conv_lhs => rw [hs1]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hne (k : ZMod 2) (hk : k ≠ p) : k = p + 1 := by
      rcases (show k = 0 ∨ k = 1 by fin_cases k <;> [exact Or.inl rfl; exact Or.inr rfl]) with
        rfl | rfl <;>
        rcases (show p = 0 ∨ p = 1 by fin_cases p <;> [exact Or.inl rfl; exact Or.inr rfl]) with
          rfl | rfl
      · exact absurd rfl hk
      · exact (show (0 : ZMod 2) = 1 + 1 by decide)
      · rw [zero_add]
      · exact absurd rfl hk
    have hsP_mem : sP ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) p := by
      refine Submodule.sum_mem _ fun K hK => Submodule.smul_mem _ _ ?_
      rw [Finset.mem_filter] at hK
      simpa [hK.2] using basisS_mem_evenOdd K
    have hsQ_mem : sQ ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) (p + 1) := by
      refine Submodule.sum_mem _ fun K hK => Submodule.smul_mem _ _ ?_
      rw [Finset.mem_filter] at hK
      simpa [hne _ hK.2] using basisS_mem_evenOdd K
    have hdisj : Disjoint (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) p)
        (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) (p + 1)) := by
      have hc := CliffordAlgebra.evenOdd_isCompl (0 : QuadraticForm ℂ (W n))
      rcases (show p = 0 ∨ p = 1 by fin_cases p <;> [exact Or.inl rfl; exact Or.inr rfl]) with
        rfl | rfl
      · simpa using hc.disjoint
      · simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hc.disjoint.symm
    have hsQ0 : sQ = 0 := by
      have hsQ_p : sQ ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) p := by
        have : sQ = s - sP := eq_sub_of_add_eq' hsplit.symm
        rw [this]
        exact Submodule.sub_mem _ hs hsP_mem
      exact (Submodule.disjoint_def.mp hdisj) sQ hsQ_p hsQ_mem
    rw [hsplit, hsQ0, add_zero]
    refine Submodule.sum_mem _ fun K hK => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.mem_filter] at hK
    exact ⟨K, hK.2, rfl⟩
  · rw [Submodule.span_le]
    rintro z ⟨K, hK, rfl⟩
    change basisS K ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) p
    simpa [hK] using basisS_mem_evenOdd K

private lemma finrank_halfSpin {n : ℕ} (hn : 1 ≤ n) (p : ZMod 2) :
    Module.finrank ℂ ↥(halfSpin n p) = 2 ^ (n - 1) := by
  classical
  let PSet := {K : Finset (Fin n) // (K.card : ZMod 2) = p}
  let QSet := {K : Finset (Fin n) // (K.card : ZMod 2) = p + 1}
  let i₀ : Fin n := ⟨0, hn⟩
  let toggle : Finset (Fin n) → Finset (Fin n) := fun K =>
    if i₀ ∈ K then K.erase i₀ else insert i₀ K
  have htoggle_invol (K : Finset (Fin n)) : toggle (toggle K) = K := by
    by_cases h : i₀ ∈ K
    · have ht : toggle K = K.erase i₀ := if_pos h
      rw [ht]
      dsimp [toggle]
      rw [if_neg (Finset.notMem_erase _ _), Finset.insert_erase h]
    · have ht : toggle K = insert i₀ K := if_neg h
      rw [ht]
      dsimp [toggle]
      rw [if_pos (Finset.mem_insert_self _ _), Finset.erase_insert h]
  have htoggle_zmod (K : Finset (Fin n)) :
      ((toggle K).card : ZMod 2) = (K.card : ZMod 2) + 1 := by
    dsimp [toggle]
    split_ifs with h
    · rw [Finset.card_erase_of_mem h]
      have hpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨i₀, h⟩
      rw [Nat.cast_sub hpos, Nat.cast_one]
      have : (-1 : ZMod 2) = 1 := by decide
      rw [sub_eq_add_neg, this]
    · rw [Finset.card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]
  have hp2 : p + 1 + 1 = p := by
    rcases (show p = 0 ∨ p = 1 by fin_cases p <;> [exact Or.inl rfl; exact Or.inr rfl]) with
      rfl | rfl <;> decide
  have hcard_eq : Fintype.card PSet = Fintype.card QSet :=
    Fintype.card_congr
      { toFun := fun K => ⟨toggle K.1, by rw [htoggle_zmod, K.2]⟩
        invFun := fun K => ⟨toggle K.1, by rw [htoggle_zmod, K.2, hp2]⟩
        left_inv := fun K => Subtype.ext (htoggle_invol K.1)
        right_inv := fun K => Subtype.ext (htoggle_invol K.1) }
  have hsum_card : Fintype.card PSet + Fintype.card QSet = 2 ^ n := by
    have heq : PSet ⊕ QSet ≃ Finset (Fin n) :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun K => if h : (K.card : ZMod 2) = p then Sum.inl ⟨K, h⟩
          else Sum.inr ⟨K, by
            have hk : (K.card : ZMod 2) = 0 ∨ (K.card : ZMod 2) = 1 := by
              rcases Nat.mod_two_eq_zero_or_one K.card with h2 | h2
              · left; rw [← ZMod.natCast_mod K.card 2, h2]; rfl
              · right; rw [← ZMod.natCast_mod K.card 2, h2]; rfl
            rcases (show p = 0 ∨ p = 1 by fin_cases p <;> [exact Or.inl rfl; exact Or.inr rfl]) with
              rfl | rfl <;> rcases hk with h1 | h1
            · exact absurd h1 h
            · rw [h1]; decide
            · rw [h1]; decide
            · exact absurd h1 h⟩
        left_inv := by
          rintro (K | K)
          · dsimp; rw [dif_pos K.2]
          · have hne : (K.1.card : ZMod 2) ≠ p := by
              rw [K.2]
              rcases (show p = 0 ∨ p = 1 by fin_cases p <;> [exact Or.inl rfl; exact Or.inr rfl]) with
                rfl | rfl <;> decide
            dsimp; rw [dif_neg hne]
        right_inv := fun K => by dsimp; split_ifs <;> rfl }
    rw [← Fintype.card_sum, Fintype.card_congr heq, Fintype.card_finset, Fintype.card_fin]
  have hcard_P : Fintype.card PSet = 2 ^ (n - 1) := by
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      nth_rw 1 [show n = (n - 1) + 1 by omega, pow_succ']
    omega
  let bP : PSet → ↥(halfSpin n p) := fun K =>
    ⟨basisSEquiv K.1, by
      rw [basisSEquiv_apply]
      change basisS K.1 ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) p
      simpa [K.2] using basisS_mem_evenOdd K.1⟩
  have hli : LinearIndependent ℂ bP := by
    have hsub : (halfSpin n p).toSubmodule.subtype ∘ bP =
        basisSEquiv ∘ (Subtype.val : PSet → Finset (Fin n)) := rfl
    refine LinearIndependent.of_comp (halfSpin n p).toSubmodule.subtype ?_
    rw [hsub]
    exact (basisSEquiv (n := n)).linearIndependent.comp _ Subtype.val_injective
  have hsp : Submodule.span ℂ (Set.range bP) = ⊤ := by
    apply LinearMap.map_injective (Submodule.ker_subtype (halfSpin n p).toSubmodule)
    rw [LinearMap.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    have hr : Submodule.span ℂ (Set.range ((halfSpin n p).toSubmodule.subtype ∘ bP)) =
        Submodule.span ℂ {z : S n | ∃ K : Finset (Fin n), (K.card : ZMod 2) = p ∧ z = basisS K} := by
      congr 1
      ext z
      simp only [Set.mem_range, Function.comp_apply, Set.mem_ofPred_eq, bP,
        Submodule.coe_subtype, basisSEquiv_apply]
      constructor
      · rintro ⟨⟨K, hK⟩, rfl⟩
        exact ⟨K, hK, rfl⟩
      · rintro ⟨K, hK, rfl⟩
        exact ⟨⟨K, hK⟩, rfl⟩
    rw [hr, ← halfSpin_eq_span p]
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge), hcard_P]

private def hOp {n : ℕ} (i : Fin n) : CliffordAlgebra (Q n) :=
  (2 : ℂ) • vacStep i - 1

private def zVol (n : ℕ) : CliffordAlgebra (Q n) :=
  ((List.finRange n).map hOp).prod

private lemma cliffAction_hOp {n : ℕ} (i : Fin n) (K : Finset (Fin n)) :
    cliffAction n (hOp i) (basisS K) = (if i ∈ K then (-1 : ℂ) else 1) • basisS K := by
  rw [hOp, map_sub, map_smul, map_one, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, cliffAction_vacStep]
  split_ifs <;> module

private lemma cliffAction_zVol_aux {n : ℕ} (L : List (Fin n)) (K : Finset (Fin n)) :
    cliffAction n ((L.map hOp).prod) (basisS K) =
      (-1 : ℂ) ^ (L.countP (fun i => decide (i ∈ K))) • basisS K := by
  induction L with
  | nil => simp
  | cons i L' ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih, map_smul,
      cliffAction_hOp, smul_smul, List.countP_cons]
    by_cases hi : i ∈ K
    · simp [hi, pow_succ, mul_comm]
    · simp [hi]

private lemma cliffAction_zVol_basisS {n : ℕ} (K : Finset (Fin n)) :
    cliffAction n (zVol n) (basisS K) = (-1 : ℂ) ^ K.card • basisS K := by
  rw [zVol, cliffAction_zVol_aux]
  have hc : (List.finRange n).countP (fun i => decide (i ∈ K)) = K.card := by
    rw [List.countP_eq_length_filter]
    exact listOf_length K
  rw [hc]

private lemma cliffAction_zVol_SPlus {n : ℕ} {s : S n} (hs : s ∈ SPlus n) :
    cliffAction n (zVol n) s = s := by
  have hs' : s ∈ Submodule.span ℂ {z : S n | ∃ K : Finset (Fin n), (K.card : ZMod 2) = 0 ∧ z = basisS K} := by
    change s ∈ (halfSpin n 0).toSubmodule at hs
    rwa [halfSpin_eq_span 0] at hs
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb])
    (fun c a _ ha => by rw [map_smul, ha]) hs'
  rintro z ⟨K, hK, rfl⟩
  rw [cliffAction_zVol_basisS]
  have hev : Even K.card := even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff K.card 2).mp hK)
  rw [hev.neg_one_pow, one_smul]

private lemma cliffAction_zVol_SMinus {n : ℕ} {s : S n} (hs : s ∈ SMinus n) :
    cliffAction n (zVol n) s = -s := by
  have hs' : s ∈ Submodule.span ℂ {z : S n | ∃ K : Finset (Fin n), (K.card : ZMod 2) = 1 ∧ z = basisS K} := by
    change s ∈ (halfSpin n 1).toSubmodule at hs
    rwa [halfSpin_eq_span 1] at hs
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb, neg_add])
    (fun c a _ ha => by rw [map_smul, ha, smul_neg]) hs'
  rintro z ⟨K, hK, rfl⟩
  rw [cliffAction_zVol_basisS]
  have hodd : Odd K.card := by
    by_contra hev
    have he := Nat.not_odd_iff_even.mp hev
    have h0 : (K.card : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff K.card 2).mpr
      (even_iff_two_dvd.mp he)
    rw [h0] at hK
    exact absurd hK (by decide)
  rw [hodd.neg_one_pow, neg_one_smul]

private lemma B_stdBasis_eq {n : ℕ} (r s : Fin n ⊕ Fin n) :
    B n (stdBasis n r) (stdBasis n s) = if r = Sum.swap s then 1 else 0 := by
  rcases r with i | i <;> rcases s with j | j <;>
    simp [B, stdBasis, Sum.swap, Pi.single_apply, Finset.sum_ite_eq', eq_comm]

private lemma Q_stdBasis_eq {n : ℕ} (r : Fin n ⊕ Fin n) :
    Q n (stdBasis n r) = 0 := by
  rcases r with i | i <;> simp [Q, stdBasis]

private lemma ι_std_mul_swap {n : ℕ} (r s : Fin n ⊕ Fin n) :
    CliffordAlgebra.ι (Q n) (stdBasis n r) * CliffordAlgebra.ι (Q n) (stdBasis n s) =
      algebraMap ℂ _ (if r = Sum.swap s then 1 else 0) -
        CliffordAlgebra.ι (Q n) (stdBasis n s) * CliffordAlgebra.ι (Q n) (stdBasis n r) := by
  rw [CliffordAlgebra.ι_mul_ι_comm, polar_Q_eq_B, B_stdBasis_eq]

private lemma hOp_mul_ι_std {n : ℕ} (i : Fin n) (r : Fin n ⊕ Fin n) :
    hOp i * CliffordAlgebra.ι (Q n) (stdBasis n r) =
      (if r = Sum.inl i ∨ r = Sum.inr i then (-1 : ℂ) else 1) •
        (CliffordAlgebra.ι (Q n) (stdBasis n r) * hOp i) := by
  have hi_inl : CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inl i)) *
      CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inl i)) = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, Q_stdBasis_eq, map_zero]
  have hi_inr : CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr i)) *
      CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr i)) = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, Q_stdBasis_eq, map_zero]
  have hswap_i : CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inl i)) *
      CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr i)) =
      1 - vacStep i := by
    rw [vacStep, ι_std_mul_swap (Sum.inl i) (Sum.inr i)]
    simp [Sum.swap]
  rcases r with j | j
  · by_cases hij : j = i
    · subst hij
      rw [if_pos (Or.inl rfl), neg_one_smul]
      simp only [hOp, vacStep, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
      rw [mul_assoc, hi_inl, mul_zero, smul_zero, zero_sub]
      have hcomm : CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inl j)) *
          (CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr j)) *
            CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inl j))) =
          CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inl j)) := by
        rw [← mul_assoc, hswap_i, sub_mul, one_mul, vacStep, mul_assoc, hi_inl, mul_zero, sub_zero]
      rw [hcomm]
      module
    · have hne1 : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.swap (Sum.inl j) := by simp [Sum.swap]
      have hne2 : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.swap (Sum.inl j) := by simp [Sum.swap, Ne.symm hij]
      have hc1 := ι_std_mul_swap (Sum.inl i) (Sum.inl j)
      have hc2 := ι_std_mul_swap (Sum.inr i) (Sum.inl j)
      rw [if_neg hne1, map_zero, zero_sub] at hc1
      rw [if_neg hne2, map_zero, zero_sub] at hc2
      simp only [Sum.inl.injEq, hij, reduceCtorEq, or_self, ↓reduceIte, one_smul, hOp, vacStep,
        sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
      rw [mul_assoc, hc1, mul_neg, ← mul_assoc, hc2, neg_mul, neg_neg, mul_assoc]
  · by_cases hij : j = i
    · subst hij
      rw [if_pos (Or.inr rfl), neg_one_smul]
      simp only [hOp, vacStep, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
      have h2 : CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr j)) *
          (CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inl j)) *
            CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr j))) =
          CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr j)) := by
        have hsw : (Sum.inr j : Fin n ⊕ Fin n) = Sum.swap (Sum.inl j) := rfl
        rw [← mul_assoc, ι_std_mul_swap (Sum.inr j) (Sum.inl j), if_pos hsw, map_one,
          sub_mul, one_mul, mul_assoc, hi_inr, mul_zero, sub_zero]
      have h3 : CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr j)) *
          (CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr j)) *
            CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inl j))) = 0 := by
        rw [← mul_assoc, hi_inr, zero_mul]
      rw [mul_assoc, h2, h3]
      module
    · have hne1 : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.swap (Sum.inr j) := by simp [Sum.swap, Ne.symm hij]
      have hne2 : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.swap (Sum.inr j) := by simp [Sum.swap]
      have hc1 := ι_std_mul_swap (Sum.inl i) (Sum.inr j)
      have hc2 := ι_std_mul_swap (Sum.inr i) (Sum.inr j)
      rw [if_neg hne1, map_zero, zero_sub] at hc1
      rw [if_neg hne2, map_zero, zero_sub] at hc2
      simp only [reduceCtorEq, Sum.inr.injEq, hij, or_self, ↓reduceIte, one_smul, hOp, vacStep,
        sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
      rw [mul_assoc, hc1, mul_neg, ← mul_assoc, hc2, neg_mul, neg_neg, mul_assoc]

private lemma zVol_mul_ι {n : ℕ} (v : V n) :
    zVol n * CliffordAlgebra.ι (Q n) v = - (CliffordAlgebra.ι (Q n) v * zVol n) := by
  have hv : v = ∑ r : Fin n ⊕ Fin n, v r • stdBasis n r := by
    ext k; simp [stdBasis, Pi.single_apply]
  rw [hv]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← smul_neg]
  congr 1
  have hlist (L : List (Fin n)) :
      (L.map hOp).prod * CliffordAlgebra.ι (Q n) (stdBasis n r) =
        (-1 : ℂ) ^ (L.countP (fun i => decide (r = Sum.inl i ∨ r = Sum.inr i))) •
          (CliffordAlgebra.ι (Q n) (stdBasis n r) * (L.map hOp).prod) := by
    induction L with
    | nil => simp
    | cons i L' ih =>
      rw [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc,
        hOp_mul_ι_std, smul_mul_assoc, smul_smul, mul_assoc, List.countP_cons]
      by_cases h : r = Sum.inl i ∨ r = Sum.inr i
      · simp [h, pow_succ]
      · simp [h]
  rw [zVol, hlist]
  have hc : (List.finRange n).countP (fun i => decide (r = Sum.inl i ∨ r = Sum.inr i)) = 1 := by
    rcases r with j | j
    · simp only [Sum.inl.injEq, reduceCtorEq, or_false]
      rw [List.countP_eq_length_filter]
      have hf : (List.finRange n).filter (fun i => decide (j = i)) = [j] := by
        refine pairwise_lt_ext ((List.pairwise_lt_finRange n).filter _) (by simp) fun x => ?_
        simp [List.mem_finRange, eq_comm]
      rw [hf, List.length_singleton]
    · simp only [reduceCtorEq, Sum.inr.injEq, false_or]
      rw [List.countP_eq_length_filter]
      have hf : (List.finRange n).filter (fun i => decide (j = i)) = [j] := by
        refine pairwise_lt_ext ((List.pairwise_lt_finRange n).filter _) (by simp) fun x => ?_
        simp [List.mem_finRange, eq_comm]
      rw [hf, List.length_singleton]
  rw [hc, pow_one, neg_one_smul]

private def orthoVec {n : ℕ} : (Fin n ⊕ Fin n) → V n
  | Sum.inl i => stdBasis n (Sum.inl i) + stdBasis n (Sum.inr i)
  | Sum.inr i => Complex.I • (stdBasis n (Sum.inl i) - stdBasis n (Sum.inr i))

private lemma B_orthoVec {n : ℕ} (a b : Fin n ⊕ Fin n) :
    B n (orthoVec a) (orthoVec b) = if a = b then 2 else 0 := by
  rcases a with i | i <;> rcases b with j | j
  · simp only [orthoVec, map_add, LinearMap.add_apply, B_stdBasis_eq, Sum.swap]
    by_cases hij : i = j <;> simp [hij]; norm_num
  · simp only [orthoVec, map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, B_stdBasis_eq, Sum.swap, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]
  · simp only [orthoVec, map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, B_stdBasis_eq, Sum.swap, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]
  · simp only [orthoVec, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      B_stdBasis_eq, Sum.swap, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp; ring_nf; simp [Complex.I_sq]
    · simp [hij]

private lemma Q_orthoVec {n : ℕ} (a : Fin n ⊕ Fin n) : Q n (orthoVec a) = 1 := by
  dsimp only [Q, orthoVec, stdBasis]
  rcases a with i | i
  · simp [Pi.add_apply, Pi.single_apply, eq_comm]
  · simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eq_comm]

private lemma orthoVec_span {n : ℕ} :
    Submodule.span ℂ (Set.range (orthoVec (n := n))) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ r : Fin n ⊕ Fin n, v r • stdBasis n r := by
    ext k; simp [stdBasis, Pi.single_apply]
  rw [hv]
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
  rcases r with i | i
  · have h : stdBasis n (Sum.inl i) =
        (1 / 2 : ℂ) • orthoVec (Sum.inl i) - (Complex.I / 2) • orthoVec (Sum.inr i) := by
      simp only [orthoVec, smul_sub, smul_smul]
      have hI : (Complex.I / 2) * Complex.I = -(1 / 2 : ℂ) := by
        calc
          (Complex.I / 2) * Complex.I = Complex.I ^ 2 / 2 := by ring
          _ = -1 / 2 := by rw [Complex.I_sq]
          _ = -(1 / 2 : ℂ) := by ring
      rw [hI]
      module
    rw [h]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩))
  · have h : stdBasis n (Sum.inr i) =
        (1 / 2 : ℂ) • orthoVec (Sum.inl i) + (Complex.I / 2) • orthoVec (Sum.inr i) := by
      simp only [orthoVec, smul_sub, smul_smul]
      have hI : (Complex.I / 2) * Complex.I = -(1 / 2 : ℂ) := by
        calc
          (Complex.I / 2) * Complex.I = Complex.I ^ 2 / 2 := by ring
          _ = -1 / 2 := by rw [Complex.I_sq]
          _ = -(1 / 2 : ℂ) := by ring
      rw [hI]
      module
    rw [h]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩))

private noncomputable def basisOrtho {n : ℕ} :
    Module.Basis (Fin n ⊕ Fin n) ℂ (V n) :=
  have hfin : Module.finrank ℂ (V n) = Fintype.card (Fin n ⊕ Fin n) := by
    simp [V]
  basisOfTopLeSpanOfCardEqFinrank orthoVec orthoVec_span.ge hfin.symm

private lemma basisOrtho_apply {n : ℕ} (a : Fin n ⊕ Fin n) :
    basisOrtho a = orthoVec a := by
  simp [basisOrtho]

private def prodCliffOrtho {n : ℕ} (L : List (Fin n ⊕ Fin n)) : CliffordAlgebra (Q n) :=
  (L.map (fun a => CliffordAlgebra.ι (Q n) (orthoVec a))).prod

private def prodExtOrtho {n : ℕ} (L : List (Fin n ⊕ Fin n)) : ExteriorAlgebra ℂ (V n) :=
  (L.map (fun a => ExteriorAlgebra.ι ℂ (orthoVec a))).prod

private lemma equivExterior_prodCliffOrtho {n : ℕ} (L : List (Fin n ⊕ Fin n)) (hL : L.Nodup) :
    CliffordAlgebra.equivExterior (Q n) (prodCliffOrtho L) = prodExtOrtho L := by
  induction L with
  | nil =>
    simp [prodCliffOrtho, prodExtOrtho, CliffordAlgebra.equivExterior]
  | cons a L' ih =>
    rw [List.nodup_cons] at hL
    have ih' := ih hL.2
    simp only [prodCliffOrtho, prodExtOrtho, List.map_cons, List.prod_cons] at ih' ⊢
    simp only [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply] at ih' ⊢
    rw [CliffordAlgebra.changeForm_ι_mul, ih']
    have hcon : CliffordAlgebra.contractLeft (QuadraticMap.associated (-Q n) (orthoVec a))
        ((L'.map (fun x => ExteriorAlgebra.ι ℂ (orthoVec x))).prod) = 0 := by
      have ha' := hL.1
      clear ih hL ih'
      induction L' with
      | nil => simp
      | cons b L'' ih'' =>
        simp only [List.mem_cons, not_or] at ha'
        rw [List.map_cons, List.prod_cons, CliffordAlgebra.contractLeft_ι_mul]
        have hzero : QuadraticMap.associated (-Q n) (orthoVec a) (orthoVec b) = 0 := by
          rw [associated_neg_Q, B_orthoVec, if_neg ha'.1, mul_zero]
        rw [hzero, zero_smul, zero_sub, ih'' ha'.2, mul_zero, neg_zero]
    rw [hcon, sub_zero]

private lemma ortho_pair_eq_hOp {n : ℕ} (i : Fin n) :
    CliffordAlgebra.ι (Q n) (orthoVec (Sum.inl i)) *
      CliffordAlgebra.ι (Q n) (orthoVec (Sum.inr i)) = Complex.I • hOp i := by
  simp only [orthoVec, map_add, map_smul, map_sub, mul_smul_comm, smul_mul_assoc,
    add_mul, mul_add, sub_mul, mul_sub]
  have hi_inl : CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inl i)) *
      CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inl i)) = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, Q_stdBasis_eq, map_zero]
  have hi_inr : CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr i)) *
      CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr i)) = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, Q_stdBasis_eq, map_zero]
  have hswap : CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inl i)) *
      CliffordAlgebra.ι (Q n) (stdBasis n (Sum.inr i)) = 1 - vacStep i := by
    rw [vacStep, ι_std_mul_swap (Sum.inl i) (Sum.inr i)]
    simp [Sum.swap]
  rw [hi_inl, hi_inr, hswap]
  simp only [hOp, vacStep]
  module

private def allOrthoList (n : ℕ) : List (Fin n ⊕ Fin n) :=
  (List.finRange n).flatMap (fun i => [Sum.inl i, Sum.inr i])

private lemma zVol_eq_prodCliffOrtho {n : ℕ} :
    prodCliffOrtho (allOrthoList n) = (Complex.I ^ n) • zVol n := by
  have haux (L : List (Fin n)) :
      prodCliffOrtho (L.flatMap (fun i => [Sum.inl i, Sum.inr i])) =
        (Complex.I ^ L.length) • (L.map hOp).prod := by
    induction L with
    | nil => simp [prodCliffOrtho]
    | cons i L' ih =>
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append]
      simp only [prodCliffOrtho, List.map_cons, List.prod_cons] at ih ⊢
      rw [← mul_assoc, ortho_pair_eq_hOp, smul_mul_assoc, ih, mul_smul_comm, smul_smul,
        List.length_cons, pow_succ']
  simpa [allOrthoList, zVol] using haux (List.finRange n)

private lemma prodCliffOrtho_swap {n : ℕ} {a b : Fin n ⊕ Fin n} (hab : a ≠ b) :
    CliffordAlgebra.ι (Q n) (orthoVec a) * CliffordAlgebra.ι (Q n) (orthoVec b) =
      - (CliffordAlgebra.ι (Q n) (orthoVec b) * CliffordAlgebra.ι (Q n) (orthoVec a)) := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [CliffordAlgebra.ι_mul_ι_add_swap]
  have hpol : QuadraticMap.polar (Q n) (orthoVec a) (orthoVec b) = B n (orthoVec a) (orthoVec b) :=
    polar_Q_eq_B _ _
  rw [hpol, B_orthoVec, if_neg hab, map_zero]

private lemma prodCliffOrtho_sq {n : ℕ} (a : Fin n ⊕ Fin n) :
    CliffordAlgebra.ι (Q n) (orthoVec a) * CliffordAlgebra.ι (Q n) (orthoVec a) = 1 := by
  rw [CliffordAlgebra.ι_sq_scalar, Q_orthoVec, map_one]

private def removeFirst {α : Type*} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: L => if b = a then L else b :: removeFirst a L

private lemma mem_removeFirst_sub {α : Type*} [DecidableEq α] {a x : α} {L : List α}
    (hx : x ∈ removeFirst a L) : x ∈ L := by
  induction L with
  | nil => simp [removeFirst] at hx
  | cons b L' ih =>
    dsimp only [removeFirst] at hx
    split_ifs at hx with hba
    · exact List.mem_cons_of_mem _ hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hx')

private lemma nodup_removeFirst {α : Type*} [DecidableEq α] (a : α) {L : List α}
    (hL : L.Nodup) : (removeFirst a L).Nodup := by
  induction L with
  | nil => simp [removeFirst]
  | cons b L' ih =>
    rw [List.nodup_cons] at hL
    dsimp only [removeFirst]
    split_ifs with hba
    · exact hL.2
    · rw [List.nodup_cons]
      exact ⟨fun hmem => hL.1 (mem_removeFirst_sub hmem), ih hL.2⟩

private lemma mem_removeFirst {α : Type*} [DecidableEq α] {a x : α} {L : List α}
    (hxa : x ≠ a) (hx : x ∈ L) : x ∈ removeFirst a L := by
  induction L with
  | nil => simp at hx
  | cons b L' ih =>
    dsimp only [removeFirst]
    split_ifs with hba
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd hba hxa
      · exact hx'
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hx')

private lemma length_removeFirst_of_mem {α : Type*} [DecidableEq α] {a : α} {L : List α}
    (ha : a ∈ L) : (removeFirst a L).length + 1 = L.length := by
  induction L with
  | nil => simp at ha
  | cons b L' ih =>
    dsimp only [removeFirst]
    split_ifs with hba
    · simp
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact absurd rfl hba
      · simp [ih ha']

private lemma prodCliffOrtho_cons {n : ℕ} (a : Fin n ⊕ Fin n) (L : List (Fin n ⊕ Fin n)) :
    prodCliffOrtho (a :: L) = CliffordAlgebra.ι (Q n) (orthoVec a) * prodCliffOrtho L := rfl

private lemma prodCliffOrtho_mul_ι_mem {n : ℕ} (M : List (Fin n ⊕ Fin n)) (hM : M.Nodup)
    (a : Fin n ⊕ Fin n) (ha : a ∈ M) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      prodCliffOrtho M * CliffordAlgebra.ι (Q n) (orthoVec a) =
        s • prodCliffOrtho (removeFirst a M) := by
  induction M with
  | nil => simp at ha
  | cons b M' ih =>
    rw [List.nodup_cons] at hM
    by_cases hab : b = a
    · subst hab
      have her : removeFirst b (b :: M') = M' := by simp [removeFirst]
      rw [her]
      have hcomm (L : List (Fin n ⊕ Fin n)) (hb : b ∉ L) :
          prodCliffOrtho L * CliffordAlgebra.ι (Q n) (orthoVec b) =
            (-1 : ℂ) ^ L.length • (CliffordAlgebra.ι (Q n) (orthoVec b) * prodCliffOrtho L) := by
        induction L with
        | nil => simp [prodCliffOrtho]
        | cons c L'' ih'' =>
          simp only [List.mem_cons, not_or] at hb
          rw [prodCliffOrtho_cons, mul_assoc, ih'' hb.2, mul_smul_comm, ← mul_assoc,
            prodCliffOrtho_swap (Ne.symm hb.1), neg_mul, smul_neg, mul_assoc, ← prodCliffOrtho_cons,
            List.length_cons, pow_succ', ← neg_one_smul ℂ, smul_smul, neg_one_mul]
      refine ⟨(-1 : ℂ) ^ M'.length, ?_, ?_⟩
      · rcases Nat.even_or_odd M'.length with h | h
        · left; exact h.neg_one_pow
        · right; exact h.neg_one_pow
      · rw [prodCliffOrtho_cons, mul_assoc, hcomm M' hM.1, mul_smul_comm, ← mul_assoc,
          prodCliffOrtho_sq, one_mul]
    · rcases List.mem_cons.mp ha with hba | ha'
      · exact (hab hba.symm).elim
      · obtain ⟨s, hs, ih'⟩ := ih hM.2 ha'
        refine ⟨s, hs, ?_⟩
        have her : removeFirst a (b :: M') = b :: removeFirst a M' := by
          simp [removeFirst, hab]
        rw [her, prodCliffOrtho_cons, prodCliffOrtho_cons, mul_assoc, ih', mul_smul_comm]

private lemma prodCliffOrtho_mul_list {n : ℕ} (M L : List (Fin n ⊕ Fin n)) (hM : M.Nodup)
    (hL : L.Nodup) (hsub : ∀ x ∈ L, x ∈ M) :
    ∃ (M' : List (Fin n ⊕ Fin n)) (s : ℂ), M'.Nodup ∧ M'.length + L.length = M.length ∧
      (s = 1 ∨ s = -1) ∧ prodCliffOrtho M * prodCliffOrtho L = s • prodCliffOrtho M' := by
  induction L generalizing M with
  | nil =>
    exact ⟨M, 1, hM, by simp, Or.inl rfl, by simp [prodCliffOrtho]⟩
  | cons a L' ih =>
    rw [List.nodup_cons] at hL
    have haM : a ∈ M := hsub a (List.mem_cons_self ..)
    obtain ⟨s₁, hs₁, hstep⟩ := prodCliffOrtho_mul_ι_mem M hM a haM
    have hM'nd : (removeFirst a M).Nodup := nodup_removeFirst a hM
    have hsub' : ∀ x ∈ L', x ∈ removeFirst a M := fun x hx =>
      mem_removeFirst (fun hxa => hL.1 (hxa ▸ hx)) (hsub x (List.mem_cons_of_mem _ hx))
    obtain ⟨M', s₂, hM'nd', hlen, hs₂, ih'⟩ := ih (removeFirst a M) hM'nd hL.2 hsub'
    refine ⟨M', s₁ * s₂, hM'nd', ?_, by rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp, ?_⟩
    · have hler := length_removeFirst_of_mem haM
      rw [List.length_cons]
      omega
    · rw [prodCliffOrtho_cons, ← mul_assoc, hstep, smul_mul_assoc, ih', smul_smul]

private lemma equivExterior_mem_of_mem_cliffSub {n k : ℕ} {x : CliffordAlgebra (Q n)}
    (hx : x ∈ cliffSub n k) :
    CliffordAlgebra.equivExterior (Q n) x ∈ ⋀[ℂ]^k (V n) := by
  rcases hx with ⟨y, hy, rfl⟩
  change (CliffordAlgebra.equivExterior (Q n)) ((CliffordAlgebra.equivExterior (Q n)).symm y) ∈
    ⋀[ℂ]^k (V n)
  rwa [LinearEquiv.apply_symm_apply]

private lemma list_ι_V_mem_extPower {n m : ℕ} (f : Fin m → V n) :
    (List.ofFn fun j : Fin m => ExteriorAlgebra.ι ℂ (f j)).prod ∈
      LinearMap.range (ExteriorAlgebra.ι ℂ : V n →ₗ[ℂ] ExteriorAlgebra ℂ (V n)) ^ m := by
  induction m with
  | zero => simp [pow_zero]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (ih (f ∘ Fin.succ))

private lemma cliffSub_mem_span_prodCliffOrtho {n k : ℕ} {x : CliffordAlgebra (Q n)}
    (hx : x ∈ cliffSub n k) :
    x ∈ Submodule.span ℂ {z : CliffordAlgebra (Q n) |
      ∃ L : List (Fin n ⊕ Fin n), L.Nodup ∧ L.length = k ∧ z = prodCliffOrtho L} := by
  classical
  let _ : LinearOrder (Fin n ⊕ Fin n) := linearOrderOfSTO WellOrderingRel
  have hmem : CliffordAlgebra.equivExterior (Q n) x ∈ ⋀[ℂ]^k (V n) :=
    equivExterior_mem_of_mem_cliffSub hx
  have h1 : (⟨CliffordAlgebra.equivExterior (Q n) x, hmem⟩ : ↥(⋀[ℂ]^k (V n))) ∈
      Submodule.span ℂ (Set.range ((basisOrtho (n := n)).exteriorPower k)) := by
    rw [((basisOrtho (n := n)).exteriorPower k).span_eq]; trivial
  have hspan : CliffordAlgebra.equivExterior (Q n) x ∈
      Submodule.span ℂ (Set.range (fun s : Set.powersetCard (Fin n ⊕ Fin n) k =>
        ((basisOrtho (n := n)).exteriorPower k s : ExteriorAlgebra ℂ (V n)))) := by
    have h2 := Submodule.mem_map_of_mem h1 (f := (⋀[ℂ]^k (V n)).subtype)
    rwa [Submodule.map_span, ← Set.range_comp] at h2
  have hx_span : x ∈ Submodule.span ℂ (Set.range (fun s : Set.powersetCard (Fin n ⊕ Fin n) k =>
      (CliffordAlgebra.equivExterior (Q n)).symm
        ((basisOrtho (n := n)).exteriorPower k s : ExteriorAlgebra ℂ (V n)))) := by
    have h2 := Submodule.mem_map_of_mem hspan (f := (CliffordAlgebra.equivExterior (Q n)).symm.toLinearMap)
    rw [Submodule.map_span, ← Set.range_comp] at h2
    change (CliffordAlgebra.equivExterior (Q n)).symm (CliffordAlgebra.equivExterior (Q n) x) ∈ _ at h2
    rwa [LinearEquiv.symm_apply_apply] at h2
  refine Submodule.span_mono ?_ hx_span
  rintro _ ⟨s, rfl⟩
  let e := Set.powersetCard.ofFinEmbEquiv.symm s
  let L : List (Fin n ⊕ Fin n) := List.ofFn e
  have hL_nd : L.Nodup := by rw [List.nodup_ofFn]; exact e.injective
  have hL_len : L.length = k := List.length_ofFn
  have hbasis_eq : ((basisOrtho (n := n)).exteriorPower k s : ExteriorAlgebra ℂ (V n)) = prodExtOrtho L := by
    rw [← ExteriorAlgebra.basis_eq_coe_basis, ExteriorAlgebra.basis_apply_powersetCard]
    dsimp only [ExteriorAlgebra.ιMulti_family]
    rw [ExteriorAlgebra.ιMulti_apply]
    simp [prodExtOrtho, L, e, Function.comp_def, basisOrtho_apply]
  refine ⟨L, hL_nd, hL_len, ?_⟩
  dsimp only
  rw [hbasis_eq, ← equivExterior_prodCliffOrtho L hL_nd, LinearEquiv.symm_apply_apply]

private lemma zVol_mul_cliffSub {n k : ℕ} (hk : k ≤ 2 * n) {x : CliffordAlgebra (Q n)}
    (hx : x ∈ cliffSub n k) :
    zVol n * x ∈ cliffSub n (2 * n - k) := by
  rw [show zVol n * x = LinearMap.mulLeft ℂ (zVol n) x from rfl]
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by simp only [LinearMap.mulLeft_apply, mul_add] at ha hb ⊢; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by simp only [LinearMap.mulLeft_apply, mul_smul_comm] at ha ⊢; exact Submodule.smul_mem _ c ha)
    (cliffSub_mem_span_prodCliffOrtho hx)
  rintro y ⟨L, hL_nd, hL_len, rfl⟩
  simp only [LinearMap.mulLeft_apply]
  have hall_nd : (allOrthoList n).Nodup := by
    rw [allOrthoList, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      simp
    · exact (List.pairwise_lt_finRange n).imp (fun {a b} h => by
        intro x hx1 hx2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h1 | h1 <;> simp at h1 <;>
          exact absurd h1 (ne_of_lt h))
  have hall_len : (allOrthoList n).length = 2 * n := by
    rw [allOrthoList, List.length_flatMap]
    simp
    omega
  have hall_mem (a : Fin n ⊕ Fin n) : a ∈ allOrthoList n := by
    rw [allOrthoList, List.mem_flatMap]
    rcases a with i | i
    · exact ⟨i, List.mem_finRange i, by simp⟩
    · exact ⟨i, List.mem_finRange i, by simp⟩
  obtain ⟨M', sc, hM'nd, hM'len, _, hmul⟩ :=
    prodCliffOrtho_mul_list (allOrthoList n) L hall_nd hL_nd (fun x _ => hall_mem x)
  have hz_eq : zVol n = ((-Complex.I) ^ n) • prodCliffOrtho (allOrthoList n) := by
    rw [zVol_eq_prodCliffOrtho, smul_smul]
    have hpow : (-Complex.I) ^ n * Complex.I ^ n = 1 := by
      rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
    rw [hpow, one_smul]
  rw [hz_eq, smul_mul_assoc, hmul, smul_smul]
  refine Submodule.smul_mem _ _ ?_
  have hlenM' : M'.length = 2 * n - k := by omega
  have hext : prodExtOrtho M' ∈ ⋀[ℂ]^(2 * n - k) (V n) := by
    let f : Fin (2 * n - k) → V n := fun j => orthoVec M'[Fin.cast hlenM'.symm j]
    have hprod : prodExtOrtho M' = (List.ofFn (fun j : Fin (2 * n - k) =>
        ExteriorAlgebra.ι ℂ (f j))).prod := by
      simp only [prodExtOrtho]
      congr 1
      refine List.ext_getElem (by simp [hlenM']) fun i hi1 hi2 => ?_
      simp [f]
    rw [hprod]
    exact list_ι_V_mem_extPower f
  refine ⟨prodExtOrtho M', hext, ?_⟩
  change (CliffordAlgebra.equivExterior (Q n)).symm (prodExtOrtho M') = prodCliffOrtho M'
  rw [← equivExterior_prodCliffOrtho M' hM'nd, LinearEquiv.symm_apply_apply]

private lemma cliffSub_le_evenOdd_action {n k : ℕ} (x : CliffordAlgebra (Q n))
    (hx : x ∈ cliffSub n k) (p : ZMod 2) (s : S n) (hs : s ∈ halfSpin n p) :
    cliffAction n x s ∈ halfSpin n (p + (k : ZMod 2)) := by
  have hvec (v : V n) (i : ZMod 2) {z : S n} (hz : z ∈ halfSpin n i) :
      cliffVec n v z ∈ halfSpin n (i + 1) := by
    change cliffVec n v z ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) (i + 1)
    change z ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) i at hz
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm i 1]
      exact SetLike.mul_mem_graded
        (CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm ℂ (W n)) _) hz
    · refine CliffordAlgebra.evenOdd_induction (Q := (0 : QuadraticForm ℂ (W n))) i
        (motive := fun w _ =>
          CliffordAlgebra.contractLeft (dualDot n fun i => v (Sum.inr i)) w ∈
            CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) (i + 1))
        ?_ ?_ ?_ z hz
      · intro w hw
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]) with
          rfl | rfl
        · have hval : ZMod.val (0 : ZMod 2) = 0 := rfl
          rw [hval, pow_zero, Submodule.one_eq_span, Submodule.mem_span_singleton] at hw
          obtain ⟨r, rfl⟩ := hw
          rw [← Algebra.algebraMap_eq_smul_one, CliffordAlgebra.contractLeft_algebraMap]
          exact Submodule.zero_mem _
        · have hval : ZMod.val (1 : ZMod 2) = 1 := rfl
          rw [hval, pow_one] at hw
          obtain ⟨y, rfl⟩ := hw
          change CliffordAlgebra.contractLeft (dualDot n fun i => v (Sum.inr i))
              (ExteriorAlgebra.ι ℂ y) ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) 0
          rw [CliffordAlgebra.contractLeft_ι, Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ _
            (Submodule.one_le.mp (CliffordAlgebra.one_le_evenOdd_zero _))
      · intro a b _ _ iha ihb
        rw [map_add]
        exact Submodule.add_mem _ iha ihb
      · intro m₁ m₂ u hu ihu
        rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul,
          mul_sub, mul_smul_comm]
        refine Submodule.sub_mem _ ?_ (Submodule.sub_mem _ ?_ ?_)
        · exact Submodule.smul_mem _ _
            (add_comm (1 : ZMod 2) i ▸
              SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ m₂) hu)
        · exact Submodule.smul_mem _ _
            (add_comm (1 : ZMod 2) i ▸
              SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ m₁) hu)
        · have hm1 := SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ m₂) ihu
          have hm2 := SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ m₁) hm1
          have hidx : (1 : ZMod 2) + (1 + (i + 1)) = i + 1 := by
            rw [← add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, zero_add]
          rw [hidx] at hm2
          exact hm2
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha)
    (cliffSub_mem_span_prodCliffOrtho hx)
  rintro y ⟨L, _, hL_len, rfl⟩
  have hlist (L' : List (Fin n ⊕ Fin n)) :
      cliffAction n (prodCliffOrtho L') s ∈ halfSpin n (p + (L'.length : ZMod 2)) := by
    induction L' with
    | nil => simpa [prodCliffOrtho] using hs
    | cons a L'' ih'' =>
      rw [prodCliffOrtho_cons, map_mul, Module.End.mul_apply]
      have hact : cliffAction n (CliffordAlgebra.ι (Q n) (orthoVec a)) = cliffVec n (orthoVec a) := by
        dsimp [cliffAction]
        rw [CliffordAlgebra.lift_ι_apply]
      rw [hact, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha := hvec (orthoVec a) (p + (L''.length : ZMod 2)) ih''
      rwa [← add_assoc]
  simpa [hL_len] using hlist L

private lemma spinForm_halfSpin_zero {n : ℕ} (p q : ZMod 2) (hpq : p + q ≠ (n : ZMod 2))
    {s₁ s₂ : S n} (h₁ : s₁ ∈ halfSpin n p) (h₂ : s₂ ∈ halfSpin n q) :
    spinForm n s₁ s₂ = 0 := by
  have hs1 : s₁ ∈ Submodule.span ℂ {z : S n | ∃ J : Finset (Fin n), (J.card : ZMod 2) = p ∧ z = basisS J} := by
    change s₁ ∈ (halfSpin n p).toSubmodule at h₁
    rwa [halfSpin_eq_span p] at h₁
  have hs2 : s₂ ∈ Submodule.span ℂ {z : S n | ∃ K : Finset (Fin n), (K.card : ZMod 2) = q ∧ z = basisS K} := by
    change s₂ ∈ (halfSpin n q).toSubmodule at h₂
    rwa [halfSpin_eq_span q] at h₂
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
    (fun c a _ ha => by rw [map_smul, LinearMap.smul_apply, ha, smul_zero]) hs1
  rintro _ ⟨J, hJ, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hs2
  rintro _ ⟨K, hK, rfl⟩
  rw [spinForm_basisS_eq J K]
  split_ifs with hJK
  · exfalso
    apply hpq
    subst hJK
    rw [← hJ, ← hK]
    have hkc := Finset.card_compl_add_card K
    rw [Fintype.card_fin] at hkc
    have hkcZ : ((Kᶜ.card + K.card : ℕ) : ZMod 2) = (n : ZMod 2) :=
      congrArg (fun m : ℕ => (m : ZMod 2)) hkc
    simpa only [Nat.cast_add] using hkcZ
  · rfl

private lemma ι_mul_zVol {n : ℕ} (v : V n) :
    CliffordAlgebra.ι (Q n) v * zVol n = - (zVol n * CliffordAlgebra.ι (Q n) v) := by
  rw [zVol_mul_ι, neg_neg]

private lemma cliffSub_mul_zVol {n k : ℕ} {x : CliffordAlgebra (Q n)} (hx : x ∈ cliffSub n k) :
    x * zVol n = (-1 : ℂ) ^ k • (zVol n * x) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [add_mul, mul_add, smul_add, ha, hb])
    (fun c a _ ha => by rw [smul_mul_assoc, mul_smul_comm, ha, smul_comm])
    (cliffSub_mem_span_prodCliffOrtho hx)
  rintro y ⟨L, _, hL_len, rfl⟩
  have hlist (L' : List (Fin n ⊕ Fin n)) :
      prodCliffOrtho L' * zVol n = (-1 : ℂ) ^ L'.length • (zVol n * prodCliffOrtho L') := by
    induction L' with
    | nil => simp [prodCliffOrtho]
    | cons a L'' ih'' =>
      rw [prodCliffOrtho_cons, List.length_cons, mul_assoc, ih'', mul_smul_comm, ← mul_assoc,
        ι_mul_zVol, neg_mul, smul_neg, mul_assoc, pow_succ', ← neg_one_smul ℂ, smul_smul,
        neg_one_mul]
  simpa [hL_len] using hlist L

private lemma matchedClifford_lie_submodule (n : ℕ) :
    ∃ M : LieSubmodule ℂ (g n) (CliffordAlgebra (Q n)), M.toSubmodule = matchedClifford n := by
  refine ⟨⟨matchedClifford n, ?_⟩, rfl⟩
  intro A x hx
  refine Submodule.iSup_induction' _ (motive := fun z _ => ⁅A, z⁆ ∈ matchedClifford n)
    (fun ⟨k, hk⟩ y hy => ?_) (by simp)
    (fun a b _ _ ha hb => by rw [lie_add]; exact Submodule.add_mem _ ha hb) hx
  refine Submodule.mem_iSup_of_mem ⟨k, hk⟩ ?_
  rcases hy with ⟨z, hz, rfl⟩
  change ⁅A, (CliffordAlgebra.equivExterior (Q n)).symm z⁆ ∈ cliffSub n k
  rw [← equivExterior_symm_equivariant]
  exact ⟨⁅A, z⁆, (wedgeRep n k).lie_mem hz, rfl⟩

private lemma cliffSub_lie_submodule (n k : ℕ) :
    ∃ C : LieSubmodule ℂ (g n) (CliffordAlgebra (Q n)),
      C.toSubmodule = cliffSub n k ∧
      Nonempty (↥C ≃ₗ⁅ℂ, g n⁆ ↥(wedgeRep n k)) := by
  let C : LieSubmodule ℂ (g n) (CliffordAlgebra (Q n)) :=
    { toSubmodule := cliffSub n k
      lie_mem := by
        intro A x hx
        rcases hx with ⟨z, hz, rfl⟩
        change ⁅A, (CliffordAlgebra.equivExterior (Q n)).symm z⁆ ∈ cliffSub n k
        rw [← equivExterior_symm_equivariant]
        exact ⟨⁅A, z⁆, (wedgeRep n k).lie_mem hz, rfl⟩ }
  refine ⟨C, rfl, ⟨?_⟩⟩
  exact
    { toFun := fun x => ⟨CliffordAlgebra.equivExterior (Q n) x.1, by
        rcases x.2 with ⟨z, hz, hzx⟩
        rw [← hzx]
        change (CliffordAlgebra.equivExterior (Q n))
          ((CliffordAlgebra.equivExterior (Q n)).symm z) ∈ wedgeRep n k
        rw [LinearEquiv.apply_symm_apply]
        exact hz⟩
      invFun := fun z => ⟨(CliffordAlgebra.equivExterior (Q n)).symm z.1, ⟨z.1, z.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul _ c x.1)
      map_lie' := fun {A x} => Subtype.ext (equivExterior_equivariant A x.1)
      left_inv := fun x => Subtype.ext ((CliffordAlgebra.equivExterior (Q n)).symm_apply_apply x.1)
      right_inv := fun z => Subtype.ext ((CliffordAlgebra.equivExterior (Q n)).apply_symm_apply z.1) }

private lemma matchedClifford_basis_finrank {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ ↥(matchedClifford n) = 2 ^ (2 * n - 2) := by
  classical
  let _ : LinearOrder (Fin n ⊕ Fin n) := linearOrderOfSTO WellOrderingRel
  let b0 : Module.Basis (Fin n ⊕ Fin n) ℂ (V n) := Pi.basisFun ℂ (Fin n ⊕ Fin n)
  let bE := b0.ExteriorAlgebra
  let P := {A : Finset (Fin n ⊕ Fin n) // A.card < n ∧ A.card % 2 = (n - 1) % 2}
  let f : P → ↥(matchedClifford n) := fun A =>
    ⟨(CliffordAlgebra.equivExterior (Q n)).symm (bE A.1), by
      refine Submodule.mem_iSup_of_mem ⟨A.1.card, A.2⟩ ?_
      refine ⟨bE A.1, ?_, rfl⟩
      rw [ExteriorAlgebra.basis_eq_coe_basis b0 ⟨A.1, rfl⟩]
      exact (b0.exteriorPower A.1.card ⟨A.1, rfl⟩).2⟩
  have hli : LinearIndependent ℂ f := by
    have hsub : (matchedClifford n).subtype ∘ f =
        (CliffordAlgebra.equivExterior (Q n)).symm.toLinearMap ∘ (bE ∘ Subtype.val) := rfl
    refine LinearIndependent.of_comp (matchedClifford n).subtype ?_
    rw [hsub]
    exact (bE.linearIndependent.comp _ Subtype.val_injective).map'
      (CliffordAlgebra.equivExterior (Q n)).symm.toLinearMap (LinearEquiv.ker _)
  have hsp : Submodule.span ℂ (Set.range f) = ⊤ := by
    apply LinearMap.map_injective (Submodule.ker_subtype (matchedClifford n))
    rw [LinearMap.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    have hcomp : (matchedClifford n).subtype ∘ f =
        (CliffordAlgebra.equivExterior (Q n)).symm.toLinearMap ∘ (bE ∘ Subtype.val) := rfl
    rw [hcomp, Set.range_comp, ← Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro z ⟨A, rfl⟩
      refine Submodule.mem_comap.mpr ?_
      refine Submodule.mem_iSup_of_mem ⟨A.1.card, A.2⟩ ?_
      refine ⟨bE A.1, ?_, rfl⟩
      rw [ExteriorAlgebra.basis_eq_coe_basis b0 ⟨A.1, rfl⟩]
      exact (b0.exteriorPower A.1.card ⟨A.1, rfl⟩).2
    · refine iSup_le fun ⟨k, hk⟩ => ?_
      rintro _ ⟨y, hy, rfl⟩
      have hsub_sp : y ∈ Submodule.span ℂ (Set.range (bE ∘ Subtype.val : P → _)) := by
        have h1 : (⟨y, hy⟩ : ↥(⋀[ℂ]^k (V n))) ∈ Submodule.span ℂ (Set.range (b0.exteriorPower k)) := by
          rw [(b0.exteriorPower k).span_eq]; trivial
        have h2 := Submodule.mem_map_of_mem h1 (f := (⋀[ℂ]^k (V n)).subtype)
        rw [Submodule.map_span, ← Set.range_comp] at h2
        refine Submodule.span_mono ?_ h2
        rintro _ ⟨s, rfl⟩
        refine ⟨⟨s.1, by rw [s.2]; exact hk⟩, ?_⟩
        exact ExteriorAlgebra.basis_eq_coe_basis b0 s
      exact Submodule.mem_map_of_mem hsub_sp
  have hcard : Fintype.card P = 2 ^ (2 * n - 2) := by
    let EvenParity := {A : Finset (Fin n ⊕ Fin n) // A.card % 2 = (n - 1) % 2}
    let OddParity := {A : Finset (Fin n ⊕ Fin n) // A.card % 2 ≠ (n - 1) % 2}
    let a₀ : Fin n ⊕ Fin n := Sum.inl ⟨0, hn⟩
    let toggle : Finset (Fin n ⊕ Fin n) → Finset (Fin n ⊕ Fin n) := fun A =>
      if a₀ ∈ A then A.erase a₀ else insert a₀ A
    have htoggle_invol (A : Finset (Fin n ⊕ Fin n)) : toggle (toggle A) = A := by
      by_cases h : a₀ ∈ A
      · have ht : toggle A = A.erase a₀ := if_pos h
        rw [ht]
        dsimp [toggle]
        rw [if_neg (Finset.notMem_erase _ _), Finset.insert_erase h]
      · have ht : toggle A = insert a₀ A := if_neg h
        rw [ht]
        dsimp [toggle]
        rw [if_pos (Finset.mem_insert_self _ _), Finset.erase_insert h]
    have htoggle_mod (A : Finset (Fin n ⊕ Fin n)) :
        (toggle A).card % 2 = (n - 1) % 2 ↔ A.card % 2 ≠ (n - 1) % 2 := by
      dsimp [toggle]
      split_ifs with h
      · rw [Finset.card_erase_of_mem h]
        have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨a₀, h⟩
        omega
      · rw [Finset.card_insert_of_notMem h]
        omega
    have hpar_eq : Fintype.card EvenParity = Fintype.card OddParity :=
      Fintype.card_congr
        { toFun := fun A => ⟨toggle A.1, fun h => ((htoggle_mod A.1).mp h) A.2⟩
          invFun := fun A => ⟨toggle A.1, (htoggle_mod A.1).mpr A.2⟩
          left_inv := fun A => Subtype.ext (htoggle_invol A.1)
          right_inv := fun A => Subtype.ext (htoggle_invol A.1) }
    have hpar_sum : Fintype.card EvenParity + Fintype.card OddParity = 2 ^ (2 * n) := by
      have heq : EvenParity ⊕ OddParity ≃ Finset (Fin n ⊕ Fin n) :=
        { toFun := Sum.elim Subtype.val Subtype.val
          invFun := fun A => if h : A.card % 2 = (n - 1) % 2 then Sum.inl ⟨A, h⟩ else Sum.inr ⟨A, h⟩
          left_inv := by
            rintro (A | A)
            · dsimp; rw [dif_pos A.2]
            · dsimp; rw [dif_neg A.2]
          right_inv := fun A => by dsimp; split_ifs <;> rfl }
      rw [← Fintype.card_sum, Fintype.card_congr heq, Fintype.card_finset, Fintype.card_sum,
        Fintype.card_fin, two_mul]
    have hpar_val : Fintype.card EvenParity = 2 ^ (2 * n - 1) := by
      have hpow : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
        nth_rw 1 [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ']
      omega
    let P' := {A : Finset (Fin n ⊕ Fin n) // n < A.card ∧ A.card % 2 = (n - 1) % 2}
    have hcompl_card (A : Finset (Fin n ⊕ Fin n)) : Aᶜ.card = 2 * n - A.card := by
      have hc := Finset.card_compl_add_card A
      rw [Fintype.card_sum, Fintype.card_fin] at hc
      omega
    have hle_univ (A : Finset (Fin n ⊕ Fin n)) : A.card ≤ 2 * n := by
      have h := Finset.card_le_univ A
      rw [Fintype.card_sum, Fintype.card_fin, ← two_mul] at h
      exact h
    have hp_eq : Fintype.card P = Fintype.card P' :=
      Fintype.card_congr
        { toFun := fun A => ⟨A.1ᶜ, by have hle := hle_univ A.1; rw [hcompl_card]; have := A.2; omega⟩
          invFun := fun A => ⟨A.1ᶜ, by have hle := hle_univ A.1; rw [hcompl_card]; have := A.2; omega⟩
          left_inv := fun A => Subtype.ext (compl_compl A.1)
          right_inv := fun A => Subtype.ext (compl_compl A.1) }
    have hp_sum : Fintype.card P + Fintype.card P' = Fintype.card EvenParity := by
      have heq : P ⊕ P' ≃ EvenParity :=
        { toFun := Sum.elim (fun A => ⟨A.1, A.2.2⟩) (fun A => ⟨A.1, A.2.2⟩)
          invFun := fun A => if h : A.1.card < n then Sum.inl ⟨A.1, h, A.2⟩
            else Sum.inr ⟨A.1, by
              have hne : A.1.card ≠ n := fun hc => by have := A.2; rw [hc] at this; omega
              omega, A.2⟩
          left_inv := by
            rintro (A | A)
            · dsimp; rw [dif_pos A.2.1]
            · dsimp; rw [dif_neg (not_lt_of_gt A.2.1)]
          right_inv := fun A => by dsimp; split_ifs <;> rfl }
      rw [← Fintype.card_sum, Fintype.card_congr heq]
    have hpow2 : 2 ^ (2 * n - 1) = 2 * 2 ^ (2 * n - 2) := by
      nth_rw 1 [show 2 * n - 1 = (2 * n - 2) + 1 by omega, pow_succ']
    omega
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge), hcard]

private lemma matchedClifford_right_nondeg {n : ℕ} (hn : 1 ≤ n)
    (x : CliffordAlgebra (Q n)) (hx : x ∈ matchedClifford n)
    (hzero : ∀ t : ↥(SPlus n) ⊗[ℂ] ↥(SMinus n), spinPairing n t x = 0) :
    x = 0 := by
  classical
  have hx_act : ∀ s : S n, s ∈ SMinus n → cliffAction n x s = 0 := by
    intro s hs
    have hx_half : cliffAction n x s ∈ halfSpin n (n : ZMod 2) := by
      refine Submodule.iSup_induction' _
        (motive := fun y _ => cliffAction n y s ∈ halfSpin n (n : ZMod 2))
        (fun ⟨k, hk⟩ y hy => ?_) (by simp)
        (fun a b _ _ ha hb => by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb)
        hx
      have h1k : (1 : ZMod 2) + (k : ZMod 2) = (n : ZMod 2) := by
        have hkm : k % 2 = (n - 1) % 2 := hk.2
        have hn1 : n = (n - 1) + 1 := by omega
        have hkZ : (k : ZMod 2) = ((n - 1 : ℕ) : ZMod 2) := by
          rw [← ZMod.natCast_mod k 2, ← ZMod.natCast_mod (n - 1) 2, hkm]
        rw [hkZ, add_comm]
        conv_rhs => rw [hn1, Nat.cast_add, Nat.cast_one]
      simpa [h1k] using cliffSub_le_evenOdd_action y hy 1 s hs
    refine spinForm_nondeg_right (cliffAction n x s) fun s₁ => ?_
    have hc : IsCompl (SPlus n).toSubmodule (SMinus n).toSubmodule :=
      CliffordAlgebra.evenOdd_isCompl (0 : QuadraticForm ℂ (W n))
    have hs1 : s₁ ∈ (SPlus n).toSubmodule ⊔ (SMinus n).toSubmodule := by
      rw [hc.sup_eq_top]; trivial
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hs1
    rw [map_add, LinearMap.add_apply]
    have h_u : spinForm n u (cliffAction n x s) = 0 :=
      hzero (⟨u, hu⟩ ⊗ₜ ⟨s, hs⟩)
    have h_v : spinForm n v (cliffAction n x s) = 0 := by
      refine spinForm_halfSpin_zero 1 (n : ZMod 2) ?_ hv hx_half
      intro heq
      have h10 : (1 : ZMod 2) = 0 := by linear_combination heq
      exact absurd h10 (by decide)
    rw [h_u, h_v, add_zero]
  have hkill : cliffAction n (x * (1 - zVol n)) = 0 := by
    apply LinearMap.ext; intro s
    rw [LinearMap.zero_apply, map_mul, Module.End.mul_apply, map_sub, map_one,
      LinearMap.sub_apply, Module.End.one_apply]
    have hc := CliffordAlgebra.evenOdd_isCompl (0 : QuadraticForm ℂ (W n))
    have hs_mem : s ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) 0 ⊔
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) 1 := by
      rw [hc.sup_eq_top]; trivial
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hs_mem
    have hzu : cliffAction n (zVol n) u = u := cliffAction_zVol_SPlus hu
    have hzv : cliffAction n (zVol n) v = -v := cliffAction_zVol_SMinus hv
    rw [map_add, hzu, hzv]
    have hsub : u + v - (u + -v) = (2 : ℂ) • v := by module
    rw [hsub, map_smul, hx_act v hv, smul_zero]
  have hx_mul_z : x * (1 - zVol n) = 0 := (cliffAction_bijective n).1 (by simp [hkill])
  have hx_eq : x = x * zVol n := eq_of_sub_eq_zero (by simpa [mul_sub] using hx_mul_z)
  have hxz : x * zVol n = (-1 : ℂ) ^ (n - 1) • (zVol n * x) := by
    refine Submodule.iSup_induction' _
      (motive := fun y _ => y * zVol n = (-1 : ℂ) ^ (n - 1) • (zVol n * y))
      (fun ⟨k, hk⟩ y hy => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [add_mul, mul_add, smul_add, ha, hb]) hx
    rw [cliffSub_mul_zVol hy]
    congr 1
    have hp : k % 2 = (n - 1) % 2 := hk.2
    rcases Nat.even_or_odd k with hev | hodd
    · have h0 : k % 2 = 0 := Nat.even_iff.mp hev
      have h0' : (n - 1) % 2 = 0 := by omega
      have hev' : Even (n - 1) := Nat.even_iff.mpr h0'
      rw [hev.neg_one_pow, hev'.neg_one_pow]
    · have h1 : k % 2 = 1 := Nat.odd_iff.mp hodd
      have h1' : (n - 1) % 2 = 1 := by omega
      have hodd' : Odd (n - 1) := Nat.odd_iff.mpr h1'
      rw [hodd.neg_one_pow, hodd'.neg_one_pow]
  have hboth : x = (-1 : ℂ) ^ (n - 1) • (zVol n * x) := hx_eq.trans hxz
  have hz_mem : zVol n * x ∈ ⨆ k : {k : ℕ // k < n ∧ k % 2 = (n - 1) % 2},
      cliffSub n (2 * n - k.1) := by
    refine Submodule.iSup_induction' _
      (motive := fun y _ => zVol n * y ∈ ⨆ k : {k : ℕ // k < n ∧ k % 2 = (n - 1) % 2},
        cliffSub n (2 * n - k.1))
      (fun ⟨k, hk⟩ y hy => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb) hx
    refine Submodule.mem_iSup_of_mem ⟨k, hk⟩ ?_
    have hkn : k ≤ 2 * n := by have := hk.1; omega
    exact zVol_mul_cliffSub hkn hy
  have hext_x : CliffordAlgebra.equivExterior (Q n) x ∈
      ⨆ k : {k : ℕ // k < n}, ⋀[ℂ]^k.1 (V n) := by
    refine Submodule.iSup_induction' _
      (motive := fun y _ => CliffordAlgebra.equivExterior (Q n) y ∈
        ⨆ k : {k : ℕ // k < n}, ⋀[ℂ]^k.1 (V n))
      (fun ⟨k, hk⟩ y hy => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) hx
    exact Submodule.mem_iSup_of_mem ⟨k, hk.1⟩ (equivExterior_mem_of_mem_cliffSub hy)
  have hext_zx : CliffordAlgebra.equivExterior (Q n) x ∈
      ⨆ k : {k : ℕ // n < k}, ⋀[ℂ]^k.1 (V n) := by
    rw [hboth, map_smul]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.iSup_induction' _
      (motive := fun y _ => CliffordAlgebra.equivExterior (Q n) y ∈
        ⨆ k : {k : ℕ // n < k}, ⋀[ℂ]^k.1 (V n))
      (fun ⟨k, hk⟩ y hy => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) hz_mem
    refine Submodule.mem_iSup_of_mem ⟨2 * n - k, by have := hk.1; omega⟩ ?_
    exact equivExterior_mem_of_mem_cliffSub hy
  have hdisj : Disjoint (⨆ k : {k : ℕ // k < n}, ⋀[ℂ]^k.1 (V n))
      (⨆ k : {k : ℕ // n < k}, ⋀[ℂ]^k.1 (V n)) := by
    rw [Submodule.disjoint_def]
    intro z hz1 hz2
    have hcomp (m : ℕ) : DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i (V n)) z m = 0 := by
      have h1 : ∀ w ∈ (⨆ k : {k : ℕ // k < n}, ⋀[ℂ]^k.1 (V n)),
          ∀ j : ℕ, ¬ j < n → DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i (V n)) w j = 0 := by
        intro w hw
        refine Submodule.iSup_induction' _ (fun k u hu j hj => ?_) (fun j _ => by simp)
          (fun a b _ _ ha hb j hj => by
            rw [DirectSum.decompose_add, DirectSum.add_apply, ha j hj, hb j hj, add_zero])
          hw
        have hkj : k.1 ≠ j := by have := k.2; omega
        exact Subtype.ext (DirectSum.decompose_of_mem_ne _ hu hkj)
      have h2 : ∀ w ∈ (⨆ k : {k : ℕ // n < k}, ⋀[ℂ]^k.1 (V n)),
          ∀ j : ℕ, ¬ n < j → DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i (V n)) w j = 0 := by
        intro w hw
        refine Submodule.iSup_induction' _ (fun k u hu j hj => ?_) (fun j _ => by simp)
          (fun a b _ _ ha hb j hj => by
            rw [DirectSum.decompose_add, DirectSum.add_apply, ha j hj, hb j hj, add_zero])
          hw
        have hkj : k.1 ≠ j := by have := k.2; omega
        exact Subtype.ext (DirectSum.decompose_of_mem_ne _ hu hkj)
      by_cases hm : m < n
      · exact h2 z hz2 m (by omega)
      · exact h1 z hz1 m hm
    apply (DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i (V n))).injective
    rw [DirectSum.decompose_zero]
    ext m
    rw [hcomp m]
    rfl
  have hext0 : CliffordAlgebra.equivExterior (Q n) x = 0 :=
    (Submodule.disjoint_def.mp hdisj) _ hext_x hext_zx
  exact (CliffordAlgebra.equivExterior (Q n)).map_eq_zero_iff.mp hext0

private lemma bijective_of_flip_injective {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A] [Module.Free ℂ A]
    [AddCommGroup B] [Module ℂ B] [Module.Finite ℂ B]
    (hfin : Module.finrank ℂ A = Module.finrank ℂ B)
    (f : A →ₗ[ℂ] Module.Dual ℂ B) (hf : Function.Injective f.flip) :
    Function.Bijective f := by
  have hfin_dualA : Module.finrank ℂ B = Module.finrank ℂ (Module.Dual ℂ A) := by
    rw [Subspace.dual_finrank_eq, hfin]
  have hfin_dualB : Module.finrank ℂ A = Module.finrank ℂ (Module.Dual ℂ B) := by
    rw [Subspace.dual_finrank_eq, hfin]
  have hflip_bij : Function.Bijective f.flip :=
    ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_dualA).mp hf⟩
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ ha
    apply sub_eq_zero.mp
    by_contra hne
    let bA := Module.Free.chooseBasis ℂ A
    have hcoeff : ∃ i, bA.repr (a₁ - a₂) i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      apply bA.repr.injective
      exact Finsupp.ext fun i => by rw [hall i, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    obtain ⟨i, hi⟩ := hcoeff
    obtain ⟨y, hy⟩ := hflip_bij.2 (bA.dualBasis i)
    have h1 := LinearMap.congr_fun ha y
    have h2 : f.flip y (a₁ - a₂) = bA.dualBasis i (a₁ - a₂) := by rw [hy]
    simp only [LinearMap.flip_apply, map_sub] at h1 h2
    rw [h1, sub_self, eq_comm, ← map_sub, Module.Basis.dualBasis_apply] at h2
    exact hi h2
  exact ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_dualB).mp hf_inj⟩

private lemma matchedClifford_equiv {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : LieSubmodule ℂ (g n) (CliffordAlgebra (Q n)),
      M.toSubmodule = matchedClifford n ∧
      ∃ ψ : (↥(SPlus n) ⊗[ℂ] ↥(SMinus n)) ≃ₗ⁅ℂ, g n⁆ Module.Dual ℂ ↥M,
        ∀ (t : ↥(SPlus n) ⊗[ℂ] ↥(SMinus n)) (x : ↥M),
          ψ t x = spinPairing n t x.1 := by
  obtain ⟨M, hM⟩ := matchedClifford_lie_submodule n
  have _ : Module.Finite ℂ ↥(SPlus n) := by
    have h0 := finrank_halfSpin hn 0
    exact Module.finite_of_finrank_pos (by rw [h0]; positivity)
  have _ : Module.Finite ℂ ↥(SMinus n) := by
    have h1 := finrank_halfSpin hn 1
    exact Module.finite_of_finrank_pos (by rw [h1]; positivity)
  have hfin_T : Module.finrank ℂ (↥(SPlus n) ⊗[ℂ] ↥(SMinus n)) = 2 ^ (2 * n - 2) := by
    rw [Module.finrank_tensorProduct, finrank_halfSpin hn 0, finrank_halfSpin hn 1, ← pow_add]
    congr 1
    omega
  have hfin_M : Module.finrank ℂ ↥M = 2 ^ (2 * n - 2) := by
    have hfr := matchedClifford_basis_finrank hn
    have heq : ↥M ≃ₗ[ℂ] ↥(matchedClifford n) := LinearEquiv.ofEq _ _ hM
    rw [heq.finrank_eq, hfr]
  have _ : Module.Finite ℂ ↥M :=
    Module.finite_of_finrank_pos (by rw [hfin_M]; positivity)
  let ψ_lin : (↥(SPlus n) ⊗[ℂ] ↥(SMinus n)) →ₗ[ℂ] Module.Dual ℂ ↥M :=
    { toFun := fun t =>
        { toFun := fun x => spinPairing n t x.1
          map_add' := fun x y => by
            have hadd : (x + y).1 = x.1 + y.1 := rfl
            rw [hadd, map_add]
          map_smul' := fun c x => by rw [SetLike.val_smul, map_smul, RingHom.id_apply] }
      map_add' := fun t₁ t₂ => by ext x; simp
      map_smul' := fun c t => by ext x; simp }
  have hflip_inj : Function.Injective ψ_lin.flip := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    refine matchedClifford_right_nondeg hn (x.1 - y.1)
      (Submodule.sub_mem _ (hM ▸ x.2) (hM ▸ y.2)) fun t => ?_
    have h1 := LinearMap.congr_fun hxy t
    simp only [LinearMap.flip_apply, ψ_lin, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [map_sub, h1, sub_self]
  have hψ_bij : Function.Bijective ψ_lin :=
    bijective_of_flip_injective (by rw [hfin_T, hfin_M]) ψ_lin hflip_inj
  let ψ : (↥(SPlus n) ⊗[ℂ] ↥(SMinus n)) ≃ₗ⁅ℂ, g n⁆ Module.Dual ℂ ↥M :=
    { LinearEquiv.ofBijective ψ_lin hψ_bij with
      map_lie' := fun {A t} => by
        ext x
        rw [Module.Dual.lie_apply]
        change spinPairing n ⁅A, t⁆ x.1 = - spinPairing n t ⁅A, x⁆.1
        exact eq_neg_of_add_eq_zero_left (spinPairing_inv A t x.1) }
  exact ⟨M, hM, ψ, fun t x => rfl⟩

private lemma equivExterior_toLinearMap_algebraMap {n : ℕ} (r : ℂ) :
    (CliffordAlgebra.equivExterior (Q n)).toLinearMap (algebraMap ℂ _ r) = algebraMap ℂ _ r := by
  rw [LinearEquiv.coe_toLinearMap, CliffordAlgebra.equivExterior,
    CliffordAlgebra.changeFormEquiv_apply, CliffordAlgebra.changeForm_algebraMap]

private lemma equivExterior_toLinearMap_ι_mul {n : ℕ} (v : V n) (y : CliffordAlgebra (Q n)) :
    (CliffordAlgebra.equivExterior (Q n)).toLinearMap (CliffordAlgebra.ι (Q n) v * y) =
      ExteriorAlgebra.ι ℂ v * (CliffordAlgebra.equivExterior (Q n)).toLinearMap y -
        CliffordAlgebra.contractLeft (QuadraticMap.associated (-Q n) v)
          ((CliffordAlgebra.equivExterior (Q n)).toLinearMap y) := by
  rw [LinearEquiv.coe_toLinearMap, CliffordAlgebra.equivExterior,
    CliffordAlgebra.changeFormEquiv_apply, CliffordAlgebra.changeForm_ι_mul]
  rfl

private lemma equivExterior_symm_algebraMap {n : ℕ} (r : ℂ) :
    (CliffordAlgebra.equivExterior (Q n)).symm.toLinearMap (algebraMap ℂ _ r) = algebraMap ℂ _ r := by
  rw [LinearEquiv.coe_toLinearMap, CliffordAlgebra.equivExterior,
    CliffordAlgebra.changeFormEquiv_symm, CliffordAlgebra.changeFormEquiv_apply,
    CliffordAlgebra.changeForm_algebraMap]

private lemma equivExterior_symm_ι_mul {n : ℕ} (v : V n) (y : ExteriorAlgebra ℂ (V n)) :
    ∃ d : Module.Dual ℂ (V n),
      (CliffordAlgebra.equivExterior (Q n)).symm.toLinearMap (ExteriorAlgebra.ι ℂ v * y) =
        CliffordAlgebra.ι (Q n) v * (CliffordAlgebra.equivExterior (Q n)).symm.toLinearMap y -
          CliffordAlgebra.contractLeft d ((CliffordAlgebra.equivExterior (Q n)).symm.toLinearMap y) := by
  refine ⟨(-QuadraticMap.associated (-Q n)) v, ?_⟩
  rw [LinearEquiv.coe_toLinearMap, CliffordAlgebra.equivExterior,
    CliffordAlgebra.changeFormEquiv_symm, CliffordAlgebra.changeFormEquiv_apply,
    CliffordAlgebra.changeForm_ι_mul]
  rfl

private lemma cliffFiltLt_eq_supr_cliffSub {n k : ℕ} :
    cliffFiltLt n k = ⨆ j : {j : ℕ // j < k}, cliffSub n j.1 := by
  have hcon_extPow (d : Module.Dual ℂ (V n)) (m : ℕ) {z : ExteriorAlgebra ℂ (V n)}
      (hz : z ∈ ⋀[ℂ]^m (V n)) :
      CliffordAlgebra.contractLeft d z ∈ ⋀[ℂ]^(m - 1) (V n) := by
    induction hz using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [CliffordAlgebra.contractLeft_algebraMap]
      exact Submodule.zero_mem _
    | add a b j _ _ iha ihb =>
      rw [map_add]
      exact Submodule.add_mem _ iha ihb
    | mem_mul w hw j y hy ihy =>
      obtain ⟨v, rfl⟩ := hw
      rw [CliffordAlgebra.contractLeft_ι_mul]
      refine Submodule.sub_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ hy
      · cases j with
        | zero =>
          have hy' : ∃ r : ℂ, y = algebraMap ℂ _ r := by
            rw [pow_zero, Submodule.one_eq_span, Submodule.mem_span_singleton] at hy
            obtain ⟨r, rfl⟩ := hy
            exact ⟨r, (Algebra.algebraMap_eq_smul_one r).symm⟩
          obtain ⟨r, rfl⟩ := hy'
          rw [CliffordAlgebra.contractLeft_algebraMap, mul_zero]
          exact Submodule.zero_mem _
        | succ j' =>
          have hmem : ExteriorAlgebra.ι ℂ v * CliffordAlgebra.contractLeft d y ∈
              LinearMap.range (ExteriorAlgebra.ι ℂ : V n →ₗ[ℂ] ExteriorAlgebra ℂ (V n)) ^ (j' + 1) := by
            rw [pow_succ']
            exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ihy
          simpa using hmem
  have hcon_cliffPow (d : Module.Dual ℂ (V n)) (m : ℕ) {x : CliffordAlgebra (Q n)}
      (hx : x ∈ LinearMap.range (CliffordAlgebra.ι (Q n)) ^ m) :
      CliffordAlgebra.contractLeft d x ∈
        LinearMap.range (CliffordAlgebra.ι (Q n)) ^ (m - 1) := by
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [CliffordAlgebra.contractLeft_algebraMap]
      exact Submodule.zero_mem _
    | add a b j _ _ iha ihb =>
      rw [map_add]
      exact Submodule.add_mem _ iha ihb
    | mem_mul w hw j y hy ihy =>
      obtain ⟨v, rfl⟩ := hw
      rw [CliffordAlgebra.contractLeft_ι_mul]
      refine Submodule.sub_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ hy
      · cases j with
        | zero =>
          have hy' : ∃ r : ℂ, y = algebraMap ℂ _ r := by
            rw [pow_zero, Submodule.one_eq_span, Submodule.mem_span_singleton] at hy
            obtain ⟨r, rfl⟩ := hy
            exact ⟨r, (Algebra.algebraMap_eq_smul_one r).symm⟩
          obtain ⟨r, rfl⟩ := hy'
          rw [CliffordAlgebra.contractLeft_algebraMap, mul_zero]
          exact Submodule.zero_mem _
        | succ j' =>
          have hmem : CliffordAlgebra.ι (Q n) v * CliffordAlgebra.contractLeft d y ∈
              LinearMap.range (CliffordAlgebra.ι (Q n)) ^ (j' + 1) := by
            rw [pow_succ']
            exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ihy
          simpa using hmem
  have hle1 (m : ℕ) :
      Submodule.map (CliffordAlgebra.equivExterior (Q n)).toLinearMap
        (LinearMap.range (CliffordAlgebra.ι (Q n)) ^ m) ≤
        ⨆ j : {j : ℕ // j ≤ m}, ⋀[ℂ]^j.1 (V n) := by
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      refine Submodule.mem_iSup_of_mem ⟨0, Nat.zero_le _⟩ ?_
      dsimp only [ExteriorAlgebra.exteriorPower]
      rw [equivExterior_toLinearMap_algebraMap, pow_zero, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.one_le.mp le_rfl)
    | add a b j _ _ iha ihb =>
      rw [map_add]
      exact Submodule.add_mem _ iha ihb
    | mem_mul w hw j y hy ihy =>
      obtain ⟨v, rfl⟩ := hw
      rw [equivExterior_toLinearMap_ι_mul]
      refine Submodule.sub_mem _ ?_ ?_
      · refine Submodule.iSup_induction' _ (motive := fun z _ =>
            ExteriorAlgebra.ι ℂ v * z ∈ ⨆ s : {s : ℕ // s ≤ j + 1}, ⋀[ℂ]^s.1 (V n))
          (fun ⟨s, hs⟩ z hz => Submodule.mem_iSup_of_mem ⟨s + 1, by omega⟩
            (by dsimp only [ExteriorAlgebra.exteriorPower]; rw [pow_succ']; exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hz))
          (by simp)
          (fun a b _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb) ihy
      · refine Submodule.iSup_induction' _ (motive := fun z _ =>
            CliffordAlgebra.contractLeft (QuadraticMap.associated (-Q n) v) z ∈
              ⨆ s : {s : ℕ // s ≤ j + 1}, ⋀[ℂ]^s.1 (V n))
          (fun ⟨s, hs⟩ z hz => Submodule.mem_iSup_of_mem ⟨s - 1, by omega⟩
            (hcon_extPow _ s hz))
          (by simp)
          (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) ihy
  have hle2 (m : ℕ) :
      cliffSub n m ≤ ⨆ j : {j : ℕ // j ≤ m}, LinearMap.range (CliffordAlgebra.ι (Q n)) ^ j.1 := by
    rintro _ ⟨z, hz, rfl⟩
    induction hz using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      refine Submodule.mem_iSup_of_mem ⟨0, Nat.zero_le _⟩ ?_
      dsimp only
      rw [equivExterior_symm_algebraMap, pow_zero, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.one_le.mp le_rfl)
    | add a b j _ _ iha ihb =>
      rw [map_add]
      exact Submodule.add_mem _ iha ihb
    | mem_mul w hw j y hy ihy =>
      obtain ⟨v, rfl⟩ := hw
      obtain ⟨d, hd⟩ := equivExterior_symm_ι_mul v y
      rw [hd]
      refine Submodule.sub_mem _ ?_ ?_
      · refine Submodule.iSup_induction' _ (motive := fun u _ =>
            CliffordAlgebra.ι (Q n) v * u ∈
              ⨆ s : {s : ℕ // s ≤ j + 1}, LinearMap.range (CliffordAlgebra.ι (Q n)) ^ s.1)
          (fun ⟨s, hs⟩ u hu => Submodule.mem_iSup_of_mem ⟨s + 1, by omega⟩
            (by dsimp only; rw [pow_succ']; exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hu))
          (by simp)
          (fun a b _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb) ihy
      · refine Submodule.iSup_induction' _ (motive := fun u _ =>
            CliffordAlgebra.contractLeft d u ∈
              ⨆ s : {s : ℕ // s ≤ j + 1}, LinearMap.range (CliffordAlgebra.ι (Q n)) ^ s.1)
          (fun ⟨s, hs⟩ u hu => Submodule.mem_iSup_of_mem ⟨s - 1, by omega⟩
            (hcon_cliffPow d s hu))
          (by simp)
          (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) ihy
  apply le_antisymm
  · refine iSup_le fun ⟨j, hj⟩ => ?_
    intro x hx
    have h1 := hle1 j (Submodule.mem_map_of_mem hx)
    have h2 : x ∈ Submodule.map (CliffordAlgebra.equivExterior (Q n)).symm.toLinearMap
        (⨆ s : {s : ℕ // s ≤ j}, ⋀[ℂ]^s.1 (V n)) :=
      ⟨CliffordAlgebra.equivExterior (Q n) x, h1, LinearEquiv.symm_apply_apply _ x⟩
    rw [Submodule.map_iSup] at h2
    refine Submodule.iSup_induction' _
      (motive := fun z _ => z ∈ ⨆ t : {t : ℕ // t < k}, cliffSub n t.1)
      (fun ⟨s, hs⟩ z hz => Submodule.mem_iSup_of_mem ⟨s, by omega⟩ hz)
      (Submodule.zero_mem _)
      (fun a b _ _ ha hb => Submodule.add_mem _ ha hb) h2
  · refine iSup_le fun ⟨m, hm⟩ => ?_
    refine le_trans (hle2 m) ?_
    refine iSup_le fun ⟨j, hj⟩ => ?_
    exact le_iSup (fun t : {t : ℕ // t < k} =>
      LinearMap.range (CliffordAlgebra.ι (Q n)) ^ t.1) ⟨j, by omega⟩

private lemma spinPairing_parity_zero {n k : ℕ} (hk : k % 2 ≠ (n - 1) % 2) (hn : 1 ≤ n)
    (t : ↥(SPlus n) ⊗[ℂ] ↥(SMinus n)) {x : CliffordAlgebra (Q n)} (hx : x ∈ cliffSub n k) :
    spinPairing n t x = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | tmul s₁ s₂ =>
    change spinForm n s₁.1 (cliffAction n x s₂.1) = 0
    have hact : cliffAction n x s₂.1 ∈ halfSpin n (1 + (k : ZMod 2)) :=
      cliffSub_le_evenOdd_action x hx 1 s₂.1 s₂.2
    refine spinForm_halfSpin_zero 0 (1 + (k : ZMod 2)) ?_ s₁.2 hact
    intro h0
    have hn1 : n = (n - 1) + 1 := by omega
    have hnZ : (n : ZMod 2) = ((n - 1 : ℕ) : ZMod 2) + 1 := by
      conv_lhs => rw [hn1, Nat.cast_add, Nat.cast_one]
    rw [zero_add, hnZ] at h0
    have hkZ : (k : ZMod 2) = ((n - 1 : ℕ) : ZMod 2) := by linear_combination h0
    apply hk
    have h1 := congrArg ZMod.val hkZ
    rwa [ZMod.val_natCast, ZMod.val_natCast] at h1

private lemma wedgeToDual_bijective (n k : ℕ) : Function.Bijective (wedgeToDual n k) := by
  classical
  let _ : LinearOrder (Fin n ⊕ Fin n) := linearOrderOfSTO WellOrderingRel
  let B_eq : V n ≃ₗ[ℂ] Module.Dual ℂ (V n) :=
    { toFun := B n
      invFun := fun f r => f (dualBasis n r)
      map_add' := map_add (B n)
      map_smul' := map_smul (B n)
      left_inv := fun u => by
        ext r
        rcases r with i | i <;> simp [B, dualBasis, Sum.swap, Pi.single_apply, Finset.sum_ite_eq']
      right_inv := fun f => LinearMap.ext fun (v : V n) => by
        have hv : v = ∑ r : Fin n ⊕ Fin n, v (Sum.swap r) • dualBasis n r := by
          ext r
          rcases r with i | i <;> simp [dualBasis, Sum.swap, Pi.single_apply]
        conv_rhs => rw [hv, map_sum]
        simp only [map_smul, smul_eq_mul, B, LinearMap.mk₂_apply]
        have h1 : (∑ i : Fin n, (f (dualBasis n (Sum.inl i)) * v (Sum.inr i) +
            f (dualBasis n (Sum.inr i)) * v (Sum.inl i))) =
            ∑ r : Fin n ⊕ Fin n, v (Sum.swap r) * f (dualBasis n r) := by
          rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Sum.swap]; ring
        exact h1 }
  have hmap_bij : Function.Bijective (exteriorPower.map (R := ℂ) k (B n)) := by
    let inv := exteriorPower.map (R := ℂ) k B_eq.symm.toLinearMap
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · intro x
      have hx : x ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ k (M := V n))) := by
        rw [exteriorPower.ιMulti_span ℂ k (V n)]; trivial
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
        (fun c a _ ha => by rw [map_smul, map_smul, ha]) hx
      rintro _ ⟨v, rfl⟩
      have h1 : exteriorPower.map k B_eq.toLinearMap (exteriorPower.ιMulti ℂ k v) =
          exteriorPower.ιMulti ℂ k (B_eq ∘ v) := by
        change ((exteriorPower.map k B_eq.toLinearMap).compAlternatingMap
          (exteriorPower.ιMulti ℂ k)) v = _
        rw [exteriorPower.map_comp_ιMulti]
        rfl
      change inv (exteriorPower.map k B_eq.toLinearMap (exteriorPower.ιMulti ℂ k v)) = _
      rw [h1]
      have h2 : inv (exteriorPower.ιMulti ℂ k (B_eq ∘ v)) =
          exteriorPower.ιMulti ℂ k (B_eq.symm ∘ (B_eq ∘ v)) := by
        change (inv.compAlternatingMap (exteriorPower.ιMulti ℂ k)) (B_eq ∘ v) = _
        rw [exteriorPower.map_comp_ιMulti]
        rfl
      rw [h2]
      congr 1; funext i; exact B_eq.left_inv (v i)
    · intro y
      have hy : y ∈ Submodule.span ℂ
          (Set.range (exteriorPower.ιMulti ℂ k (M := Module.Dual ℂ (V n)))) := by
        rw [exteriorPower.ιMulti_span ℂ k (Module.Dual ℂ (V n))]; trivial
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
        (fun c a _ ha => by rw [map_smul, map_smul, ha]) hy
      rintro _ ⟨v, rfl⟩
      change exteriorPower.map k B_eq.toLinearMap (inv (exteriorPower.ιMulti ℂ k v)) = _
      have h1 : inv (exteriorPower.ιMulti ℂ k v) =
          exteriorPower.ιMulti ℂ k (B_eq.symm ∘ v) := by
        change (inv.compAlternatingMap (exteriorPower.ιMulti ℂ k)) v = _
        rw [exteriorPower.map_comp_ιMulti]
        rfl
      rw [h1]
      have h2 : exteriorPower.map k B_eq.toLinearMap (exteriorPower.ιMulti ℂ k (B_eq.symm ∘ v)) =
          exteriorPower.ιMulti ℂ k (B_eq ∘ (B_eq.symm ∘ v)) := by
        change ((exteriorPower.map k B_eq.toLinearMap).compAlternatingMap
          (exteriorPower.ιMulti ℂ k)) (B_eq.symm ∘ v) = _
        rw [exteriorPower.map_comp_ιMulti]
        rfl
      rw [h2]
      congr 1; funext i; exact B_eq.right_inv (v i)
  have hpair_bij : Function.Bijective (exteriorPower.pairingDual ℂ (V n) k) := by
    let b0 : Module.Basis (Fin n ⊕ Fin n) ℂ (V n) := Pi.basisFun ℂ (Fin n ⊕ Fin n)
    let b1 := b0.dualBasis.exteriorPower k
    let b2 := (b0.exteriorPower k).dualBasis
    have heq : exteriorPower.pairingDual ℂ (V n) k = (b1.equiv b2 (Equiv.refl _)).toLinearMap := by
      apply b1.ext
      intro s
      change exteriorPower.pairingDual ℂ (V n) k (b1 s) = b1.equiv b2 (Equiv.refl _) (b1 s)
      rw [Module.Basis.equiv_apply, Equiv.refl_apply]
      dsimp [b1, b2]
      rw [exteriorPower.basis_apply, Module.Basis.coe_dualBasis]
      change exteriorPower.ιMultiDual ℂ k b0 s = (b0.exteriorPower k).dualBasis s
      rw [← exteriorPower.basis_coord]
      apply LinearMap.ext
      intro m
      rw [Module.Basis.coord_apply, Module.Basis.dualBasis_apply]
    rw [heq]
    exact (b1.equiv b2 (Equiv.refl _)).bijective
  exact hpair_bij.comp hmap_bij

private lemma extDeriv_ιMulti {n k : ℕ} (T : V n →ₗ[ℂ] V n) (v : Fin k → V n) :
    OMA.S_mo_245760.extDeriv T (ExteriorAlgebra.ιMulti ℂ k v) =
      ∑ r : Fin k, ExteriorAlgebra.ιMulti ℂ k (Function.update v r (T (v r))) := by
  induction k with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_zero_apply, Finset.univ_eq_empty, Finset.sum_empty]
    exact extDeriv_algebraMap T 1
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, extDeriv_ι_mul, ih, Fin.sum_univ_succ,
      Finset.mul_sum]
    congr 1
    · rw [ExteriorAlgebra.ιMulti_succ_apply, Function.update_self]
      congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [ExteriorAlgebra.ιMulti_succ_apply,
        Function.update_of_ne (Fin.succ_ne_zero r).symm]
      congr 2
      funext j
      dsimp [Matrix.vecTail]
      by_cases hjr : j = r <;> simp [hjr]

private lemma wedgeToDual_equivariant {n k : ℕ} (A : g n) (u v : ↥(wedgeRep n k)) :
    wedgeToDual n k ⁅A, u⁆ v + wedgeToDual n k u ⁅A, v⁆ = 0 := by
  let ιW (w : Fin k → V n) : ↥(wedgeRep n k) :=
    ⟨(exteriorPower.ιMulti ℂ k w).1, (exteriorPower.ιMulti ℂ k w).2⟩
  have hspanW : Submodule.span ℂ (Set.range ιW) = ⊤ := by
    apply LinearMap.map_injective (Submodule.ker_subtype (wedgeRep n k).toSubmodule)
    rw [LinearMap.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    have h1 : Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ k (M := V n))) = ⊤ :=
      exteriorPower.ιMulti_span ℂ k (V n)
    have h2 := congrArg (Submodule.map (⋀[ℂ]^k (V n)).subtype) h1
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h2
    have hrange : Set.range ((wedgeRep n k).toSubmodule.subtype ∘ ιW) =
        Set.range ((⋀[ℂ]^k (V n)).subtype ∘ exteriorPower.ιMulti ℂ k (M := V n)) := rfl
    rw [hrange]
    exact h2
  have hu : u ∈ Submodule.span ℂ (Set.range ιW) := by rw [hspanW]; trivial
  have hv : v ∈ Submodule.span ℂ (Set.range ιW) := by rw [hspanW]; trivial
  refine Submodule.span_induction ?_
    (by simp only [lie_zero, map_zero, LinearMap.zero_apply, add_zero])
    (fun a b _ _ ha hb => by
      simp only [lie_add, map_add, LinearMap.add_apply]
      linear_combination ha + hb)
    (fun c a _ ha => by
      simp only [lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      linear_combination c * ha)
    hu
  rintro _ ⟨a, rfl⟩
  refine Submodule.span_induction ?_
    (by simp only [lie_zero, map_zero, add_zero])
    (fun x y _ _ hx hy => by simp only [lie_add, map_add]; linear_combination hx + hy)
    (fun c x _ hx => by simp only [lie_smul, map_smul, smul_eq_mul]; linear_combination c * hx)
    hv
  rintro _ ⟨b, rfl⟩
  have hact (w : Fin k → V n) :
      ⁅A, ιW w⁆ =
        ∑ r : Fin k, ιW (Function.update w r (A.1 *ᵥ w r)) := by
    apply Subtype.ext
    change OMA.S_mo_245760.extDeriv (Matrix.toLin' A.1) (ExteriorAlgebra.ιMulti ℂ k w) =
      ↑(∑ r : Fin k, ιW (Function.update w r (A.1 *ᵥ w r)))
    rw [extDeriv_ιMulti]
    have hcoe : (↑(∑ r : Fin k, ιW (Function.update w r (A.1 *ᵥ w r))) : ExteriorAlgebra ℂ (V n)) =
        ∑ r : Fin k, (ιW (Function.update w r (A.1 *ᵥ w r))).1 := by
      change ((wedgeRep n k).toSubmodule.subtype (∑ r : Fin k, ιW (Function.update w r (A.1 *ᵥ w r)))) = _
      rw [map_sum]; rfl
    rw [hcoe]
    refine Finset.sum_congr rfl fun r _ => ?_
    change ExteriorAlgebra.ιMulti ℂ k (Function.update w r (Matrix.toLin' A.1 (w r))) =
      ExteriorAlgebra.ιMulti ℂ k (Function.update w r (A.1 *ᵥ w r))
    simp [Matrix.toLin'_apply]
  have hval (x y : Fin k → V n) :
      wedgeToDual n k (ιW x) (ιW y) =
        Matrix.det (Matrix.of fun i j => B n (x j) (y i)) := by
    change exteriorPower.pairingDual ℂ (V n) k
        (exteriorPower.map k (B n) (exteriorPower.ιMulti ℂ k x))
        (exteriorPower.ιMulti ℂ k y) = _
    have h1 : exteriorPower.map k (B n) (exteriorPower.ιMulti ℂ k x) =
        exteriorPower.ιMulti ℂ k (B n ∘ x) := by
      change ((exteriorPower.map k (B n)).compAlternatingMap (exteriorPower.ιMulti ℂ k)) x = _
      rw [exteriorPower.map_comp_ιMulti]
      rfl
    rw [h1, exteriorPower.pairingDual_ιMulti_ιMulti]
    rfl
  rw [hact a, hact b, map_sum, LinearMap.sum_apply, map_sum]
  simp_rw [hval, Matrix.det_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ _ => ?_
  simp only [← Finset.smul_sum, ← smul_add]
  refine smul_eq_zero_of_right _ ?_
  conv_lhs => arg 2; rw [← Equiv.sum_comp σ]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hsplit1 : (∏ j : Fin k, B n (Function.update a i (A.1 *ᵥ a i) j) (b (σ j))) =
      B n (A.1 *ᵥ a i) (b (σ i)) *
        ∏ j ∈ Finset.univ.erase i, B n (a j) (b (σ j)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hij : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne hij]
  have hsplit2 : (∏ j : Fin k, B n (a j) (Function.update b (σ i) (A.1 *ᵥ b (σ i)) (σ j))) =
      B n (a i) (A.1 *ᵥ b (σ i)) *
        ∏ j ∈ Finset.univ.erase i, B n (a j) (b (σ j)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hij : σ j ≠ σ i := σ.injective.ne (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne hij]
  rw [hsplit1, hsplit2, ← add_mul, B_skew, neg_add_cancel, zero_mul]

private lemma cliffFiltLt_lie_mem {n k : ℕ} (A : g n) {x : CliffordAlgebra (Q n)}
    (hx : x ∈ cliffFiltLt n k) : ⁅A, x⁆ ∈ cliffFiltLt n k := by
  refine Submodule.iSup_induction' _ (motive := fun y _ => ⁅A, y⁆ ∈ cliffFiltLt n k)
    (fun j y hy => ?_) (by simp)
    (fun a b _ _ ha hb => by rw [lie_add]; exact Submodule.add_mem _ ha hb) hx
  refine Submodule.mem_iSup_of_mem j ?_
  generalize (j : ℕ) = m at hy ⊢
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    have h0 : ⁅A, algebraMap ℂ (CliffordAlgebra (Q n)) r⁆ = 0 := by
      change spinLift n A * algebraMap ℂ _ r - algebraMap ℂ _ r * spinLift n A = 0
      rw [Algebra.commutes, sub_self]
    rw [h0]
    exact Submodule.zero_mem _
  | add a b s _ _ ha hb =>
    rw [lie_add]
    exact Submodule.add_mem _ ha hb
  | mem_mul w hw s z hz ihz =>
    obtain ⟨v, rfl⟩ := hw
    have hmul : ⁅A, CliffordAlgebra.ι (Q n) v * z⁆ =
        CliffordAlgebra.ι (Q n) (A.1 *ᵥ v) * z + CliffordAlgebra.ι (Q n) v * ⁅A, z⁆ := by
      calc
        ⁅A, CliffordAlgebra.ι (Q n) v * z⁆
          = spinLift n A * (CliffordAlgebra.ι (Q n) v * z) -
              (CliffordAlgebra.ι (Q n) v * z) * spinLift n A := rfl
        _ = (spinLift n A * CliffordAlgebra.ι (Q n) v -
              CliffordAlgebra.ι (Q n) v * spinLift n A) * z +
            CliffordAlgebra.ι (Q n) v * (spinLift n A * z - z * spinLift n A) := by noncomm_ring
        _ = CliffordAlgebra.ι (Q n) (A.1 *ᵥ v) * z + CliffordAlgebra.ι (Q n) v * ⁅A, z⁆ := by
          rw [← bracket_cliff_ι A v]; rfl
    rw [hmul, pow_succ']
    exact Submodule.add_mem _
      (Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hz)
      (Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ihz)

private noncomputable def spinKernelLie (n : ℕ) :
    LieSubmodule ℂ (g n) (↥(SPlus n) ⊗[ℂ] ↥(SMinus n)) :=
  { toSubmodule := spinKernel n
    lie_mem := fun {A t} ht => by
      change t ∈ spinKernel n at ht
      change ⁅A, t⁆ ∈ spinKernel n
      rw [spinKernel, Submodule.mem_iInf] at ht ⊢
      rintro ⟨x, hx⟩
      rw [LinearMap.mem_ker, LinearMap.flip_apply]
      have h1 := spinPairing_inv A t x
      have h2 := ht ⟨⁅A, x⁆, cliffFiltLt_lie_mem A hx⟩
      rw [LinearMap.mem_ker, LinearMap.flip_apply] at h2
      rw [h2, add_zero] at h1
      exact h1 }

private lemma mem_spinKernelLie {n : ℕ} (t : ↥(SPlus n) ⊗[ℂ] ↥(SMinus n)) :
    t ∈ spinKernelLie n ↔ ∀ x ∈ cliffFiltLt n (n - 1), spinPairing n t x = 0 := by
  change t ∈ spinKernel n ↔ _
  simp [spinKernel, Submodule.mem_iInf, LinearMap.mem_ker]

private noncomputable def spinKernel_resTop (n : ℕ) :
    ↥(spinKernelLie n) →ₗ[ℂ] Module.Dual ℂ ↥(wedgeRep n (n - 1)) where
  toFun t :=
    { toFun := fun ω => spinPairing n t.1 ((CliffordAlgebra.equivExterior (Q n)).symm ω.1)
      map_add' := fun ω₁ ω₂ => by simp
      map_smul' := fun c ω => by simp }
  map_add' t₁ t₂ := by ext ω; simp
  map_smul' c t := by ext ω; simp

private lemma spinKernel_resTop_inj {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (spinKernel_resTop n) := by
  classical
  intro t₁ t₂ ht
  obtain ⟨M, hM, ψ, hψ⟩ := matchedClifford_equiv hn
  have hsub : t₁ - t₂ = 0 := by
    apply Subtype.ext
    change (t₁ - t₂).1 = 0
    apply ψ.injective
    rw [map_zero]
    ext ⟨x, hx⟩
    rw [hψ, LinearMap.zero_apply]
    have hx' : x ∈ matchedClifford n := hM ▸ hx
    refine Submodule.iSup_induction' _ (motive := fun z _ => spinPairing n (t₁ - t₂).1 z = 0)
      (fun ⟨k, hk⟩ z hz => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero]) hx'
    by_cases hkn : k = n - 1
    · subst hkn
      rcases hz with ⟨ω, hω, rfl⟩
      have h1 := LinearMap.congr_fun ht ⟨ω, hω⟩
      change spinPairing n t₁.1 ((CliffordAlgebra.equivExterior (Q n)).symm ω) =
        spinPairing n t₂.1 ((CliffordAlgebra.equivExterior (Q n)).symm ω) at h1
      change spinPairing n (t₁.1 - t₂.1) ((CliffordAlgebra.equivExterior (Q n)).symm ω) = 0
      rw [map_sub, LinearMap.sub_apply, h1, sub_self]
    · have hlt : k < n - 1 := by have := hk.1; omega
      refine (mem_spinKernelLie (t₁ - t₂).1).mp (t₁ - t₂).2 z ?_
      rw [cliffFiltLt_eq_supr_cliffSub]
      exact Submodule.mem_iSup_of_mem ⟨k, hlt⟩ hz
  exact sub_eq_zero.mp hsub

private lemma spinKernel_resTop_surj {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (spinKernel_resTop n) := by
  classical
  intro α
  obtain ⟨M, hM, ψ, hψ⟩ := matchedClifford_equiv hn
  let lowMatched : Submodule ℂ (CliffordAlgebra (Q n)) :=
    ⨆ k : {k : ℕ // k < n - 1 ∧ k % 2 = (n - 1) % 2}, cliffSub n k.1
  let topCliff : Submodule ℂ (CliffordAlgebra (Q n)) := cliffSub n (n - 1)
  have hcomp_matched : matchedClifford n = topCliff ⊔ lowMatched := by
    apply le_antisymm
    · refine iSup_le fun ⟨k, hk⟩ => ?_
      by_cases hkn : k = n - 1
      · subst hkn; exact le_sup_left
      · exact le_trans (le_iSup (fun j : {j : ℕ // j < n - 1 ∧ j % 2 = (n - 1) % 2} =>
          cliffSub n j.1) ⟨k, by have := hk.1; omega, hk.2⟩) le_sup_right
    · refine sup_le ?_ ?_
      · exact le_iSup (fun j : {j : ℕ // j < n ∧ j % 2 = (n - 1) % 2} =>
          cliffSub n j.1) ⟨n - 1, by omega, rfl⟩
      · refine iSup_le fun ⟨k, hk⟩ => ?_
        exact le_iSup (fun j : {j : ℕ // j < n ∧ j % 2 = (n - 1) % 2} =>
          cliffSub n j.1) ⟨k, by omega, hk.2⟩
  have hdisj_matched : Disjoint topCliff lowMatched := by
    rw [Submodule.disjoint_def]
    intro z hz1 hz2
    have h1 : CliffordAlgebra.equivExterior (Q n) z ∈ ⋀[ℂ]^(n - 1) (V n) :=
      equivExterior_mem_of_mem_cliffSub hz1
    have h2 : CliffordAlgebra.equivExterior (Q n) z ∈
        ⨆ k : {k : ℕ // k < n - 1 ∧ k % 2 = (n - 1) % 2}, ⋀[ℂ]^k.1 (V n) := by
      refine Submodule.iSup_induction' _ (motive := fun y _ =>
          CliffordAlgebra.equivExterior (Q n) y ∈
            ⨆ k : {k : ℕ // k < n - 1 ∧ k % 2 = (n - 1) % 2}, ⋀[ℂ]^k.1 (V n))
        (fun ⟨k, hk⟩ y hy => ?_) (by simp)
        (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) hz2
      exact Submodule.mem_iSup_of_mem ⟨k, hk⟩ (equivExterior_mem_of_mem_cliffSub hy)
    have hdec (m : ℕ) : DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i (V n))
        (CliffordAlgebra.equivExterior (Q n) z) m = 0 := by
      have hlow : ∀ w ∈ (⨆ k : {k : ℕ // k < n - 1 ∧ k % 2 = (n - 1) % 2}, ⋀[ℂ]^k.1 (V n)),
          DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i (V n)) w (n - 1) = 0 := by
        intro w hw
        refine Submodule.iSup_induction' _ (fun k u hu => ?_) (by simp)
          (fun a b _ _ ha hb => by
            rw [DirectSum.decompose_add, DirectSum.add_apply, ha, hb, add_zero]) hw
        have hklt : k.1 ≠ n - 1 := by have := k.2.1; omega
        exact Subtype.ext (DirectSum.decompose_of_mem_ne _ hu hklt)
      by_cases hm : m = n - 1
      · subst hm; exact hlow _ h2
      · exact Subtype.ext (DirectSum.decompose_of_mem_ne _ h1 (Ne.symm hm))
    have hext0 : CliffordAlgebra.equivExterior (Q n) z = 0 := by
      apply (DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i (V n))).injective
      rw [DirectSum.decompose_zero]
      ext m
      rw [hdec m]
      rfl
    exact (CliffordAlgebra.equivExterior (Q n)).map_eq_zero_iff.mp hext0
  let equivTop : ↥topCliff ≃ₗ[ℂ] ↥(wedgeRep n (n - 1)) :=
    { toFun := fun z => ⟨CliffordAlgebra.equivExterior (Q n) z.1, equivExterior_mem_of_mem_cliffSub z.2⟩
      invFun := fun ω => ⟨(CliffordAlgebra.equivExterior (Q n)).symm ω.1, ⟨ω.1, ω.2, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul _ c a.1)
      left_inv := fun a => Subtype.ext ((CliffordAlgebra.equivExterior (Q n)).symm_apply_apply a.1)
      right_inv := fun ω => Subtype.ext ((CliffordAlgebra.equivExterior (Q n)).apply_symm_apply ω.1) }
  let sumMap : (↥topCliff × ↥lowMatched) →ₗ[ℂ] ↥M :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, show p.1.1 + p.2.1 ∈ M.toSubmodule by
        rw [hM, hcomp_matched]
        exact Submodule.add_mem _ (Submodule.mem_sup_left p.1.2)
          (Submodule.mem_sup_right p.2.2)⟩
      map_add' := fun p q => Subtype.ext (add_add_add_comm p.1.1 q.1.1 p.2.1 q.2.1)
      map_smul' := fun c p => Subtype.ext (smul_add c p.1.1 p.2.1).symm }
  have hsum_inj : Function.Injective sumMap := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
    have hval : a₁.1 + b₁.1 = a₂.1 + b₂.1 := congrArg Subtype.val hab
    have heq : a₁.1 - a₂.1 = b₂.1 - b₁.1 :=
      sub_eq_sub_iff_add_eq_add.mpr (by rw [hval, add_comm])
    have hmem_top : a₁.1 - a₂.1 ∈ topCliff := topCliff.sub_mem a₁.2 a₂.2
    have hmem_low : a₁.1 - a₂.1 ∈ lowMatched := by
      rw [heq]; exact lowMatched.sub_mem b₂.2 b₁.2
    have hzero : a₁.1 - a₂.1 = 0 :=
      (Submodule.disjoint_def.mp hdisj_matched) _ hmem_top hmem_low
    have ha : a₁ = a₂ := Subtype.ext (sub_eq_zero.mp hzero)
    have hb : b₁ = b₂ := by
      rw [hzero] at heq
      exact Subtype.ext (sub_eq_zero.mp heq.symm).symm
    exact Prod.ext ha hb
  have hsum_surj : Function.Surjective sumMap := by
    rintro ⟨z, hz⟩
    have hz' : z ∈ topCliff ⊔ lowMatched := hcomp_matched ▸ (hM ▸ hz)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz'
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  let eSum : (↥topCliff × ↥lowMatched) ≃ₗ[ℂ] ↥M :=
    LinearEquiv.ofBijective sumMap ⟨hsum_inj, hsum_surj⟩
  let αM : Module.Dual ℂ ↥M :=
    (α.comp equivTop.toLinearMap).comp (LinearMap.fst ℂ ↥topCliff ↥lowMatched ∘ₗ eSum.symm.toLinearMap)
  obtain ⟨t, ht⟩ := ψ.surjective αM
  have htK : t ∈ spinKernelLie n := by
    rw [mem_spinKernelLie]
    intro y hy
    rw [cliffFiltLt_eq_supr_cliffSub] at hy
    refine Submodule.iSup_induction' _ (motive := fun z _ => spinPairing n t z = 0)
      (fun ⟨k, hk⟩ z hz => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero]) hy
    by_cases hp : k % 2 = (n - 1) % 2
    · have hzlow : z ∈ lowMatched :=
        Submodule.mem_iSup_of_mem ⟨k, hk, hp⟩ hz
      have hzM : z ∈ M := show z ∈ M.toSubmodule by
        rw [hM, hcomp_matched]
        exact Submodule.mem_sup_right hzlow
      have h1 := LinearMap.congr_fun ht ⟨z, hzM⟩
      rw [hψ] at h1
      rw [h1]
      have he0 : eSum.symm ⟨z, hzM⟩ = (0, ⟨z, hzlow⟩) :=
        eSum.symm_apply_eq.mpr (Subtype.ext (zero_add z).symm)
      dsimp only [αM]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        he0, LinearMap.fst_apply, map_zero, map_zero]
    · exact spinPairing_parity_zero hp hn t hz
  refine ⟨⟨t, htK⟩, ?_⟩
  ext ω
  have hωM : (CliffordAlgebra.equivExterior (Q n)).symm ω.1 ∈ M := show _ ∈ M.toSubmodule by
    rw [hM, hcomp_matched]
    exact Submodule.mem_sup_left ⟨ω.1, ω.2, rfl⟩
  have h1 := LinearMap.congr_fun ht ⟨(CliffordAlgebra.equivExterior (Q n)).symm ω.1, hωM⟩
  rw [hψ] at h1
  change spinPairing n t ((CliffordAlgebra.equivExterior (Q n)).symm ω.1) = α ω
  rw [h1]
  have he1 : eSum.symm ⟨(CliffordAlgebra.equivExterior (Q n)).symm ω.1, hωM⟩ =
      (⟨(CliffordAlgebra.equivExterior (Q n)).symm ω.1, ⟨ω.1, ω.2, rfl⟩⟩, 0) :=
    eSum.symm_apply_eq.mpr (Subtype.ext (add_zero _).symm)
  dsimp only [αM]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    he1, LinearMap.fst_apply]
  change α (equivTop ⟨(CliffordAlgebra.equivExterior (Q n)).symm ω.1, ⟨ω.1, ω.2, rfl⟩⟩) = α ω
  congr 1
  exact Subtype.ext ((CliffordAlgebra.equivExterior (Q n)).apply_symm_apply ω.1)

private lemma spinKernel_equiv {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : LieSubmodule ℂ (g n) (↥(SPlus n) ⊗[ℂ] ↥(SMinus n)),
      K.toSubmodule = spinKernel n ∧
      ∃ φ : ↥K ≃ₗ⁅ℂ, g n⁆ ↥(wedgeRep n (n - 1)),
        ∀ (t : ↥K) (ω : ↥(wedgeRep n (n - 1))),
          wedgeToDual n (n - 1) (φ t) ω =
            spinPairing n t.1 ((CliffordAlgebra.equivExterior (Q n)).symm ω.1) := by
  let K := spinKernelLie n
  let e_res : ↥K ≃ₗ[ℂ] Module.Dual ℂ ↥(wedgeRep n (n - 1)) :=
    LinearEquiv.ofBijective (spinKernel_resTop n)
      ⟨spinKernel_resTop_inj hn, spinKernel_resTop_surj hn⟩
  let e_wedge : ↥(wedgeRep n (n - 1)) ≃ₗ[ℂ] Module.Dual ℂ ↥(wedgeRep n (n - 1)) :=
    LinearEquiv.ofBijective (wedgeToDual n (n - 1)) (wedgeToDual_bijective n (n - 1))
  let φ_lin : ↥K ≃ₗ[ℂ] ↥(wedgeRep n (n - 1)) := e_res.trans e_wedge.symm
  have hrel (t : ↥K) (ω : ↥(wedgeRep n (n - 1))) :
      wedgeToDual n (n - 1) (φ_lin t) ω =
        spinPairing n t.1 ((CliffordAlgebra.equivExterior (Q n)).symm ω.1) := by
    have h1 : wedgeToDual n (n - 1) (φ_lin t) = e_wedge (e_wedge.symm (e_res t)) := rfl
    rw [h1, LinearEquiv.apply_symm_apply]
    rfl
  let φ : ↥K ≃ₗ⁅ℂ, g n⁆ ↥(wedgeRep n (n - 1)) :=
    { φ_lin with
      map_lie' := fun {A t} => by
        apply e_wedge.injective
        ext ω
        change wedgeToDual n (n - 1) (φ_lin ⁅A, t⁆) ω =
          wedgeToDual n (n - 1) ⁅A, φ_lin t⁆ ω
        rw [hrel ⁅A, t⁆ ω]
        have h1 := wedgeToDual_equivariant A (φ_lin t) ω
        have h2 : wedgeToDual n (n - 1) ⁅A, φ_lin t⁆ ω =
            - wedgeToDual n (n - 1) (φ_lin t) ⁅A, ω⁆ := eq_neg_of_add_eq_zero_left h1
        rw [h2, hrel t ⁅A, ω⁆]
        have h3 : (CliffordAlgebra.equivExterior (Q n)).symm (⁅A, ω⁆).1 =
            ⁅A, (CliffordAlgebra.equivExterior (Q n)).symm ω.1⁆ :=
          equivExterior_symm_equivariant A ω.1
        rw [h3]
        exact eq_neg_of_add_eq_zero_left (spinPairing_inv A t.1 _) }
  exact ⟨K, rfl, φ, hrel⟩

end OMA.P_mo_245760

open OMA.P_mo_245760

theorem OMA.solution : type_of% @OMA.S_mo_245760.main := by
  intro n hn
  refine ⟨cliffAction_bijective n, CliffordAlgebra.evenOdd_isCompl _, spinForm_inv,
    spinForm_nondeg, spinPairing_inv, equivExterior_equivariant, spinKernel_equiv hn,
    matchedClifford_equiv hn, cliffSub_lie_submodule n⟩
