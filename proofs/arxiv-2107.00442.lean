import OMAStatements.S_arxiv_2107_00442

/-!
Proof of Barry Conjecture 23 (arxiv-2107.00442) on Rueppel Hankel determinants.
Splitting rows and columns by parity yields exact block-triangular decompositions:
  hankel 1 m = hankel 0 ((m + 1) / 2) * hankel 1 (m / 2),
  hankel 0 (2 * k) = (-1)^k * (hankel 0 k)^2,
  hankel 0 (2 * k + 1) = (-1)^k * (hankel 1 k)^2.
Strong induction gives hankel 0 m = (-1)^(m / 2) and (-1)^m * hankel 0 m * hankel 1 m = (-1)^(runs m).
-/

open OMA.S_arxiv_2107_00442

namespace OMA_2107_00442

private lemma rueppel_zero : rueppel 0 = 1 := by
  rw [rueppel]; simp

private lemma rueppel_two_mul_succ (k : ℕ) : rueppel (2 * k + 2) = 0 := by
  rw [rueppel]
  have h1 : 2 * k + 2 ≠ 0 := by omega
  have h2 : (2 * k + 2) % 2 = 0 := by omega
  simp [h1, h2]

private lemma rueppel_two_mul_add_one (k : ℕ) : rueppel (2 * k + 1) = rueppel k := by
  rw [rueppel]
  have h1 : 2 * k + 1 ≠ 0 := by omega
  have h2 : (2 * k + 1) % 2 ≠ 0 := by omega
  have h3 : (2 * k + 1) / 2 = k := by omega
  simp [h1, h2, h3]

private def H (s m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j : Fin m => rueppel (i.val + j.val + s)

private lemma det_H (s m : ℕ) : (H s m).det = hankel s m := rfl

private lemma list_prod_disjoint_swaps {α : Type*} [DecidableEq α] {ι : Type*} [DecidableEq ι]
    (f g : ι → α) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ i j, f i ≠ g j) :
    ∀ (l : List ι), l.Nodup →
      (∀ x, (l.map fun i => Equiv.swap (f i) (g i)).prod x =
        if h : ∃ i ∈ l, x = f i then g h.choose
        else if h : ∃ i ∈ l, x = g i then f h.choose
        else x) := by
  intro l hl
  induction l with
  | nil =>
    intro x; simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    have iht := ih hl.2
    intro x
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, iht]
    by_cases hxa : x = f a
    · subst hxa
      have h1 : ¬ ∃ i ∈ t, f a = f i := by
        rintro ⟨i, hi, heq⟩; exact hl.1 (hf heq ▸ hi)
      have h2 : ¬ ∃ i ∈ t, f a = g i := by
        rintro ⟨i, _, heq⟩; exact hfg a i heq
      have h3 : ∃ i ∈ a :: t, f a = f i := ⟨a, List.mem_cons_self, rfl⟩
      rw [dif_neg h1, dif_neg h2, Equiv.swap_apply_left, dif_pos h3]
      congr 1
      exact hf h3.choose_spec.2
    · by_cases hxb : x = g a
      · subst hxb
        have h1 : ¬ ∃ i ∈ t, g a = f i := by
          rintro ⟨i, _, heq⟩; exact hfg i a heq.symm
        have h2 : ¬ ∃ i ∈ t, g a = g i := by
          rintro ⟨i, hi, heq⟩; exact hl.1 (hg heq ▸ hi)
        have h3 : ¬ ∃ i ∈ a :: t, g a = f i := by
          rintro ⟨i, _, heq⟩; exact hfg i a heq.symm
        have h4 : ∃ i ∈ a :: t, g a = g i := ⟨a, List.mem_cons_self, rfl⟩
        rw [dif_neg h1, dif_neg h2, Equiv.swap_apply_right, dif_neg h3, dif_pos h4]
        congr 1
        exact hg h4.choose_spec.2
      · by_cases h1 : ∃ i ∈ t, x = f i
        · have h1' : ∃ i ∈ a :: t, x = f i := ⟨h1.choose, List.mem_cons_of_mem a h1.choose_spec.1, h1.choose_spec.2⟩
          rw [dif_pos h1, dif_pos h1']
          have hne1 : g h1.choose ≠ f a := (hfg a h1.choose).symm
          have hne2 : g h1.choose ≠ g a := by
            intro heq
            have : h1.choose = a := hg heq
            exact hl.1 (this ▸ h1.choose_spec.1)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          congr 1
          exact hf (h1.choose_spec.2.symm.trans h1'.choose_spec.2)
        · by_cases h2 : ∃ i ∈ t, x = g i
          · have h1' : ¬ ∃ i ∈ a :: t, x = f i := by
              rintro ⟨i, hi, heq⟩
              rcases List.mem_cons.mp hi with rfl | ht
              · exact hxa heq
              · exact h1 ⟨i, ht, heq⟩
            have h2' : ∃ i ∈ a :: t, x = g i := ⟨h2.choose, List.mem_cons_of_mem a h2.choose_spec.1, h2.choose_spec.2⟩
            rw [dif_neg h1, dif_pos h2, dif_neg h1', dif_pos h2']
            have hne1 : f h2.choose ≠ f a := by
              intro heq
              have : h2.choose = a := hf heq
              exact hl.1 (this ▸ h2.choose_spec.1)
            have hne2 : f h2.choose ≠ g a := hfg h2.choose a
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            congr 1
            exact hg (h2.choose_spec.2.symm.trans h2'.choose_spec.2)
          · have h1' : ¬ ∃ i ∈ a :: t, x = f i := by
              rintro ⟨i, hi, heq⟩
              rcases List.mem_cons.mp hi with rfl | ht
              · exact hxa heq
              · exact h1 ⟨i, ht, heq⟩
            have h2' : ¬ ∃ i ∈ a :: t, x = g i := by
              rintro ⟨i, hi, heq⟩
              rcases List.mem_cons.mp hi with rfl | ht
              · exact hxb heq
              · exact h2 ⟨i, ht, heq⟩
            rw [dif_neg h1, dif_neg h2, Equiv.swap_apply_of_ne_of_ne hxa hxb, dif_neg h1', dif_neg h2']

private lemma sign_list_prod_disjoint_swaps {α : Type*} [DecidableEq α] [Fintype α]
    {k : ℕ} (f g : Fin k → α) (hfg : ∀ i j, f i ≠ g j) :
    ((Equiv.Perm.sign ((List.finRange k).map fun i => Equiv.swap (f i) (g i)).prod : ℤˣ) : ℤ) =
      (-1 : ℤ) ^ k := by
  have hmap : ∀ l : List (Fin k),
      ((Equiv.Perm.sign (l.map fun i => Equiv.swap (f i) (g i)).prod : ℤˣ) : ℤ) = (-1 : ℤ) ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.prod_cons, map_mul, Units.val_mul, ih, List.length_cons, pow_succ']
      rw [Equiv.Perm.sign_swap (hfg a a)]
      simp
  simpa using hmap (List.finRange k)

private lemma sign_sumComm (k : ℕ) :
    ((Equiv.Perm.sign (Equiv.sumComm (Fin k) (Fin k)) : ℤˣ) : ℤ) = (-1 : ℤ) ^ k := by
  have heq : Equiv.sumComm (Fin k) (Fin k) =
      ((List.finRange k).map fun i => Equiv.swap (Sum.inl i) (Sum.inr i)).prod := by
    ext x
    have h := list_prod_disjoint_swaps (Sum.inl : Fin k → Fin k ⊕ Fin k) Sum.inr
      Sum.inl_injective Sum.inr_injective (fun _ _ => Sum.inl_ne_inr)
      (List.finRange k) (List.nodup_finRange k) x
    rw [h]
    cases x with
    | inl i =>
      have hex : ∃ j ∈ List.finRange k, (Sum.inl i : Fin k ⊕ Fin k) = Sum.inl j :=
        ⟨i, List.mem_finRange i, rfl⟩
      rw [dif_pos hex]
      have : i = hex.choose := Sum.inl_injective hex.choose_spec.2
      exact congrArg Sum.inr this
    | inr i =>
      have hneg : ¬ ∃ j ∈ List.finRange k, (Sum.inr i : Fin k ⊕ Fin k) = Sum.inl j := by
        rintro ⟨j, _, heq⟩; exact Sum.inr_ne_inl heq
      have hex : ∃ j ∈ List.finRange k, (Sum.inr i : Fin k ⊕ Fin k) = Sum.inr j :=
        ⟨i, List.mem_finRange i, rfl⟩
      rw [dif_neg hneg, dif_pos hex]
      have : i = hex.choose := Sum.inr_injective hex.choose_spec.2
      exact congrArg Sum.inl this
  rw [heq]
  exact sign_list_prod_disjoint_swaps Sum.inl Sum.inr (fun _ _ => Sum.inl_ne_inr)

private def oddColSwap (k : ℕ) : Equiv.Perm ((Fin 1 ⊕ Fin k) ⊕ Fin k) :=
  ((List.finRange k).map fun i =>
    Equiv.swap (Sum.inl (Sum.inr i) : (Fin 1 ⊕ Fin k) ⊕ Fin k) (Sum.inr i)).prod

private lemma oddColSwap_inl_inl (k : ℕ) (z : Fin 1) :
    oddColSwap k (Sum.inl (Sum.inl z)) = Sum.inl (Sum.inl z) := by
  have h := list_prod_disjoint_swaps
    (fun i : Fin k => (Sum.inl (Sum.inr i) : (Fin 1 ⊕ Fin k) ⊕ Fin k))
    Sum.inr
    (fun _ _ heq => Sum.inr_injective (Sum.inl_injective heq))
    Sum.inr_injective
    (fun _ _ => Sum.inl_ne_inr)
    (List.finRange k) (List.nodup_finRange k) (Sum.inl (Sum.inl z))
  rw [oddColSwap, h]
  have h1 : ¬ ∃ i ∈ List.finRange k,
      (Sum.inl (Sum.inl z) : (Fin 1 ⊕ Fin k) ⊕ Fin k) = Sum.inl (Sum.inr i) := by
    rintro ⟨i, _, heq⟩; exact Sum.inl_ne_inr (Sum.inl_injective heq)
  have h2 : ¬ ∃ i ∈ List.finRange k,
      (Sum.inl (Sum.inl z) : (Fin 1 ⊕ Fin k) ⊕ Fin k) = Sum.inr i := by
    rintro ⟨i, _, heq⟩; exact Sum.inl_ne_inr heq
  rw [dif_neg h1, dif_neg h2]

private lemma oddColSwap_inl_inr (k : ℕ) (a : Fin k) :
    oddColSwap k (Sum.inl (Sum.inr a)) = Sum.inr a := by
  have h := list_prod_disjoint_swaps
    (fun i : Fin k => (Sum.inl (Sum.inr i) : (Fin 1 ⊕ Fin k) ⊕ Fin k))
    Sum.inr
    (fun _ _ heq => Sum.inr_injective (Sum.inl_injective heq))
    Sum.inr_injective
    (fun _ _ => Sum.inl_ne_inr)
    (List.finRange k) (List.nodup_finRange k) (Sum.inl (Sum.inr a))
  rw [oddColSwap, h]
  have hex : ∃ i ∈ List.finRange k,
      (Sum.inl (Sum.inr a) : (Fin 1 ⊕ Fin k) ⊕ Fin k) = Sum.inl (Sum.inr i) :=
    ⟨a, List.mem_finRange a, rfl⟩
  rw [dif_pos hex]
  congr 1
  exact (Sum.inr_injective (Sum.inl_injective hex.choose_spec.2)).symm

private lemma oddColSwap_inr (k : ℕ) (b : Fin k) :
    oddColSwap k (Sum.inr b) = Sum.inl (Sum.inr b) := by
  have h := list_prod_disjoint_swaps
    (fun i : Fin k => (Sum.inl (Sum.inr i) : (Fin 1 ⊕ Fin k) ⊕ Fin k))
    Sum.inr
    (fun _ _ heq => Sum.inr_injective (Sum.inl_injective heq))
    Sum.inr_injective
    (fun _ _ => Sum.inl_ne_inr)
    (List.finRange k) (List.nodup_finRange k) (Sum.inr b)
  rw [oddColSwap, h]
  have hneg : ¬ ∃ i ∈ List.finRange k,
      (Sum.inr b : (Fin 1 ⊕ Fin k) ⊕ Fin k) = Sum.inl (Sum.inr i) := by
    rintro ⟨i, _, heq⟩; exact Sum.inr_ne_inl heq
  have hex : ∃ i ∈ List.finRange k,
      (Sum.inr b : (Fin 1 ⊕ Fin k) ⊕ Fin k) = Sum.inr i :=
    ⟨b, List.mem_finRange b, rfl⟩
  rw [dif_neg hneg, dif_pos hex]
  congr 1; congr 1
  exact (Sum.inr_injective hex.choose_spec.2).symm

private lemma sign_oddColSwap (k : ℕ) :
    ((Equiv.Perm.sign (oddColSwap k) : ℤˣ) : ℤ) = (-1 : ℤ) ^ k :=
  sign_list_prod_disjoint_swaps
    (fun i : Fin k => (Sum.inl (Sum.inr i) : (Fin 1 ⊕ Fin k) ⊕ Fin k))
    Sum.inr
    (fun _ _ => Sum.inl_ne_inr)

private def splitParity (m : ℕ) : Fin ((m + 1) / 2) ⊕ Fin (m / 2) ≃ Fin m where
  toFun := fun x => match x with
    | Sum.inl a => ⟨2 * a.val, by omega⟩
    | Sum.inr b => ⟨2 * b.val + 1, by omega⟩
  invFun := fun x =>
    if h : x.val % 2 = 0 then Sum.inl ⟨x.val / 2, by omega⟩
    else Sum.inr ⟨x.val / 2, by omega⟩
  left_inv := fun x => by
    cases x with
    | inl a =>
      dsimp only
      have h : (2 * a.val) % 2 = 0 := by omega
      rw [dif_pos h]
      congr 1; apply Fin.ext; dsimp; omega
    | inr b =>
      dsimp only
      have h : ¬ ((2 * b.val + 1) % 2 = 0) := by omega
      rw [dif_neg h]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv := fun x => by
    dsimp only
    by_cases h : x.val % 2 = 0
    · rw [dif_pos h]; apply Fin.ext; dsimp; omega
    · rw [dif_neg h]; apply Fin.ext; dsimp; omega

private lemma hankel_one_rec (m : ℕ) :
    hankel 1 m = hankel 0 ((m + 1) / 2) * hankel 1 (m / 2) := by
  rw [← det_H, ← det_H, ← det_H]
  rw [← Matrix.det_reindex_self (splitParity m).symm]
  have hmat : Matrix.reindex (splitParity m).symm (splitParity m).symm (H 1 m) =
      Matrix.fromBlocks (H 0 ((m + 1) / 2)) 0 0 (H 1 (m / 2)) := by
    ext x y
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₁, H, Matrix.of_apply, splitParity, Equiv.coe_fn_mk]
        rw [show 2 * a.val + 2 * b.val + 1 = 2 * (a.val + b.val) + 1 by omega,
          rueppel_two_mul_add_one, add_zero]
      | inr b =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₂, H, Matrix.of_apply, Matrix.zero_apply,
          splitParity, Equiv.coe_fn_mk]
        rw [show 2 * a.val + (2 * b.val + 1) + 1 = 2 * (a.val + b.val) + 2 by omega,
          rueppel_two_mul_succ]
    | inr a =>
      cases y with
      | inl b =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₁, H, Matrix.of_apply, Matrix.zero_apply,
          splitParity, Equiv.coe_fn_mk]
        rw [show (2 * a.val + 1) + 2 * b.val + 1 = 2 * (a.val + b.val) + 2 by omega,
          rueppel_two_mul_succ]
      | inr b =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₂, H, Matrix.of_apply, splitParity, Equiv.coe_fn_mk]
        rw [show (2 * a.val + 1) + (2 * b.val + 1) + 1 = 2 * (a.val + b.val + 1) + 1 by omega,
          rueppel_two_mul_add_one]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂]

private def splitEven (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun := fun x => match x with
    | Sum.inl a => ⟨2 * a.val, by omega⟩
    | Sum.inr b => ⟨2 * b.val + 1, by omega⟩
  invFun := fun x =>
    if h : x.val % 2 = 0 then Sum.inl ⟨x.val / 2, by omega⟩
    else Sum.inr ⟨x.val / 2, by omega⟩
  left_inv := fun x => by
    cases x with
    | inl a =>
      dsimp only
      have h : (2 * a.val) % 2 = 0 := by omega
      rw [dif_pos h]; congr 1; apply Fin.ext; dsimp; omega
    | inr b =>
      dsimp only
      have h : ¬ ((2 * b.val + 1) % 2 = 0) := by omega
      rw [dif_neg h]; congr 1; apply Fin.ext; dsimp; omega
  right_inv := fun x => by
    dsimp only
    by_cases h : x.val % 2 = 0
    · rw [dif_pos h]; apply Fin.ext; dsimp; omega
    · rw [dif_neg h]; apply Fin.ext; dsimp; omega

private lemma det_submatrix_perm_right {α : Type*} [DecidableEq α] [Fintype α]
    (M : Matrix α α ℤ) (σ : Equiv.Perm α) :
    M.det = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (M.submatrix id σ).det := by
  have h1 : (M.submatrix id σ).det = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * M.det := by
    rw [← Matrix.det_transpose (M.submatrix id σ)]
    have htr : (M.submatrix id σ).transpose = M.transpose.submatrix σ id := by ext i j; rfl
    rw [htr, Matrix.det_permute, Matrix.det_transpose]
    simp
  rw [h1, ← mul_assoc]
  have hsq : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [hsq, one_mul]

private lemma hankel_zero_even (k : ℕ) :
    hankel 0 (2 * k) = (-1 : ℤ) ^ k * hankel 0 k * hankel 0 k := by
  rw [← det_H, ← det_H]
  rw [← Matrix.det_reindex_self (splitEven k).symm]
  let M := Matrix.reindex (splitEven k).symm (splitEven k).symm (H 0 (2 * k))
  change M.det = (-1 : ℤ) ^ k * (H 0 k).det * (H 0 k).det
  rw [det_submatrix_perm_right M (Equiv.sumComm (Fin k) (Fin k)), sign_sumComm]
  let A : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun a b => rueppel (2 * a.val + 2 * b.val)
  have hmat : M.submatrix id (Equiv.sumComm (Fin k) (Fin k)) =
      Matrix.fromBlocks (H 0 k) A 0 (H 0 k) := by
    ext x y
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        simp only [M, Matrix.submatrix_apply, id_eq, Equiv.sumComm_apply, Sum.swap_inl,
          Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₁, H, Matrix.of_apply,
          splitEven, Equiv.coe_fn_mk]
        rw [show 2 * a.val + (2 * b.val + 1) + 0 = 2 * (a.val + b.val) + 1 by omega,
          rueppel_two_mul_add_one, add_zero]
      | inr b =>
        simp only [M, A, Matrix.submatrix_apply, id_eq, Equiv.sumComm_apply, Sum.swap_inr,
          Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₂, H, Matrix.of_apply,
          splitEven, Equiv.coe_fn_mk, add_zero]
    | inr a =>
      cases y with
      | inl b =>
        simp only [M, Matrix.submatrix_apply, id_eq, Equiv.sumComm_apply, Sum.swap_inl,
          Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₁, H, Matrix.of_apply,
          Matrix.zero_apply, splitEven, Equiv.coe_fn_mk]
        rw [show (2 * a.val + 1) + (2 * b.val + 1) + 0 = 2 * (a.val + b.val) + 2 by omega,
          rueppel_two_mul_succ]
      | inr b =>
        simp only [M, Matrix.submatrix_apply, id_eq, Equiv.sumComm_apply, Sum.swap_inr,
          Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₂, H, Matrix.of_apply,
          splitEven, Equiv.coe_fn_mk]
        rw [show (2 * a.val + 1) + 2 * b.val + 0 = 2 * (a.val + b.val) + 1 by omega,
          rueppel_two_mul_add_one, add_zero]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, mul_assoc]

private def splitOdd (k : ℕ) : (Fin 1 ⊕ Fin k) ⊕ Fin k ≃ Fin (2 * k + 1) where
  toFun := fun x => match x with
    | Sum.inl (Sum.inl _) => ⟨0, by omega⟩
    | Sum.inl (Sum.inr a) => ⟨2 * a.val + 2, by omega⟩
    | Sum.inr b => ⟨2 * b.val + 1, by omega⟩
  invFun := fun x =>
    if h0 : x.val = 0 then Sum.inl (Sum.inl ⟨0, by omega⟩)
    else if he : x.val % 2 = 0 then Sum.inl (Sum.inr ⟨x.val / 2 - 1, by omega⟩)
    else Sum.inr ⟨x.val / 2, by omega⟩
  left_inv := fun x => by
    cases x with
    | inl y =>
      cases y with
      | inl z =>
        dsimp only
        rw [dif_pos rfl]
        congr 1; congr 1; exact Subsingleton.elim _ _
      | inr a =>
        dsimp only
        have h0 : ¬ (2 * a.val + 2 = 0) := by omega
        have he : (2 * a.val + 2) % 2 = 0 := by omega
        rw [dif_neg h0, dif_pos he]
        congr 1; congr 1; apply Fin.ext; dsimp; omega
    | inr b =>
      dsimp only
      have h0 : ¬ (2 * b.val + 1 = 0) := by omega
      have he : ¬ ((2 * b.val + 1) % 2 = 0) := by omega
      rw [dif_neg h0, dif_neg he]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv := fun x => by
    dsimp only
    by_cases h0 : x.val = 0
    · rw [dif_pos h0]; apply Fin.ext; dsimp; omega
    · by_cases he : x.val % 2 = 0
      · rw [dif_neg h0, dif_pos he]; apply Fin.ext; dsimp; omega
      · rw [dif_neg h0, dif_neg he]; apply Fin.ext; dsimp; omega

private lemma hankel_zero_odd (k : ℕ) :
    hankel 0 (2 * k + 1) = (-1 : ℤ) ^ k * hankel 1 k * hankel 1 k := by
  rw [← det_H, ← det_H]
  rw [← Matrix.det_reindex_self (splitOdd k).symm]
  let M := Matrix.reindex (splitOdd k).symm (splitOdd k).symm (H 0 (2 * k + 1))
  change M.det = (-1 : ℤ) ^ k * (H 1 k).det * (H 1 k).det
  rw [det_submatrix_perm_right M (oddColSwap k), sign_oddColSwap]
  let R : Matrix (Fin 1) (Fin k) ℤ := Matrix.of fun _ b => rueppel b.val
  let TL : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) ℤ := Matrix.fromBlocks 1 R 0 (H 1 k)
  let BL : Matrix (Fin k) (Fin 1 ⊕ Fin k) ℤ :=
    Matrix.of fun a y => match y with
      | Sum.inl _ => rueppel a.val
      | Sum.inr b => rueppel (2 * (a.val + b.val) + 2)
  have hmat : M.submatrix id (oddColSwap k) = Matrix.fromBlocks TL 0 BL (H 1 k) := by
    ext x y
    cases x with
    | inl x1 =>
      cases x1 with
      | inl z =>
        cases y with
        | inl y1 =>
          cases y1 with
          | inl w =>
            simp only [M, TL, Matrix.submatrix_apply, id_eq, oddColSwap_inl_inl,
              Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₁, H,
              Matrix.of_apply, splitOdd, Equiv.coe_fn_mk, Matrix.one_apply]
            have hzw : z = w := Subsingleton.elim z w
            simp [hzw, rueppel_zero]
          | inr b =>
            simp only [M, TL, R, Matrix.submatrix_apply, id_eq, oddColSwap_inl_inr,
              Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₁₂, H, Matrix.of_apply, splitOdd, Equiv.coe_fn_mk]
            rw [show 0 + (2 * b.val + 1) + 0 = 2 * b.val + 1 by omega, rueppel_two_mul_add_one]
        | inr b =>
          simp only [M, Matrix.submatrix_apply, id_eq, oddColSwap_inr,
            Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₂, H,
            Matrix.of_apply, Matrix.zero_apply, splitOdd, Equiv.coe_fn_mk]
          rw [show 0 + (2 * b.val + 2) + 0 = 2 * b.val + 2 by omega, rueppel_two_mul_succ]
      | inr a =>
        cases y with
        | inl y1 =>
          cases y1 with
          | inl w =>
            simp only [M, TL, Matrix.submatrix_apply, id_eq, oddColSwap_inl_inl,
              Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₂₁, H, Matrix.of_apply, Matrix.zero_apply,
              splitOdd, Equiv.coe_fn_mk]
            rw [show 2 * a.val + 2 + 0 + 0 = 2 * a.val + 2 by omega, rueppel_two_mul_succ]
          | inr b =>
            simp only [M, TL, Matrix.submatrix_apply, id_eq, oddColSwap_inl_inr,
              Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₂₂, H, Matrix.of_apply, splitOdd, Equiv.coe_fn_mk]
            rw [show (2 * a.val + 2) + (2 * b.val + 1) + 0 = 2 * (a.val + b.val + 1) + 1 by omega,
              rueppel_two_mul_add_one]
        | inr b =>
          simp only [M, Matrix.submatrix_apply, id_eq, oddColSwap_inr,
            Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₂, H,
            Matrix.of_apply, Matrix.zero_apply, splitOdd, Equiv.coe_fn_mk]
          rw [show (2 * a.val + 2) + (2 * b.val + 2) + 0 = 2 * (a.val + b.val + 1) + 2 by omega,
            rueppel_two_mul_succ]
    | inr a =>
      cases y with
      | inl y1 =>
        cases y1 with
        | inl w =>
          simp only [M, BL, Matrix.submatrix_apply, id_eq, oddColSwap_inl_inl,
            Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₁, H,
            Matrix.of_apply, splitOdd, Equiv.coe_fn_mk]
          rw [show 2 * a.val + 1 + 0 + 0 = 2 * a.val + 1 by omega, rueppel_two_mul_add_one]
        | inr b =>
          simp only [M, BL, Matrix.submatrix_apply, id_eq, oddColSwap_inl_inr,
            Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₁, H,
            Matrix.of_apply, splitOdd, Equiv.coe_fn_mk]
          congr 1; omega
      | inr b =>
        simp only [M, Matrix.submatrix_apply, id_eq, oddColSwap_inr,
          Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₂, H,
          Matrix.of_apply, splitOdd, Equiv.coe_fn_mk]
        rw [show (2 * a.val + 1) + (2 * b.val + 2) + 0 = 2 * (a.val + b.val + 1) + 1 by omega,
          rueppel_two_mul_add_one]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂]
  have hTL : TL.det = (H 1 k).det := by
    simp only [TL, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  rw [hTL, mul_assoc]

private lemma hankel_zero_and_sq :
    ∀ m : ℕ, hankel 0 m = (-1 : ℤ) ^ (m / 2) ∧ (hankel 1 m) ^ 2 = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp [hankel]
    · by_cases hm1 : m = 1
      · subst hm1
        have h01 : hankel 0 1 = 1 := by
          simp [hankel, rueppel_zero]
        have h11 : hankel 1 1 = 1 := by
          have : rueppel 1 = 1 := by
            rw [show (1 : ℕ) = 2 * 0 + 1 by omega, rueppel_two_mul_add_one, rueppel_zero]
          simp [hankel, this]
        simp [h01, h11]
      · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hm : m = 2 * k := by omega
          subst hm
          have hkl : k < 2 * k := by omega
          have ihk := ih k hkl
          have h0 : hankel 0 (2 * k) = (-1 : ℤ) ^ k := by
            rw [hankel_zero_even, ihk.1]
            have hsq : ((-1 : ℤ) ^ (k / 2)) * ((-1 : ℤ) ^ (k / 2)) = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            calc (-1 : ℤ) ^ k * (-1 : ℤ) ^ (k / 2) * (-1 : ℤ) ^ (k / 2)
                = (-1 : ℤ) ^ k * (((-1 : ℤ) ^ (k / 2)) * ((-1 : ℤ) ^ (k / 2))) := by ring
              _ = (-1 : ℤ) ^ k := by rw [hsq, mul_one]
          have h1 : (hankel 1 (2 * k)) ^ 2 = 1 := by
            rw [hankel_one_rec]
            have hd1 : (2 * k + 1) / 2 = k := by omega
            have hd2 : (2 * k) / 2 = k := by omega
            rw [hd1, hd2, mul_pow, ihk.1, ihk.2, mul_one, ← pow_mul, mul_comm, pow_mul]
            norm_num
          exact ⟨by simpa [show (2 * k) / 2 = k by omega] using h0, h1⟩
        · subst hk
          have hkl : k < 2 * k + 1 := by omega
          have hkl1 : k + 1 < 2 * k + 1 := by omega
          have ihk := ih k hkl
          have ihk1 := ih (k + 1) hkl1
          have h0 : hankel 0 (2 * k + 1) = (-1 : ℤ) ^ k := by
            rw [hankel_zero_odd]
            calc (-1 : ℤ) ^ k * hankel 1 k * hankel 1 k
                = (-1 : ℤ) ^ k * (hankel 1 k) ^ 2 := by ring
              _ = (-1 : ℤ) ^ k := by rw [ihk.2, mul_one]
          have h1 : (hankel 1 (2 * k + 1)) ^ 2 = 1 := by
            rw [hankel_one_rec]
            have hd1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
            have hd2 : (2 * k + 1) / 2 = k := by omega
            rw [hd1, hd2, mul_pow, ihk1.1, ihk.2, mul_one, ← pow_mul, mul_comm, pow_mul]
            norm_num
          exact ⟨by simpa [show (2 * k + 1) / 2 = k by omega] using h0, h1⟩

private lemma neg_one_pow_mod_two (a b : ℕ) (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  have ha : (-1 : ℤ) ^ a = (-1 : ℤ) ^ (a % 2) := by
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul]
    norm_num
  have hb : (-1 : ℤ) ^ b = (-1 : ℤ) ^ (b % 2) := by
    conv_lhs => rw [← Nat.div_add_mod b 2, pow_add, pow_mul]
    norm_num
  rw [ha, hb, h]

private lemma runs_step (m : ℕ) (hm : 0 < m) :
    runs m = runs (m / 2) + if m % 4 = 1 then 1 else 0 := by
  conv_lhs => rw [runs]
  have hne : m ≠ 0 := by omega
  simp [hne]

private lemma main_sign : ∀ m : ℕ, 1 ≤ m →
    (-1 : ℤ) ^ m * hankel 0 m * hankel 1 m = (-1 : ℤ) ^ runs m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      have h01 : hankel 0 1 = 1 := (hankel_zero_and_sq 1).1
      have h11 : hankel 1 1 = 1 := by
        have : rueppel 1 = 1 := by
          rw [show (1 : ℕ) = 2 * 0 + 1 by omega, rueppel_two_mul_add_one, rueppel_zero]
        simp [hankel, this]
      have hr1 : runs 1 = 1 := by
        rw [runs_step 1 (by omega)]
        rw [show (1 : ℕ) / 2 = 0 by omega, runs]
        simp
      rw [h01, h11, hr1]
      norm_num
    · have hm2 : 2 ≤ m := by omega
      have hhalf_pos : 1 ≤ m / 2 := by omega
      have hhalf_lt : m / 2 < m := by omega
      have ih_half := ih (m / 2) hhalf_lt hhalf_pos
      have h0m : hankel 0 m = (-1 : ℤ) ^ (m / 2) := (hankel_zero_and_sq m).1
      have h0up : hankel 0 ((m + 1) / 2) = (-1 : ℤ) ^ (((m + 1) / 2) / 2) :=
        (hankel_zero_and_sq ((m + 1) / 2)).1
      have h0half : hankel 0 (m / 2) = (-1 : ℤ) ^ ((m / 2) / 2) :=
        (hankel_zero_and_sq (m / 2)).1
      have h1half : hankel 1 (m / 2) =
          (-1 : ℤ) ^ (m / 2 + (m / 2) / 2 + runs (m / 2)) := by
        have hmul := congrArg (fun z : ℤ => (-1 : ℤ) ^ (m / 2 + (m / 2) / 2) * z) ih_half
        rw [h0half] at hmul
        have hcancel : (-1 : ℤ) ^ (m / 2 + (m / 2) / 2) *
            ((-1 : ℤ) ^ (m / 2) * (-1 : ℤ) ^ ((m / 2) / 2) * hankel 1 (m / 2)) =
            hankel 1 (m / 2) := by
          have : (-1 : ℤ) ^ (m / 2 + (m / 2) / 2) *
              ((-1 : ℤ) ^ (m / 2) * (-1 : ℤ) ^ ((m / 2) / 2)) = 1 := by
            rw [← pow_add, ← pow_add, ← two_mul, pow_mul]; norm_num
          calc (-1 : ℤ) ^ (m / 2 + (m / 2) / 2) *
                ((-1 : ℤ) ^ (m / 2) * (-1 : ℤ) ^ ((m / 2) / 2) * hankel 1 (m / 2))
              = ((-1 : ℤ) ^ (m / 2 + (m / 2) / 2) *
                ((-1 : ℤ) ^ (m / 2) * (-1 : ℤ) ^ ((m / 2) / 2))) * hankel 1 (m / 2) := by ring
            _ = hankel 1 (m / 2) := by rw [this, one_mul]
        rw [hcancel, ← pow_add] at hmul
        exact hmul
      rw [hankel_one_rec, h0m, h0up, h1half]
      have hcomb : (-1 : ℤ) ^ m * (-1 : ℤ) ^ (m / 2) *
          ((-1 : ℤ) ^ (((m + 1) / 2) / 2) * (-1 : ℤ) ^ (m / 2 + (m / 2) / 2 + runs (m / 2))) =
          (-1 : ℤ) ^ (m + m / 2 + ((m + 1) / 2) / 2 + (m / 2 + (m / 2) / 2 + runs (m / 2))) := by
        simp only [pow_add, mul_assoc]
      rw [hcomb, runs_step m (by omega)]
      apply neg_one_pow_mod_two
      have h4 : (m + 1) / 2 / 2 = (m + 1) / 4 := Nat.div_div_eq_div_mul (m + 1) 2 2
      have h4' : m / 2 / 2 = m / 4 := Nat.div_div_eq_div_mul m 2 2
      rw [h4, h4']
      have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hmod with h | h | h | h <;> simp [h] <;> omega

end OMA_2107_00442

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_00442.main := by
  intro n
  have h := OMA_2107_00442.main_sign (n + 1) (by omega)
  have hneg : (-1 : ℤ) ^ n * hankel 0 (n + 1) * hankel 1 (n + 1) =
      -((-1 : ℤ) ^ runs (n + 1)) := by
    rw [pow_succ'] at h
    linarith
  rw [hneg]
  rcases Nat.mod_two_eq_zero_or_one (runs (n + 1)) with hpar | hpar
  · have hpow : (-1 : ℤ) ^ runs (n + 1) = 1 := by
      rw [OMA_2107_00442.neg_one_pow_mod_two (runs (n + 1)) 0 (by omega)]; norm_num
    rw [hpow, hpar]; norm_num
  · have hpow : (-1 : ℤ) ^ runs (n + 1) = -1 := by
      rw [OMA_2107_00442.neg_one_pow_mod_two (runs (n + 1)) 1 (by omega)]; norm_num
    rw [hpow, hpar]; norm_num
