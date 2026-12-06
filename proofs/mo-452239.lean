import OMAStatements.S_mo_452239

open scoped BigOperators Nat
open MeasureTheory Set Filter Topology OMA.S_mo_452239

namespace MO452239Proof

-- ============================================================================
-- Part 1: Combinatorial bijection via Entringer numbers
-- ============================================================================

def DownUp (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ k (h : k + 1 < n), (σ ⟨k + 1, h⟩ < σ ⟨k, by omega⟩ ↔ k % 2 = 0)

def Ent : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => 0
  | n + 1, k + 1 => if k ≤ n then Ent (n + 1) k + Ent n (n - k) else 0

lemma ent_succ_sum (n : ℕ) : ∀ k ≤ n + 1,
    Ent (n + 1) k = ∑ j ∈ Finset.Ico (n + 1 - k) (n + 1), Ent n j := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [Ent]
  | succ k ih =>
    intro hk
    have hkn : k ≤ n := by omega
    simp only [Ent, hkn, ite_true]
    rw [ih (by omega)]
    have hsplit : Finset.Ico (n + 1 - (k + 1)) (n + 1) =
        insert (n - k) (Finset.Ico (n + 1 - k) (n + 1)) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : n - k ∉ Finset.Ico (n + 1 - k) (n + 1) := by
      simp only [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert hnotmem, add_comm]

lemma ent_self_eq_sum (n : ℕ) : Ent (n + 1) (n + 1) = ∑ j ∈ Finset.range (n + 1), Ent n j := by
  rw [ent_succ_sum n (n + 1) le_rfl, Nat.sub_self, Nat.Ico_zero_eq_range]

lemma ent_pos (n : ℕ) : 0 < Ent n n := by
  induction n with
  | zero => simp [Ent]
  | succ n ih =>
    rw [ent_self_eq_sum]
    refine lt_of_lt_of_le ih ?_
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n))

-- Order-preserving equivalence Fin (n + 1) ≃ {y : Fin (n + 2) // y ≠ v}
private def skipEquiv {n : ℕ} (v : Fin (n + 2)) : Fin (n + 1) ≃ {y : Fin (n + 2) // y ≠ v} where
  toFun j := ⟨v.succAbove j, Fin.succAbove_ne v j⟩
  invFun := fun ⟨y, hy⟩ =>
    ⟨if y.val < v.val then y.val else y.val - 1, by
      have hlt := y.isLt
      have hvlt := v.isLt
      have hne : y.val ≠ v.val := fun h => hy (Fin.ext h)
      split_ifs <;> omega⟩
  left_inv j := by
    ext
    dsimp only [Fin.succAbove]
    by_cases h1 : j.castSucc < v
    · have h1' : j.val < v.val := by simpa [Fin.lt_def, Fin.val_castSucc] using h1
      simp [h1, h1']
    · have h1' : ¬ (j.val + 1 < v.val) := by
        simp only [Fin.lt_def, Fin.val_castSucc] at h1; omega
      simp [h1, h1']
  right_inv := fun ⟨y, hy⟩ => by
    apply Subtype.ext; ext
    have hne : y.val ≠ v.val := fun h => hy (Fin.ext h)
    dsimp only [Fin.succAbove]
    by_cases h1 : y.val < v.val
    · simp only [h1, ite_true, Fin.lt_def, Fin.val_castSucc]
    · simp only [h1, ite_false, Fin.lt_def, Fin.val_castSucc]
      have hnot : ¬ (y.val - 1 < v.val) := by omega
      simp [hnot]; omega

private lemma skipEquiv_lt_iff {n : ℕ} (v : Fin (n + 2)) (i j : Fin (n + 1)) :
    (skipEquiv v i).1 < (skipEquiv v j).1 ↔ i < j :=
  Fin.succAbove_lt_succAbove_iff

private lemma skipEquiv_lt_val_iff {n : ℕ} (v : Fin (n + 2)) (j : Fin (n + 1)) :
    (skipEquiv v j).1 < v ↔ j.val < v.val := by
  change v.succAbove j < v ↔ j.val < v.val
  dsimp only [Fin.succAbove]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => h⟩
  · constructor
    · intro hlt; change j.val + 1 < v.val at hlt; omega
    · intro hlt; exact absurd hlt h

-- Bijection {σ : Perm (Fin (n + 2)) // σ 0 = v} ≃ Perm (Fin (n + 1))
private def removeZeroPerm {n : ℕ} (v : Fin (n + 2)) :
    {σ : Equiv.Perm (Fin (n + 2)) // σ 0 = v} ≃ Equiv.Perm (Fin (n + 1)) where
  toFun := fun ⟨σ, hσ⟩ =>
    let e1 : {i : Fin (n + 2) // i ≠ 0} ≃ {y : Fin (n + 2) // y ≠ v} :=
      { toFun := fun ⟨i, hi⟩ => ⟨σ i, fun heq => hi (σ.injective (heq.trans hσ.symm))⟩
        invFun := fun ⟨y, hy⟩ => ⟨σ.symm y, fun heq => hy (by rw [← hσ, ← heq, σ.apply_symm_apply])⟩
        left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (σ.apply_symm_apply y) }
    ((skipEquiv (0 : Fin (n + 2))).trans e1).trans (skipEquiv v).symm
  invFun τ :=
    let e1 : {i : Fin (n + 2) // i ≠ 0} ≃ {y : Fin (n + 2) // y ≠ v} :=
      ((skipEquiv (0 : Fin (n + 2))).symm.trans τ).trans (skipEquiv v)
    let σ : Equiv.Perm (Fin (n + 2)) :=
      { toFun := fun i => if h : i = 0 then v else (e1 ⟨i, h⟩).1
        invFun := fun y => if h : y = v then 0 else (e1.symm ⟨y, h⟩).1
        left_inv := fun i => by
          by_cases h : i = 0
          · subst h; simp
          · simp only [h, dif_neg, not_false_eq_true, (e1 ⟨i, h⟩).2, e1.symm_apply_apply]
        right_inv := fun y => by
          by_cases h : y = v
          · subst h; simp
          · simp only [h, dif_neg, not_false_eq_true, (e1.symm ⟨y, h⟩).2, e1.apply_symm_apply] }
    ⟨σ, by simp [σ]⟩
  left_inv := fun ⟨σ, hσ⟩ => by
    apply Subtype.ext; ext i
    by_cases h : i = 0
    · subst h; simp [hσ]
    · simp [h, Equiv.trans_apply]
  right_inv τ := by
    ext j
    have hne : (skipEquiv (0 : Fin (n + 2)) j).1 ≠ 0 := (skipEquiv (0 : Fin (n + 2)) j).2
    simp [Equiv.trans_apply, hne]

private lemma removeZeroPerm_apply {n : ℕ} (v : Fin (n + 2))
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : σ 0 = v) (j : Fin (n + 1)) :
    (skipEquiv v (removeZeroPerm v ⟨σ, hσ⟩ j)).1 = σ j.succ := by
  have h0 : (skipEquiv (0 : Fin (n + 2)) j).1 = j.succ := by
    ext; simp [skipEquiv, Fin.succAbove]
  simp [removeZeroPerm, Equiv.trans_apply, h0]

-- Reversing values: revPerm σ i = (σ i).rev
private def revPerm {n : ℕ} : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun σ := σ.trans Fin.revPerm
  invFun σ := σ.trans Fin.revPerm
  left_inv σ := by ext i; simp [Equiv.trans_apply]
  right_inv σ := by ext i; simp [Equiv.trans_apply]

private lemma revPerm_lt_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) (hne : i ≠ j) :
    revPerm σ i < revPerm σ j ↔ σ j < σ i := by
  simp only [revPerm, Equiv.coe_fn_mk, Equiv.trans_apply, Fin.revPerm_apply]
  exact Fin.rev_lt_rev

-- Count DownUp permutations of Fin (n + 1) with σ 0 = v
open Classical in
private lemma card_downUp_start (n : ℕ) :
    ∀ v : Fin (n + 1),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => DownUp (n + 1) σ ∧ σ 0 = v).card =
        Ent n v.val := by
  induction n with
  | zero =>
    intro v
    have hv0 : v = 0 := Fin.eq_zero v
    subst hv0
    have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin 1) => DownUp 1 σ ∧ σ 0 = 0).card = 1 := by
      have huniv : (Finset.univ.filter fun σ : Equiv.Perm (Fin 1) => DownUp 1 σ ∧ σ 0 = 0) =
          Finset.univ := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨fun k hk => by omega, Fin.eq_zero _⟩
      rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rfl
    simpa [Ent] using hcard
  | succ n ih =>
    intro v
    -- Map σ with σ 0 = v to τ = revPerm (removeZeroPerm v ⟨σ, hσ⟩) : Perm (Fin (n + 1))
    -- Condition DownUp (n + 2) σ becomes: DownUp (n + 1) τ ∧ n + 1 - v.val ≤ (τ 0).val
    let S := Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 2)) => DownUp (n + 2) σ ∧ σ 0 = v
    let T := Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) =>
      DownUp (n + 1) τ ∧ n + 1 - v.val ≤ (τ 0).val
    have hcard_eq : S.card = T.card := by
      refine Finset.card_bij
        (fun σ hσ => revPerm (removeZeroPerm v ⟨σ, (Finset.mem_filter.mp hσ).2.2⟩))
        ?_ ?_ ?_
      · intro σ hσ
        rcases (Finset.mem_filter.mp hσ).2 with ⟨hdu, h0⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro k hk
          have hdu_k := hdu (k + 1) (by omega)
          have h1 := removeZeroPerm_apply v σ h0 ⟨k + 1, hk⟩
          have h2 := removeZeroPerm_apply v σ h0 ⟨k, by omega⟩
          have hne : (⟨k + 1, hk⟩ : Fin (n + 1)) ≠ ⟨k, by omega⟩ := by
            intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
          rw [revPerm_lt_iff _ _ _ hne, ← skipEquiv_lt_iff v, h1, h2]
          have hlt_iff : σ ⟨k + 1, by omega⟩ < σ ⟨k + 2, by omega⟩ ↔ ¬ (σ ⟨k + 2, by omega⟩ < σ ⟨k + 1, by omega⟩) := by
            have hne' : σ ⟨k + 1, by omega⟩ ≠ σ ⟨k + 2, by omega⟩ := fun h => by
              have h' := congrArg Fin.val (σ.injective h); dsimp at h'; omega
            exact ⟨fun h1 h2 => lt_asymm h1 h2, fun h1 => lt_of_le_of_ne (not_lt.mp h1) hne'⟩
          change σ ⟨k + 1, by omega⟩ < σ ⟨k + 2, by omega⟩ ↔ k % 2 = 0
          rw [hlt_iff, hdu_k]
          omega
        · have hdu0 := (hdu 0 (by omega)).mpr rfl
          have h1 := removeZeroPerm_apply v σ h0 0
          have hlt : (skipEquiv v (removeZeroPerm v ⟨σ, h0⟩ 0)).1 < v := by
            rw [h1, ← h0]; exact hdu0
          rw [skipEquiv_lt_val_iff] at hlt
          have hrev : (revPerm (removeZeroPerm v ⟨σ, h0⟩) 0).val =
              n - (removeZeroPerm v ⟨σ, h0⟩ 0).val := by
            simp [revPerm, Equiv.trans_apply, Fin.val_rev]
          omega
      · intro σ1 h1 σ2 h2 heq
        have h01 := (Finset.mem_filter.mp h1).2.2
        have h02 := (Finset.mem_filter.mp h2).2.2
        have heq' : removeZeroPerm v ⟨σ1, h01⟩ = removeZeroPerm v ⟨σ2, h02⟩ :=
          revPerm.injective heq
        exact congrArg Subtype.val ((removeZeroPerm v).injective heq')
      · intro τ hτ
        rcases (Finset.mem_filter.mp hτ).2 with ⟨hduτ, hge⟩
        let p := (removeZeroPerm v).symm (revPerm.symm τ)
        refine ⟨p.1, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, p.2⟩
          intro k hk
          have hτeq : revPerm (removeZeroPerm v p) = τ := by
            simp [p]
          cases k with
          | zero =>
            simp only [Nat.zero_mod, iff_true]
            have h1 := removeZeroPerm_apply v p.1 p.2 0
            change p.1 (Fin.succ 0) < p.1 0
            rw [p.2, ← h1, skipEquiv_lt_val_iff]
            have hp_eta : (⟨p.1, p.2⟩ : {σ : Equiv.Perm (Fin (n + 2)) // σ 0 = v}) = p := rfl
            rw [hp_eta]
            have hrev : (τ 0).val = n - (removeZeroPerm v p 0).val := by
              rw [← hτeq]; simp [revPerm, Equiv.trans_apply, Fin.val_rev]
            have hlt_n : (removeZeroPerm v p 0).val < n + 1 := (removeZeroPerm v p 0).isLt
            omega
          | succ m =>
            have hdu_m := hduτ m (by omega)
            have h1 := removeZeroPerm_apply v p.1 p.2 ⟨m + 1, by omega⟩
            have h2 := removeZeroPerm_apply v p.1 p.2 ⟨m, by omega⟩
            have hne : (⟨m + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨m, by omega⟩ := by
              intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
            have hrev_lt : τ ⟨m + 1, by omega⟩ < τ ⟨m, by omega⟩ ↔
                p.1 ⟨m + 1, by omega⟩ < p.1 ⟨m + 2, hk⟩ := by
              rw [← hτeq, revPerm_lt_iff _ _ _ hne, ← skipEquiv_lt_iff v, h1, h2]
              rfl
            have hne' : p.1 ⟨m + 1, by omega⟩ ≠ p.1 ⟨m + 2, hk⟩ := fun h => by
              have h' := congrArg Fin.val (p.1.injective h); dsimp at h'; omega
            have hnotlt : p.1 ⟨m + 2, hk⟩ < p.1 ⟨m + 1, by omega⟩ ↔
                ¬ (p.1 ⟨m + 1, by omega⟩ < p.1 ⟨m + 2, hk⟩) :=
              ⟨fun a b => lt_asymm a b, fun a => lt_of_le_of_ne (not_lt.mp a) hne'.symm⟩
            rw [hnotlt, ← hrev_lt, hdu_m]
            omega
        · simp [p]
    rw [hcard_eq]
    -- Partition T by τ 0 ∈ Ico (n + 1 - v.val) (n + 1)
    have hpart : T.card = ∑ j ∈ Finset.Ico (n + 1 - v.val) (n + 1), Ent n j := by
      let I : Finset (Fin (n + 1)) := Finset.univ.filter fun u : Fin (n + 1) => n + 1 - v.val ≤ u.val
      have hfib : T.card = ∑ u ∈ I, (T.filter fun τ => τ 0 = u).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun τ : Equiv.Perm (Fin (n + 1)) => τ 0)
          (s := T) (t := I)]
        intro τ hτ
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2.2⟩
      rw [hfib]
      have hterm : ∀ u ∈ I, (T.filter fun τ => τ 0 = u).card = Ent n u.val := by
        intro u hu
        have huI := (Finset.mem_filter.mp hu).2
        have hfeq : (T.filter fun τ => τ 0 = u) =
            (Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) => DownUp (n + 1) τ ∧ τ 0 = u) := by
          ext τ
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hdu, _⟩, rfl⟩; exact ⟨hdu, rfl⟩
          · rintro ⟨hdu, rfl⟩; exact ⟨⟨hdu, huI⟩, rfl⟩
        rw [hfeq, ih u]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_bij (fun u _ => u.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro u hu
        rw [Finset.mem_Ico]
        exact ⟨(Finset.mem_filter.mp hu).2, u.isLt⟩
      · intro u1 _ u2 _ heq; exact Fin.ext heq
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact ⟨⟨j, hj.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩, rfl⟩
    rw [hpart, ← ent_succ_sum n v.val (Nat.le_of_lt_succ v.isLt)]

open Classical in
private lemma card_downUp_all (n : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => DownUp (n + 1) σ).card =
      Ent (n + 1) (n + 1) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin (n + 1)) => σ 0)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hterm : ∀ v ∈ (Finset.univ : Finset (Fin (n + 1))),
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => DownUp (n + 1) σ).filter
        fun σ => σ 0 = v).card = Ent n v.val := by
    intro v _
    have hfeq : ((Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => DownUp (n + 1) σ).filter
        fun σ => σ 0 = v) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => DownUp (n + 1) σ ∧ σ 0 = v := by
      ext σ; simp [and_assoc]
    rw [hfeq, card_downUp_start n v]
  rw [Finset.sum_congr rfl hterm, ent_self_eq_sum]
  exact Fin.sum_univ_eq_sum_range (Ent n) (n + 1)

open Classical in
lemma A_eq_ent (s : ℕ) : A s = Ent (s + 2) (s + 2) := by
  unfold A
  rw [← card_downUp_all (s + 1)]
  refine Finset.card_bij (fun σ _ => revPerm σ) ?_ ?_ ?_
  · intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨hfol, h01⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun k hk => ?_⟩
    have hne : (⟨k + 1, hk⟩ : Fin (s + 2)) ≠ ⟨k, by omega⟩ := by
      intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
    rw [revPerm_lt_iff _ _ _ hne]
    cases k with
    | zero =>
      simp only [Nat.zero_mod, iff_true]
      simpa [rk] using h01
    | succ m =>
      have hm := hfol m (by omega)
      simp only [rk, show m + 2 < s + 2 by omega, show m + 1 < s + 2 by omega, dif_pos] at hm
      have hne' : σ ⟨m + 1, by omega⟩ ≠ σ ⟨m + 2, hk⟩ := fun h => by
        have h' := congrArg Fin.val (σ.injective h); dsimp at h'; omega
      have hflip : (σ ⟨m + 1, by omega⟩ : ℕ) < (σ ⟨m + 2, hk⟩ : ℕ) ↔
          ¬ ((σ ⟨m + 2, hk⟩ : ℕ) < (σ ⟨m + 1, by omega⟩ : ℕ)) :=
        ⟨fun a b => lt_asymm a b, fun a => lt_of_le_of_ne (not_lt.mp a) (fun h => hne' (Fin.ext h))⟩
      change (σ ⟨m + 1, by omega⟩ : ℕ) < (σ ⟨m + 2, hk⟩ : ℕ) ↔ (m + 1) % 2 = 0
      rw [hflip, hm]
      omega
  · intro σ1 _ σ2 _ heq; exact revPerm.injective heq
  · intro τ hτ
    have hdu := (Finset.mem_filter.mp hτ).2
    refine ⟨revPerm.symm τ, ?_, revPerm.apply_symm_apply τ⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro m hm
      have hdu_m : τ ⟨m + 2, by omega⟩ < τ ⟨m + 1, by omega⟩ ↔ (m + 1) % 2 = 0 := hdu (m + 1) (by omega)
      have hne : (⟨m + 2, by omega⟩ : Fin (s + 2)) ≠ ⟨m + 1, by omega⟩ := by
        intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
      simp only [rk, show m + 2 < s + 2 by omega, show m + 1 < s + 2 by omega, dif_pos]
      change (revPerm τ) ⟨m + 2, by omega⟩ < (revPerm τ) ⟨m + 1, by omega⟩ ↔ m % 2 = 0
      rw [revPerm_lt_iff _ _ _ hne]
      have hne' : τ ⟨m + 1, by omega⟩ ≠ τ ⟨m + 2, by omega⟩ := fun h => by
        have h' := congrArg Fin.val (τ.injective h); dsimp at h'; omega
      have hflip : τ ⟨m + 1, by omega⟩ < τ ⟨m + 2, by omega⟩ ↔ ¬ (τ ⟨m + 2, by omega⟩ < τ ⟨m + 1, by omega⟩) :=
        ⟨fun a b => lt_asymm a b, fun a => lt_of_le_of_ne (not_lt.mp a) hne'⟩
      rw [hflip, hdu_m]
      omega
    · have hdu0 := (hdu 0 (by omega)).mpr rfl
      simp only [rk, show 0 < s + 2 by omega, show 1 < s + 2 by omega, dif_pos]
      change (revPerm τ) 0 < (revPerm τ) 1
      rw [revPerm_lt_iff _ _ _ (fun h => by have := congrArg Fin.val h; simp at this)]
      exact hdu0

open Classical in
lemma B_eq_ent (s : ℕ) : B s = (s + 2) * Ent (s + 1) (s + 1) := by
  unfold B
  rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin (s + 2)) => σ 0)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hterm : ∀ v ∈ (Finset.univ : Finset (Fin (s + 2))),
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin (s + 2)) => Follow σ).filter
        fun σ => σ 0 = v).card = Ent (s + 1) (s + 1) := by
    intro v _
    rw [← card_downUp_all s]
    refine Finset.card_bij
      (fun σ hσ => removeZeroPerm v ⟨σ, (Finset.mem_filter.mp hσ).2⟩) ?_ ?_ ?_
    · intro σ hσ
      have hfol : Follow σ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      have h0 : σ 0 = v := (Finset.mem_filter.mp hσ).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun k hk => ?_⟩
      have h1 := removeZeroPerm_apply v σ h0 ⟨k + 1, hk⟩
      have h2 := removeZeroPerm_apply v σ h0 ⟨k, by omega⟩
      rw [← skipEquiv_lt_iff v, h1, h2]
      have hf := hfol k (by omega)
      simpa [rk, show k + 2 < s + 2 by omega, show k + 1 < s + 2 by omega] using hf
    · intro σ1 h1 σ2 h2 heq
      have h01 := (Finset.mem_filter.mp h1).2
      have h02 := (Finset.mem_filter.mp h2).2
      exact congrArg Subtype.val ((removeZeroPerm v).injective heq)
    · intro τ hτ
      have hdu := (Finset.mem_filter.mp hτ).2
      let p := (removeZeroPerm v).symm τ
      refine ⟨p.1, ?_, by simp [p]⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun k hk => ?_⟩, p.2⟩
      simp only [rk, show k + 2 < s + 2 by omega, show k + 1 < s + 2 by omega, dif_pos]
      have h1 := removeZeroPerm_apply v p.1 p.2 ⟨k + 1, by omega⟩
      have h2 := removeZeroPerm_apply v p.1 p.2 ⟨k, by omega⟩
      have hpτ : removeZeroPerm v p = τ := (removeZeroPerm v).apply_symm_apply τ
      rw [hpτ] at h1 h2
      have h1' : (skipEquiv v (τ ⟨k + 1, by omega⟩)).1 = p.1 ⟨k + 2, by omega⟩ := h1
      have h2' : (skipEquiv v (τ ⟨k, by omega⟩)).1 = p.1 ⟨k + 1, by omega⟩ := h2
      have hlt : p.1 ⟨k + 2, by omega⟩ < p.1 ⟨k + 1, by omega⟩ ↔
          τ ⟨k + 1, by omega⟩ < τ ⟨k, by omega⟩ := by
        rw [← h1', ← h2', skipEquiv_lt_iff]
      change p.1 ⟨k + 2, by omega⟩ < p.1 ⟨k + 1, by omega⟩ ↔ k % 2 = 0
      rw [hlt]
      exact hdu k (by omega)
  rw [Finset.sum_congr rfl hterm]
  simp

-- ============================================================================
-- Part 2: Iterated integral P n x and Bernstein polynomial identity
-- ============================================================================

noncomputable def P : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => ∫ t in (0 : ℝ)..x, P n (1 - t)

noncomputable def bern (n : ℕ) (x : ℝ) : ℝ :=
  (1 / (n.factorial : ℝ)) *
    ∑ k ∈ Finset.range (n + 1), (Ent n k : ℝ) * (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)

private lemma hasDerivAt_bern_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (bern (n + 1)) (bern n (1 - x)) x := by
  -- Differentiate B_{n+1, k}(x) = C(n+1, k) * x^k * (1 - x)^(n+1-k)
  -- Derivative of ∑_{k=0}^{n+1} c_k B_{n+1,k}(x) is (n+1) ∑_{k=0}^{n} (c_{k+1} - c_k) B_{n,k}(x)
  let term (k : ℕ) (t : ℝ) : ℝ :=
    (Ent (n + 1) k : ℝ) * ((n + 1).choose k : ℝ) * t ^ k * (1 - t) ^ (n + 1 - k)
  let term' (k : ℕ) (t : ℝ) : ℝ :=
    (Ent (n + 1) k : ℝ) * ((n + 1).choose k : ℝ) *
      ((k : ℝ) * t ^ (k - 1) * (1 - t) ^ (n + 1 - k) -
        t ^ k * (((n + 1 - k : ℕ) : ℝ) * (1 - t) ^ (n + 1 - k - 1)))
  have hterm : ∀ k ∈ Finset.range (n + 2), HasDerivAt (term k) (term' k x) x := by
    intro k _
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * x ^ (k - 1)) x := hasDerivAt_pow k x
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (n + 1 - k))
        (((n + 1 - k : ℕ) : ℝ) * (1 - x) ^ (n + 1 - k - 1) * (-1)) x := by
      have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        rw [zero_sub] at h
        exact h
      exact (hasDerivAt_pow (n + 1 - k) (1 - x)).comp x ha
    have h12 := h1.mul h2
    have hcm := h12.const_mul ((Ent (n + 1) k : ℝ) * ((n + 1).choose k : ℝ))
    have hfn : (fun t : ℝ => (Ent (n + 1) k : ℝ) * ((n + 1).choose k : ℝ) * (t ^ k * (1 - t) ^ (n + 1 - k))) =
        term k := by ext t; simp only [term]; ring
    change HasDerivAt (fun t : ℝ => (Ent (n + 1) k : ℝ) * ((n + 1).choose k : ℝ) * (t ^ k * (1 - t) ^ (n + 1 - k))) _ x at hcm
    rw [hfn] at hcm
    have hval : (Ent (n + 1) k : ℝ) * ((n + 1).choose k : ℝ) *
        ((k : ℝ) * x ^ (k - 1) * (1 - x) ^ (n + 1 - k) +
          x ^ k * (((n + 1 - k : ℕ) : ℝ) * (1 - x) ^ (n + 1 - k - 1) * -1)) = term' k x := by
      dsimp only [term']; ring
    rw [hval] at hcm
    exact hcm
  have hsum := (HasDerivAt.fun_sum hterm).const_mul (1 / ((n + 1).factorial : ℝ))
  have hval_sum : (1 / ((n + 1).factorial : ℝ)) * ∑ k ∈ Finset.range (n + 2), term' k x =
      bern n (1 - x) := by
    have hsplit : ∑ k ∈ Finset.range (n + 2), term' k x =
        (∑ k ∈ Finset.range (n + 2),
          (Ent (n + 1) k : ℝ) * ((n + 1).choose k : ℝ) * (k : ℝ) * x ^ (k - 1) * (1 - x) ^ (n + 1 - k)) -
        (∑ k ∈ Finset.range (n + 2),
          (Ent (n + 1) k : ℝ) * ((n + 1).choose k : ℝ) * ((n + 1 - k : ℕ) : ℝ) * x ^ k * (1 - x) ^ (n + 1 - k - 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [term']; ring
    rw [hsplit]
    -- Shift first sum (k = 0 term is 0)
    have hS1 : ∑ k ∈ Finset.range (n + 2),
        (Ent (n + 1) k : ℝ) * ((n + 1).choose k : ℝ) * (k : ℝ) * x ^ (k - 1) * (1 - x) ^ (n + 1 - k) =
        ((n + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (n + 1),
          (Ent (n + 1) (j + 1) : ℝ) * (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub1 : j + 1 - 1 = j := by omega
      have hsub2 : n + 1 - (j + 1) = n - j := by omega
      have hch : ((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
        have hnat := Nat.add_one_mul_choose_eq n j
        have hnat' : (n + 1).choose (j + 1) * (j + 1) = (n + 1) * n.choose j := by linarith
        exact_mod_cast hnat'
      rw [hsub1, hsub2]
      linear_combination (Ent (n + 1) (j + 1) : ℝ) * x ^ j * (1 - x) ^ (n - j) * hch
    -- Drop last term of second sum (k = n + 1 term is 0)
    have hS2 : ∑ k ∈ Finset.range (n + 2),
        (Ent (n + 1) k : ℝ) * ((n + 1).choose k : ℝ) * ((n + 1 - k : ℕ) : ℝ) * x ^ k * (1 - x) ^ (n + 1 - k - 1) =
        ((n + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (n + 1),
          (Ent (n + 1) j : ℝ) * (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : n + 1 - j - 1 = n - j := by omega
      have hch : ((n + 1).choose j : ℝ) * ((n + 1 - j : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
        have hnat : (n + 1).choose j * (n + 1 - j) = (n + 1) * n.choose j := by
          have hsym1 : (n + 1).choose j = (n + 1).choose (n + 1 - j) :=
            (Nat.choose_symm (by omega)).symm
          have hsym2 : n.choose j = n.choose (n - j) := (Nat.choose_symm hjn).symm
          rw [hsym1, hsym2]
          have hsub' : n + 1 - j = (n - j) + 1 := by omega
          rw [hsub']
          have := Nat.add_one_mul_choose_eq n (n - j)
          linarith
        exact_mod_cast hnat
      rw [hsub]
      linear_combination (Ent (n + 1) j : ℝ) * x ^ j * (1 - x) ^ (n - j) * hch
    rw [hS1, hS2, ← mul_sub, ← Finset.sum_sub_distrib]
    have hdiff : ∑ j ∈ Finset.range (n + 1),
        ((Ent (n + 1) (j + 1) : ℝ) * (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) -
          (Ent (n + 1) j : ℝ) * (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)) =
        ∑ j ∈ Finset.range (n + 1),
          (Ent n (n - j) : ℝ) * (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hent : (Ent (n + 1) (j + 1) : ℝ) = (Ent (n + 1) j : ℝ) + (Ent n (n - j) : ℝ) := by
        simp only [Ent, hjn, ite_true, Nat.cast_add]
      rw [hent]; ring
    rw [hdiff]
    -- Reverse index j ↦ n - j to match bern n (1 - x)
    have hrev : ∑ j ∈ Finset.range (n + 1),
        (Ent n (n - j) : ℝ) * (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) =
        ∑ k ∈ Finset.range (n + 1),
          (Ent n k : ℝ) * (n.choose k : ℝ) * (1 - x) ^ k * (1 - (1 - x)) ^ (n - k) := by
      rw [← Finset.sum_range_reflect (fun k => (Ent n k : ℝ) * (n.choose k : ℝ) * (1 - x) ^ k * (1 - (1 - x)) ^ (n - k)) (n + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub1 : n + 1 - 1 - j = n - j := by omega
      have hsub2 : n - (n - j) = j := by omega
      have hch : n.choose (n - j) = n.choose j := Nat.choose_symm hjn
      have h1x : 1 - (1 - x) = x := by ring
      rw [hsub1, hsub2, hch, h1x]
      ring
    rw [hrev]
    unfold bern
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hne1, hne2]
  rw [hval_sum] at hsum
  exact hsum

lemma P_eq_bern (n : ℕ) (x : ℝ) : P n x = bern n x := by
  induction n generalizing x with
  | zero =>
    simp [P, bern, Ent]
  | succ n ih =>
    unfold P
    have hfn : (fun t => P n (1 - t)) = fun t => bern n (1 - t) := funext fun t => ih (1 - t)
    rw [hfn]
    have hcont : Continuous (fun t => bern n (1 - t)) := by
      unfold bern
      refine continuous_const.mul (continuous_finset_sum _ fun k _ => ?_)
      have h1 : Continuous (fun t : ℝ => (1 - t) ^ k) := (continuous_const.sub continuous_id).pow k
      have h2 : Continuous (fun t : ℝ => (1 - (1 - t)) ^ (n - k)) :=
        (continuous_const.sub (continuous_const.sub continuous_id)).pow (n - k)
      exact ((continuous_const.mul h1).mul h2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_bern_succ n t) (hcont.intervalIntegrable 0 x)
    rw [hftc]
    have h0 : bern (n + 1) 0 = 0 := by
      unfold bern
      rw [Finset.sum_eq_zero]
      · ring
      · intro k _
        cases k with
        | zero => simp [Ent]
        | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
    rw [h0, sub_zero]

lemma P_one (n : ℕ) : P n 1 = (Ent n n : ℝ) / (n.factorial : ℝ) := by
  rw [P_eq_bern]
  unfold bern
  rw [Finset.sum_eq_single n]
  · simp [Nat.choose_self]
    ring
  · intro k hk hne
    have hkn : k < n := by
      have := Finset.mem_range.mp hk; omega
    have hpos : n - k ≠ 0 := by omega
    simp [sub_self, zero_pow hpos]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

lemma a_eq_ratio_P (s : ℕ) : (a s : ℝ) = P (s + 2) 1 / P (s + 1) 1 := by
  unfold a
  push_cast
  rw [A_eq_ent, B_eq_ent, P_one, P_one]
  have hfac : ((s + 2).factorial : ℝ) = ((s + 2 : ℕ) : ℝ) * ((s + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hne1 : ((s + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : ((s + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : (Ent (s + 1) (s + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ent_pos (s + 1)).ne'
  rw [Nat.cast_mul, hfac]
  field_simp [hne1, hne2, hne3]

-- ============================================================================
-- Part 3: Fourier series of P n (1 - 2x/π) and exact formula for P n 1
-- ============================================================================

noncomputable def Lval (n : ℕ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ (j * (n - 1)) / ((2 * j + 1 : ℕ) : ℝ) ^ (n + 1)

private lemma summable_odd_inv_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun j : ℕ => 1 / ((2 * j + 1 : ℕ) : ℝ) ^ k) := by
  have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k) := by
    simpa [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < k)
  exact h1.comp_injective (fun a b h => by omega)

private lemma summable_fourier_term (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    Summable (fun j : ℕ =>
      (-1 : ℝ) ^ (j * (n - 1)) * Real.cos ((2 * j + 1 : ℕ) * x) / ((2 * j + 1 : ℕ) : ℝ) ^ (n + 1)) := by
  refine Summable.of_norm_bounded (summable_odd_inv_pow (k := n + 1) (by omega)) fun j => ?_
  have hnn : 0 ≤ ((2 * j + 1 : ℕ) : ℝ) ^ (n + 1) := pow_nonneg (Nat.cast_nonneg _) _
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hnn]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hnn

private lemma fourier_base (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    1 - 2 * x / Real.pi =
      2 * (2 / Real.pi) ^ 2 *
        ∑' j : ℕ, Real.cos ((2 * j + 1 : ℕ) * x) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hy1 : x / (2 * Real.pi) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg hx.1 (by positivity)
    · rw [div_le_one (by positivity)]; linarith [hx.2]
  have hy2 : x / Real.pi ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg hx.1 hpi.le
    · rw [div_le_one hpi]; linarith [hx.2]
  have hS1 := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hy1
  have hS2 := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hy2
  have hB2 : ∀ y : ℝ, (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval y =
      y ^ 2 - y + 1 / 6 := by
    intro y
    rw [Polynomial.bernoulli_def, Polynomial.map_sum, Polynomial.eval_finsetSum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Polynomial.map_monomial, Polynomial.eval_monomial, eq_ratCast]
    have h0 : _root_.bernoulli 0 = 1 := bernoulli_zero
    have h1 : _root_.bernoulli 1 = -1 / 2 := bernoulli_one
    have h2 : _root_.bernoulli 2 = 6⁻¹ := bernoulli_two
    norm_num [h0, h1, h2]
    ring
  have hS1' : ∑' n : ℕ, Real.cos ((n : ℝ) * x) / (n : ℝ) ^ 2 =
      Real.pi ^ 2 * ((x / (2 * Real.pi)) ^ 2 - x / (2 * Real.pi) + 1 / 6) := by
    have hts := hS1.tsum_eq
    have heq_fn : (fun n : ℕ => 1 / (n : ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * (n : ℝ) * (x / (2 * Real.pi)))) =
        fun n : ℕ => Real.cos ((n : ℝ) * x) / (n : ℝ) ^ 2 := by
      ext n
      have harg : 2 * Real.pi * (n : ℝ) * (x / (2 * Real.pi)) = (n : ℝ) * x := by
        field_simp [hpi.ne']
      rw [harg]; ring
    rw [heq_fn, hB2] at hts
    rw [hts]
    rw [show (2 * 1 : ℕ) = 2 from rfl, show Nat.factorial 2 = 2 by decide]
    push_cast
    ring
  have hS2' : ∑' m : ℕ, Real.cos ((2 * m : ℕ) * x) / ((2 * m : ℕ) : ℝ) ^ 2 =
      (1 / 4 : ℝ) * (Real.pi ^ 2 * ((x / Real.pi) ^ 2 - x / Real.pi + 1 / 6)) := by
    have hts := hS2.tsum_eq
    have heq_fn : (fun m : ℕ => 1 / (m : ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * (m : ℝ) * (x / Real.pi))) =
        fun m : ℕ => Real.cos ((2 * m : ℕ) * x) / (m : ℝ) ^ 2 := by
      ext m
      have harg : 2 * Real.pi * (m : ℝ) * (x / Real.pi) = ((2 * m : ℕ) : ℝ) * x := by
        push_cast; field_simp [hpi.ne']
      rw [harg]; ring
    rw [heq_fn, hB2] at hts
    have hmul : ∑' m : ℕ, Real.cos ((2 * m : ℕ) * x) / ((2 * m : ℕ) : ℝ) ^ 2 =
        (1 / 4 : ℝ) * ∑' m : ℕ, Real.cos ((2 * m : ℕ) * x) / (m : ℝ) ^ 2 := by
      rw [← tsum_mul_left]
      congr 1; ext m; push_cast; ring
    rw [hmul, hts]
    rw [show (2 * 1 : ℕ) = 2 from rfl, show Nat.factorial 2 = 2 by decide]
    push_cast
    ring
  have hsum_all : Summable (fun n : ℕ => Real.cos ((n : ℝ) * x) / (n : ℝ) ^ 2) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
      simpa [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    refine Summable.of_norm_bounded h1 fun n => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (sq_nonneg (n : ℝ))
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => Real.cos ((n : ℝ) * x) / (n : ℝ) ^ 2)
    (hsum_all.comp_injective (fun a b h => by omega))
    (hsum_all.comp_injective (fun a b h => by omega))
  have hodd : ∑' j : ℕ, Real.cos (((2 * j + 1 : ℕ) : ℝ) * x) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 =
      Real.pi ^ 2 / 8 * (1 - 2 * x / Real.pi) := by
    have h1 : (∑' m : ℕ, Real.cos (((2 * m : ℕ) : ℝ) * x) / ((2 * m : ℕ) : ℝ) ^ 2) +
        (∑' j : ℕ, Real.cos (((2 * j + 1 : ℕ) : ℝ) * x) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) =
        ∑' n : ℕ, Real.cos ((n : ℝ) * x) / (n : ℝ) ^ 2 := hsplit
    rw [hS1', hS2'] at h1
    have hlin : Real.pi ^ 2 * ((x / (2 * Real.pi)) ^ 2 - x / (2 * Real.pi) + 1 / 6) -
        (1 / 4 : ℝ) * (Real.pi ^ 2 * ((x / Real.pi) ^ 2 - x / Real.pi + 1 / 6)) =
        Real.pi ^ 2 / 8 * (1 - 2 * x / Real.pi) := by
      field_simp [hpi.ne']; ring
    linarith
  rw [hodd]
  field_simp [hpi.ne']
  ring

private lemma sin_odd_half_pi_sub (j : ℕ) (x : ℝ) :
    Real.sin (((2 * j + 1 : ℕ) : ℝ) * (Real.pi / 2 - x)) =
      (-1 : ℝ) ^ j * Real.cos (((2 * j + 1 : ℕ) : ℝ) * x) := by
  have harg : ((2 * j + 1 : ℕ) : ℝ) * (Real.pi / 2 - x) =
      (Real.pi / 2 - ((2 * j + 1 : ℕ) : ℝ) * x) + (j : ℝ) * Real.pi := by
    push_cast; ring
  rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub]

private lemma P_fourier (n : ℕ) (hn : 1 ≤ n) :
    ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      P n (1 - 2 * x / Real.pi) =
        2 * (2 / Real.pi) ^ (n + 1) *
          ∑' j : ℕ, (-1 : ℝ) ^ (j * (n - 1)) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * x) /
            ((2 * j + 1 : ℕ) : ℝ) ^ (n + 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro x hx
      have hP1 : P 1 (1 - 2 * x / Real.pi) = 1 - 2 * x / Real.pi := by
        simp [P]
      rw [hP1]
      simpa using fourier_base x hx
    | succ m' =>
      intro x hx
      have hpi : 0 < Real.pi := Real.pi_pos
      have hm1 : 1 ≤ m' + 1 := Nat.succ_pos m'
      -- P (m'+2) (1 - 2x/π) = ∫ t in 0..(1 - 2x/π), P (m'+1) (1 - t)
      -- Substitute t = 2u/π: = (2/π) * ∫ u in 0..(π/2 - x), P (m'+1) (1 - 2u/π)
      unfold P
      have hsubst : ∫ t in (0 : ℝ)..(1 - 2 * x / Real.pi), P (m' + 1) (1 - t) =
          (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2 - x), P (m' + 1) (1 - 2 * u / Real.pi) := by
        have hcomp := intervalIntegral.integral_comp_mul_left
          (f := fun t => P (m' + 1) (1 - t)) (a := (0 : ℝ)) (b := Real.pi / 2 - x)
          (c := 2 / Real.pi) (by positivity)
        have hb : (2 / Real.pi) * (Real.pi / 2 - x) = 1 - 2 * x / Real.pi := by
          field_simp [hpi.ne']
        rw [mul_zero, hb] at hcomp
        have hfn : (fun u => P (m' + 1) (1 - 2 / Real.pi * u)) =
            fun u => P (m' + 1) (1 - 2 * u / Real.pi) := by
          ext u; congr 1; ring
        rw [hfn, smul_eq_mul] at hcomp
        have hne : (2 / Real.pi) ≠ 0 := by positivity
        have hmul_eq : (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2 - x), P (m' + 1) (1 - 2 * u / Real.pi) =
            (2 / Real.pi) * ((2 / Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(1 - 2 * x / Real.pi), P (m' + 1) (1 - t)) :=
          congrArg ((2 / Real.pi) * ·) hcomp
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul_eq
        exact hmul_eq.symm
      rw [hsubst]
      -- Replace integrand on [0, π/2 - x] using IH
      have hle : (0 : ℝ) ≤ Real.pi / 2 - x := by linarith [hx.2]
      have hcongr : ∫ u in (0 : ℝ)..(Real.pi / 2 - x), P (m' + 1) (1 - 2 * u / Real.pi) =
          ∫ u in (0 : ℝ)..(Real.pi / 2 - x),
            2 * (2 / Real.pi) ^ (m' + 2) *
              ∑' j : ℕ, (-1 : ℝ) ^ (j * m') * Real.cos (((2 * j + 1 : ℕ) : ℝ) * u) /
                ((2 * j + 1 : ℕ) : ℝ) ^ (m' + 2) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hle] at hu
        have hu_mem : u ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨hu.1, by linarith [hu.2, hx.1]⟩
        simpa using ih hm1 u hu_mem
      rw [hcongr, intervalIntegral.integral_const_mul]
      -- Swap integral and tsum via dominated convergence
      let F : ℕ → ℝ → ℝ := fun j u =>
        (-1 : ℝ) ^ (j * m') * Real.cos (((2 * j + 1 : ℕ) : ℝ) * u) /
          ((2 * j + 1 : ℕ) : ℝ) ^ (m' + 2)
      let B : ℕ → ℝ → ℝ := fun j _ => 1 / ((2 * j + 1 : ℕ) : ℝ) ^ (m' + 2)
      have hBsum : Summable (fun j : ℕ => 1 / ((2 * j + 1 : ℕ) : ℝ) ^ (m' + 2)) :=
        summable_odd_inv_pow (by omega)
      have hswap := intervalIntegral.hasSum_integral_of_dominated_convergence
        (a := (0 : ℝ)) (b := Real.pi / 2 - x) (μ := volume) (F := F) (f := fun u => ∑' j, F j u) B
        (fun j => ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const _).aestronglyMeasurable)
        (fun j => Filter.Eventually.of_forall fun u _ => by
          rw [Real.norm_eq_abs]
          dsimp only [F, B]
          have hnn : 0 ≤ ((2 * j + 1 : ℕ) : ℝ) ^ (m' + 2) := pow_nonneg (Nat.cast_nonneg _) _
          rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnn]
          exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hnn)
        (Filter.Eventually.of_forall fun _ _ => hBsum)
        (show IntervalIntegrable (fun _ : ℝ => ∑' j : ℕ, 1 / ((2 * j + 1 : ℕ) : ℝ) ^ (m' + 2)) volume 0 (Real.pi / 2 - x) from
          continuous_const.intervalIntegrable _ _)
        (Filter.Eventually.of_forall fun u _ => (summable_fourier_term (m' + 1) hm1 u).hasSum)
      rw [← hswap.tsum_eq]
      -- Compute each term's integral: ∫ u in 0..(π/2 - x), F j u
      have hterm_int : ∀ j : ℕ, ∫ u in (0 : ℝ)..(Real.pi / 2 - x), F j u =
          (-1 : ℝ) ^ (j * (m' + 1)) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * x) /
            ((2 * j + 1 : ℕ) : ℝ) ^ (m' + 3) := by
        intro j
        set c : ℝ := ((2 * j + 1 : ℕ) : ℝ)
        have hcpos : 0 < c := by positivity
        have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (Real.pi / 2 - x),
            HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ (j * m') * Real.sin (c * t) / c ^ (m' + 3))
              (F j u) u := by
          intro u _
          have h1 : HasDerivAt (fun t : ℝ => Real.sin (c * t)) (Real.cos (c * u) * c) u := by
            have hcomp := (Real.hasDerivAt_sin (c * u)).comp u ((hasDerivAt_id u).const_mul c)
            rw [mul_one] at hcomp
            exact hcomp
          have h2 := (h1.const_mul ((-1 : ℝ) ^ (j * m'))).div_const (c ^ (m' + 3))
          have hval : (-1 : ℝ) ^ (j * m') * (Real.cos (c * u) * c) / c ^ (m' + 3) = F j u := by
            dsimp only [F, c]
            rw [pow_succ]
            field_simp [hcpos.ne']
          rw [hval] at h2
          exact h2
        have hcontF : Continuous (F j) :=
          (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcontF.intervalIntegrable _ _)]
        simp only [mul_zero, Real.sin_zero, mul_zero, zero_div, sub_zero]
        dsimp only [c]
        rw [sin_odd_half_pi_sub j x]
        have hpow : (-1 : ℝ) ^ (j * m') * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (j * (m' + 1)) := by
          rw [← pow_add, ← mul_add_one]
        calc (-1 : ℝ) ^ (j * m') * ((-1 : ℝ) ^ j * Real.cos (((2 * j + 1 : ℕ) : ℝ) * x)) /
              ((2 * j + 1 : ℕ) : ℝ) ^ (m' + 3)
            = ((-1 : ℝ) ^ (j * m') * (-1 : ℝ) ^ j) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * x) /
              ((2 * j + 1 : ℕ) : ℝ) ^ (m' + 3) := by ring
          _ = (-1 : ℝ) ^ (j * (m' + 1)) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * x) /
              ((2 * j + 1 : ℕ) : ℝ) ^ (m' + 3) := by rw [hpow]
      simp_rw [hterm_int]
      have hpow2 : (2 / Real.pi) * (2 * (2 / Real.pi) ^ (m' + 2)) = 2 * (2 / Real.pi) ^ (m' + 3) := by
        rw [pow_succ]; ring
      rw [← mul_assoc, hpow2]
      rfl

lemma P_one_eq_Lval (n : ℕ) (hn : 1 ≤ n) :
    P n 1 = 2 * (2 / Real.pi) ^ (n + 1) * Lval n := by
  have h := P_fourier n hn 0 ⟨le_rfl, by positivity⟩
  simpa [Lval] using h

lemma Lval_pos (n : ℕ) (hn : 1 ≤ n) : 0 < Lval n := by
  have h1 := P_one_eq_Lval n hn
  have hPpos : 0 < P n 1 := by
    rw [P_one]
    exact div_pos (Nat.cast_pos.mpr (ent_pos n)) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hfac : 0 < 2 * (2 / Real.pi) ^ (n + 1) := by positivity
  nlinarith

lemma a_eq_ratio_Lval (s : ℕ) :
    (a s : ℝ) = (2 / Real.pi) * (Lval (s + 2) / Lval (s + 1)) := by
  rw [a_eq_ratio_P, P_one_eq_Lval (s + 2) (by omega), P_one_eq_Lval (s + 1) (by omega)]
  have hpi : (2 / Real.pi) ≠ 0 := by positivity
  have hL : Lval (s + 1) ≠ 0 := (Lval_pos (s + 1) (by omega)).ne'
  rw [pow_succ]
  field_simp [hpi, hL]

-- Limit Lval (n + 1) → 1 as n → ∞, hence a s → 2 / π
lemma tendsto_Lval : Filter.Tendsto (fun n : ℕ => Lval (n + 1)) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hbase : ∑' j : ℕ, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by
    have h := fourier_base 0 ⟨le_rfl, by positivity⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    simp only [mul_zero, zero_div, sub_zero, Real.cos_zero] at h
    have hne : 2 * (2 / Real.pi) ^ 2 ≠ 0 := by positivity
    have : 2 * (2 / Real.pi) ^ 2 * (Real.pi ^ 2 / 8) = 1 := by field_simp [hpi.ne']; ring
    nlinarith
  -- For n ≥ 1, |Lval (n + 1) - 1| ≤ (1 / 3) ^ n * (π^2 / 8)
  have hbound : ∀ n : ℕ, 1 ≤ n → |Lval (n + 1) - 1| ≤ (1 / 3 : ℝ) ^ n * (Real.pi ^ 2 / 8) := by
    intro n hn
    have hsum : Summable (fun j : ℕ => (-1 : ℝ) ^ (j * n) / ((2 * j + 1 : ℕ) : ℝ) ^ (n + 2)) := by
      simpa using summable_fourier_term (n + 1) (by omega) 0
    have hsplit : Lval (n + 1) = 1 + ∑' j : ℕ, (-1 : ℝ) ^ ((j + 1) * n) / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (n + 2) := by
      unfold Lval
      have := hsum.tsum_eq_zero_add
      simpa using this
    rw [hsplit, add_sub_cancel_left]
    have hsum_tail : Summable (fun j : ℕ => (-1 : ℝ) ^ ((j + 1) * n) / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (n + 2)) :=
      hsum.comp_injective Nat.succ_injective
    have hsum_dom : Summable (fun j : ℕ => (1 / 3 : ℝ) ^ n * (1 / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ 2)) :=
      ((summable_odd_inv_pow (k := 2) le_rfl).comp_injective Nat.succ_injective).mul_left _
    have hle1 : |∑' j : ℕ, (-1 : ℝ) ^ ((j + 1) * n) / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (n + 2)| ≤
        ∑' j : ℕ, (1 / 3 : ℝ) ^ n * (1 / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ 2) := by
      calc |∑' j : ℕ, (-1 : ℝ) ^ ((j + 1) * n) / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (n + 2)|
          ≤ ∑' j : ℕ, |(-1 : ℝ) ^ ((j + 1) * n) / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (n + 2)| := by
            have hnt := norm_tsum_le_tsum_norm hsum_tail.norm
            simp only [Real.norm_eq_abs] at hnt
            exact hnt
        _ ≤ ∑' j : ℕ, (1 / 3 : ℝ) ^ n * (1 / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ 2) := by
            refine hsum_tail.norm.tsum_le_tsum (fun j => ?_) hsum_dom
            rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)]
            have h3 : (3 : ℝ) ≤ ((2 * (j + 1) + 1 : ℕ) : ℝ) := by
              have : 3 ≤ 2 * (j + 1) + 1 := by omega
              exact_mod_cast this
            have hpow3 : (3 : ℝ) ^ n ≤ ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ n :=
              pow_le_pow_left₀ (by norm_num) h3 n
            have hinv : 1 / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ n ≤ (1 / 3 : ℝ) ^ n := by
              rw [one_div_pow]
              exact one_div_le_one_div_of_le (by positivity) hpow3
            have hsplit_pow : 1 / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (n + 2) =
                (1 / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ n) * (1 / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ 2) := by
              rw [pow_add]; ring
            rw [hsplit_pow]
            exact mul_le_mul_of_nonneg_right hinv (by positivity)
    refine hle1.trans ?_
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsplit2 := (summable_odd_inv_pow (k := 2) le_rfl).tsum_eq_zero_add
    rw [hbase] at hsplit2
    have h1nonneg : (0 : ℝ) ≤ 1 := by norm_num
    linarith
  have htend0 : Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n * (Real.pi ^ 2 / 8)) Filter.atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
    simpa using h.mul_const (Real.pi ^ 2 / 8)
  rw [Metric.tendsto_atTop] at htend0
  obtain ⟨N, hN⟩ := htend0 ε hε
  refine ⟨max N 1, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hlt := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  exact (hbound n hn1).trans_lt hlt

-- ============================================================================
-- Part 4: Multiplicative Dirichlet convolution for c(n)
-- ============================================================================

def chiFull (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

lemma chiFull_odd_eq (j : ℕ) : chiFull (2 * j + 1) = (-1 : ℤ) ^ j := by
  unfold chiFull
  have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
  simp only [hodd, ite_false]
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h4 : (2 * (k + k) + 1) % 4 = 1 := by omega
    simp only [h4, ite_true]
    rw [← two_mul, pow_mul]; norm_num
  · have h4 : (2 * (2 * k + 1) + 1) % 4 = 3 := by omega
    simp only [h4, show (3 : ℕ) ≠ 1 by decide, ite_false]
    rw [pow_add, pow_mul]; norm_num

lemma chiFull_mul (a b : ℕ) : chiFull (a * b) = chiFull a * chiFull b := by
  unfold chiFull
  have ha := Nat.mod_lt a (by norm_num : 0 < 4)
  have hb := Nat.mod_lt b (by norm_num : 0 < 4)
  have h2a : a % 2 = (a % 4) % 2 := by omega
  have h2b : b % 2 = (b % 4) % 2 := by omega
  have h4ab : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  have h2ab : (a * b) % 2 = ((a % 4) * (b % 4)) % 2 := by
    rw [Nat.mul_mod, h2a, h2b, ← Nat.mul_mod]
  rw [h2a, h2b, h4ab, h2ab]
  set r := a % 4
  set s := b % 4
  interval_cases r <;> interval_cases s <;> decide

lemma chiFull_prime (p : ℕ) (hp : p % 2 = 1) : chiFull p = chi p := by
  unfold chiFull chi
  have : p % 2 ≠ 0 := by omega
  simp [this]

lemma four_mul_round_odd (p : ℕ) (hp : p % 2 = 1) :
    4 * round ((p : ℚ) / 4) = (p : ℤ) - chi p := by
  unfold chi
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h1 | h3
  · simp only [h1, ite_true]
    set q := p / 4
    have hpq : p = 4 * q + 1 := by omega
    have hround : round ((p : ℚ) / 4) = (q : ℤ) := by
      rw [round_eq_iff]
      push_cast [hpq]
      constructor <;> linarith
    rw [hround]; omega
  · simp only [h3, show (3 : ℕ) ≠ 1 by decide, ite_false]
    set q := p / 4
    have hpq : p = 4 * q + 3 := by omega
    have hround : round ((p : ℚ) / 4) = (q : ℤ) + 1 := by
      rw [round_eq_iff]
      push_cast [hpq]
      constructor <;> linarith
    rw [hround]; omega

lemma c_prime_pow (p α : ℕ) (hp : p.Prime) (hp2 : p % 2 = 1) (hα : 1 ≤ α) :
    c (p ^ α) = ((chi p : ℤ) - (p : ℤ)) * (chi p) ^ (α - 1) := by
  unfold c
  have hodd : (p ^ α) % 2 ≠ 0 := by
    rw [Nat.pow_mod, hp2, one_pow]; norm_num
  simp only [hodd, ite_false]
  rw [Nat.Prime.factorization_pow hp, Finsupp.prod,
    Finsupp.support_single_ne_zero p (by omega), Finset.prod_singleton, Finsupp.single_eq_same]
  have h4 := four_mul_round_odd p hp2
  have hchi2 : chi p ^ 2 = 1 := by unfold chi; split_ifs <;> norm_num
  have hexp : chi p ^ (α + 1) = chi p ^ (α - 1) := by
    have : α + 1 = (α - 1) + 2 := by omega
    rw [this, pow_add, hchi2, mul_one]
  rw [hexp]
  linear_combination -h4 * (chi p) ^ (α - 1)

lemma c_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    c (a * b) = c a * c b := by
  unfold c
  by_cases ha2 : a % 2 = 0
  · have hab2 : (a * b) % 2 = 0 := by rw [Nat.mul_mod, ha2, zero_mul, Nat.zero_mod]
    simp [ha2, hab2]
  · by_cases hb2 : b % 2 = 0
    · have hab2 : (a * b) % 2 = 0 := by rw [Nat.mul_mod, hb2, mul_zero, Nat.zero_mod]
      simp [hb2, hab2]
    · have hab2 : (a * b) % 2 ≠ 0 := by
        have ha1 : a % 2 = 1 := by omega
        have hb1 : b % 2 = 1 := by omega
        rw [Nat.mul_mod, ha1, hb1]; norm_num
      simp only [ha2, hb2, hab2, ite_false]
      rw [Nat.factorization_mul ha hb]
      have hdisj : Disjoint a.factorization.support b.factorization.support := by
        rw [Finset.disjoint_left]
        intro p hpa hpb
        have hpa' : p ∈ a.primeFactors := by simpa [Nat.support_factorization] using hpa
        have hpb' : p ∈ b.primeFactors := by simpa [Nat.support_factorization] using hpb
        exact (Nat.prime_of_mem_primeFactors hpa').not_dvd_one
          (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa') (Nat.dvd_of_mem_primeFactors hpb'))
      rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, Finsupp.support_add_eq hdisj, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        have h0 : b.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hp)
        simp [Finsupp.add_apply, h0]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have h0 : a.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hp)
        simp [Finsupp.add_apply, h0]

lemma c_one : c 1 = 1 := by
  simp [c]

lemma conv_c_prime_pow (p α : ℕ) (hp : p.Prime) (hp2 : p % 2 = 1) :
    ∑ d ∈ (p ^ α).divisors, ((p ^ α / d : ℕ) : ℤ) * c d = chiFull (p ^ α) := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ k ∈ Finset.range (α + 1),
      ((p ^ α / p ^ k : ℕ) : ℤ) * c (p ^ k) =
        if k = 0 then (p : ℤ) ^ α
        else (p : ℤ) ^ (α - k) * chi p ^ k - (p : ℤ) ^ (α - k + 1) * chi p ^ (k - 1) := by
    intro k hk
    have hkα : k ≤ α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdiv : p ^ α / p ^ k = p ^ (α - k) := Nat.pow_div hkα hp.pos
    rw [hdiv, Nat.cast_pow]
    cases k with
    | zero => simp [c_one]
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [c_prime_pow p (j + 1) hp hp2 (Nat.succ_pos j), Nat.add_sub_cancel]
      rw [pow_succ (chi p) j, pow_succ (p : ℤ) (α - (j + 1))]
      ring
  rw [Finset.sum_congr rfl hterm]
  -- Telescoping sum over range (α + 1) = chi p ^ α
  have htele : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1),
        (if k = 0 then (p : ℤ) ^ m
         else (p : ℤ) ^ (m - k) * chi p ^ k - (p : ℤ) ^ (m - k + 1) * chi p ^ (k - 1)) =
      chi p ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.succ_ne_zero, ite_false, Nat.sub_self, pow_zero, one_mul, zero_add, pow_one,
        Nat.add_sub_cancel]
      have hprev : ∑ k ∈ Finset.range (m + 1),
          (if k = 0 then (p : ℤ) ^ (m + 1)
           else (p : ℤ) ^ (m + 1 - k) * chi p ^ k - (p : ℤ) ^ (m + 1 - k + 1) * chi p ^ (k - 1)) =
          (p : ℤ) * ∑ k ∈ Finset.range (m + 1),
            (if k = 0 then (p : ℤ) ^ m
             else (p : ℤ) ^ (m - k) * chi p ^ k - (p : ℤ) ^ (m - k + 1) * chi p ^ (k - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        cases k with
        | zero => simp [pow_succ]; ring
        | succ j =>
          simp only [Nat.succ_ne_zero, ite_false]
          have h1 : m + 1 - (j + 1) = (m - (j + 1)) + 1 := by omega
          rw [h1, pow_succ (p : ℤ) (m - (j + 1)), pow_succ (p : ℤ) (m - (j + 1) + 1)]
          ring
      rw [hprev, ih]
      ring
  rw [htele α]
  clear hterm
  -- Show chi p ^ α = chiFull (p ^ α)
  induction α with
  | zero => simp [chiFull]
  | succ m ih =>
    rw [pow_succ, pow_succ, chiFull_mul, ih, chiFull_prime p hp2]

-- Full Dirichlet convolution identity for all odd m ≥ 1 via strong induction on m
lemma conv_c_odd : ∀ m : ℕ, m % 2 = 1 →
    ∑ d ∈ m.divisors, ((m / d : ℕ) : ℤ) * c d = chiFull m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1; simp [c_one, chiFull]
    · have hm0 : m ≠ 0 := by omega
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      have hp2 : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | hodd
        · exfalso; rw [h2] at hpdvd; omega
        · exact hodd
      let α := m.factorization p
      let q := m / p ^ α
      have hαpos : 1 ≤ α := by
        have := Nat.Prime.factorization_pos_of_dvd hp hm0 hpdvd
        omega
      have hpow_dvd : p ^ α ∣ m := Nat.ordProj_dvd m p
      have hmq : m = p ^ α * q := (Nat.mul_div_cancel' hpow_dvd).symm
      have hcop : Nat.Coprime (p ^ α) q := by
        refine Nat.Coprime.pow_left α ?_
        rw [hp.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hp hm0
      have hqodd : q % 2 = 1 := by
        have h1 : (p ^ α * q) % 2 = 1 := by rwa [← hmq]
        have hpα1 : (p ^ α) % 2 = 1 := by rw [Nat.pow_mod, hp2, one_pow]; norm_num
        rw [Nat.mul_mod, hpα1, one_mul, Nat.mod_mod] at h1
        exact h1
      have hqlt : q < m := by
        have hpαgt : 1 < p ^ α := one_lt_pow₀ hp.one_lt (by omega)
        have hqpos : 0 < q := Nat.pos_of_ne_zero fun h => by
          rw [h, mul_zero] at hmq; exact hm0 hmq
        calc q = 1 * q := (one_mul q).symm
          _ < p ^ α * q := Nat.mul_lt_mul_of_pos_right hpαgt hqpos
          _ = m := hmq.symm
      have hq0 : q ≠ 0 := by omega
      have hpα0 : p ^ α ≠ 0 := pow_ne_zero α hp.ne_zero
      -- Use multiplicativity of divisor sum for coprime factors
      rw [hmq, Nat.Coprime.divisors_mul hcop, Finset.sum_map]
      have hsum_att : ∑ x ∈ ((p ^ α).divisors ×ˢ q.divisors).attach,
          ((p ^ α * q / (x.1.1 * x.1.2) : ℕ) : ℤ) * c (x.1.1 * x.1.2) =
          ∑ x ∈ (p ^ α).divisors ×ˢ q.divisors,
          ((p ^ α * q / (x.1 * x.2) : ℕ) : ℤ) * c (x.1 * x.2) :=
        Finset.sum_attach _ (fun x : ℕ × ℕ => ((p ^ α * q / (x.1 * x.2) : ℕ) : ℤ) * c (x.1 * x.2))
      change ∑ x ∈ ((p ^ α).divisors ×ˢ q.divisors).attach,
          ((p ^ α * q / (x.1.1 * x.1.2) : ℕ) : ℤ) * c (x.1.1 * x.1.2) = _
      rw [hsum_att]
      have hterm : ∀ a ∈ (p ^ α).divisors, ∀ b ∈ q.divisors,
          ((p ^ α * q / (a * b) : ℕ) : ℤ) * c (a * b) =
            (((p ^ α / a : ℕ) : ℤ) * c a) * (((q / b : ℕ) : ℤ) * c b) := by
        intro a ha b hb
        have ha_dvd : a ∣ p ^ α := Nat.dvd_of_mem_divisors ha
        have hb_dvd : b ∣ q := Nat.dvd_of_mem_divisors hb
        have ha0 : a ≠ 0 := (Nat.mem_divisors.mp ha).1 |> fun h => by
          intro h0; rw [h0, zero_dvd_iff] at h; exact hpα0 h
        have hb0 : b ≠ 0 := (Nat.mem_divisors.mp hb).1 |> fun h => by
          intro h0; rw [h0, zero_dvd_iff] at h; exact hq0 h
        have hcop_ab : Nat.Coprime a b := hcop.coprime_dvd_left ha_dvd |>.coprime_dvd_right hb_dvd
        have hdiv_eq : p ^ α * q / (a * b) = (p ^ α / a) * (q / b) := by
          rcases ha_dvd with ⟨a', ha'⟩
          rcases hb_dvd with ⟨b', hb'⟩
          rw [ha', hb']
          have h1 : a * a' * (b * b') = (a * b) * (a' * b') := by ring
          rw [h1, Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0)),
            Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0),
            Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hb0)]
        rw [hdiv_eq, Nat.cast_mul, c_mul_coprime ha0 hb0 hcop_ab]
        ring
      have hsum_eq : ∑ x ∈ (p ^ α).divisors ×ˢ q.divisors,
          ((p ^ α * q / (x.1 * x.2) : ℕ) : ℤ) * c (x.1 * x.2) =
          (∑ a ∈ (p ^ α).divisors, ((p ^ α / a : ℕ) : ℤ) * c a) *
          (∑ b ∈ q.divisors, ((q / b : ℕ) : ℤ) * c b) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b hb => hterm a ha b hb
      rw [hsum_eq, conv_c_prime_pow p α hp hp2, ih q hqlt hqodd, chiFull_mul]

-- Bound (c m)^2 ≤ m^3 for all m : ℕ (gives absolute summability for all s ≥ 0!)
lemma c_sq_le_cube (m : ℕ) : (c m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
  by_cases hm0 : m = 0
  · subst hm0; simp [c]
  by_cases hodd : m % 2 = 0
  · simp only [c, hodd, ite_true, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]; positivity
  · have hprod_sq : ((c m : ℤ) ^ 2 : ℤ) ≤ (m : ℤ) ^ 3 := by
      unfold c
      simp only [hodd, ite_false]
      rw [Finsupp.prod, ← Finset.prod_pow]
      have hfac_eq : m = m.factorization.prod (fun p α => p ^ α) :=
        (Nat.factorization_prod_pow_eq_self hm0).symm
      conv_rhs => rw [hfac_eq]
      rw [Finsupp.prod, Nat.cast_prod, ← Finset.prod_pow]
      refine Finset.prod_le_prod (fun p _ => sq_nonneg _) fun p hp => ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
      have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
      have hp2 : p % 2 = 1 := by
        rcases hp_prime.eq_two_or_odd with h2 | ho
        · exfalso; rw [h2] at hpdvd; omega
        · exact ho
      have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
      have hα1 : 1 ≤ m.factorization p := by
        have := Finsupp.mem_support_iff.mp hp; omega
      have h4 := four_mul_round_odd p hp2
      have hchi_sq : (chi p ^ (m.factorization p + 1)) ^ 2 = 1 := by
        have h1 : chi p ^ 2 = 1 := by unfold chi; split_ifs <;> norm_num
        rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]
      have hlhs : (-4 * round ((p : ℚ) / 4) * chi p ^ (m.factorization p + 1)) ^ 2 =
          ((p : ℤ) - chi p) ^ 2 := by
        calc (-4 * round ((p : ℚ) / 4) * chi p ^ (m.factorization p + 1)) ^ 2
            = (4 * round ((p : ℚ) / 4)) ^ 2 * (chi p ^ (m.factorization p + 1)) ^ 2 := by ring
          _ = ((p : ℤ) - chi p) ^ 2 * 1 := by rw [h4, hchi_sq]
          _ = ((p : ℤ) - chi p) ^ 2 := mul_one _
      rw [hlhs]
      have hle_p3 : ((p : ℤ) - chi p) ^ 2 ≤ (p : ℤ) ^ 3 := by
        have hchi_bd : -1 ≤ chi p ∧ chi p ≤ 1 := by unfold chi; split_ifs <;> norm_num
        have hp3z : (3 : ℤ) ≤ p := by exact_mod_cast hp3
        have hp2z : 3 * (p : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
        have hp3z2 : 3 * (p : ℤ) ^ 2 ≤ (p : ℤ) ^ 3 := by nlinarith
        nlinarith
      have hp_le_pow : (p : ℤ) ≤ ((p ^ m.factorization p : ℕ) : ℤ) := by
        have : p ≤ p ^ m.factorization p := Nat.le_self_pow (by omega) p
        exact_mod_cast this
      calc ((p : ℤ) - chi p) ^ 2 ≤ (p : ℤ) ^ 3 := hle_p3
        _ ≤ ((p ^ m.factorization p : ℕ) : ℤ) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hp_le_pow 3
    exact_mod_cast hprod_sq

lemma summable_c_series (s : ℕ) :
    Summable (fun j : ℕ =>
      (-1 : ℝ) ^ (j * s) * (c (2 * j + 1) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ (s + 3)) := by
  have hr : Summable (fun n : ℕ => ((n : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hdom : Summable (fun j : ℕ => ((2 * j + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    hr.comp_injective (fun a b h => by omega)
  refine Summable.of_norm_bounded hdom fun j => ?_
  set m : ℝ := ((2 * j + 1 : ℕ) : ℝ)
  have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast (show 1 ≤ 2 * j + 1 by omega)
  have hmpos : 0 < m := by linarith
  have hm_pow_nonneg : 0 ≤ m ^ (s + 3) := pow_nonneg hmpos.le _
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hm_pow_nonneg]
  have hc_le : |(c (2 * j + 1) : ℝ)| ≤ m ^ (3 / 2 : ℝ) := by
    have hsq := c_sq_le_cube (2 * j + 1)
    have h1 : |(c (2 * j + 1) : ℝ)| ^ 2 ≤ (m ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [sq_abs, ← Real.rpow_natCast (m ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hmpos.le]
      norm_num
      simpa [m] using hsq
    nlinarith [abs_nonneg (c (2 * j + 1) : ℝ), Real.rpow_nonneg hmpos.le (3 / 2 : ℝ)]
  have hpow_ge : m ^ (3 : ℕ) ≤ m ^ (s + 3) :=
    pow_le_pow_right₀ hm1 (by omega)
  calc |(c (2 * j + 1) : ℝ)| / m ^ (s + 3)
      ≤ m ^ (3 / 2 : ℝ) / m ^ 3 := by
        exact div_le_div₀ (Real.rpow_nonneg hmpos.le _) hc_le (pow_pos hmpos 3) hpow_ge
    _ = m ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast m 3, ← Real.rpow_sub hmpos]
        norm_num

-- Main Dirichlet product identity: Lval (s + 1) * S_c(s) = Lval (s + 2)
lemma Lval_mul_c_series (s : ℕ) :
    Lval (s + 1) *
      (∑' j : ℕ, (-1 : ℝ) ^ (j * s) * (c (2 * j + 1) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ (s + 3)) =
    Lval (s + 2) := by
  -- Express both tsums over all ℕ (with 0 on even numbers) and apply Cauchy/Dirichlet product!
  let f : ℕ → ℝ := fun n =>
    if n % 2 = 0 then 0 else ((chiFull n : ℝ) ^ s) / (n : ℝ) ^ (s + 2)
  let g : ℕ → ℝ := fun n =>
    if n % 2 = 0 then 0 else ((chiFull n : ℝ) ^ s) * (c n : ℝ) / (n : ℝ) ^ (s + 3)
  let h : ℕ → ℝ := fun n =>
    if n % 2 = 0 then 0 else ((chiFull n : ℝ) ^ (s + 1)) / (n : ℝ) ^ (s + 3)
  have hf_sum : Summable f := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (s + 2)) := by
      simpa [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < s + 2)
    refine Summable.of_norm_bounded h1 fun n => ?_
    dsimp only [f]
    split_ifs
    · simp
    · have hnn : 0 ≤ (n : ℝ) ^ (s + 2) := pow_nonneg (Nat.cast_nonneg n) _
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hnn]
      have hchi : |(chiFull n : ℝ)| ≤ 1 := by
        unfold chiFull; split_ifs <;> norm_num
      exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hchi) hnn
  have hg_sum : Summable g := by
    have hr : Summable (fun n : ℕ => ((n : ℝ) ^ (-(3 / 2 : ℝ)))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    refine Summable.of_norm_bounded hr fun n => ?_
    dsimp only [g]
    split_ifs with hev
    · simp; exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    · have hn1 : 1 ≤ n := by omega
      have hnpos : (0 : ℝ) < n := by positivity
      have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hnn : 0 ≤ (n : ℝ) ^ (s + 3) := pow_nonneg hnpos.le _
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg hnn]
      have hchi : |(chiFull n : ℝ)| ≤ 1 := by unfold chiFull; split_ifs <;> norm_num
      have hc_le : |(c n : ℝ)| ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
        have hsq := c_sq_le_cube n
        have h1 : |(c n : ℝ)| ^ 2 ≤ ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
          rw [sq_abs, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hnpos.le]
          norm_num; exact hsq
        nlinarith [abs_nonneg (c n : ℝ), Real.rpow_nonneg hnpos.le (3 / 2 : ℝ)]
      have hnum : |(chiFull n : ℝ)| ^ s * |(c n : ℝ)| ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
        calc |(chiFull n : ℝ)| ^ s * |(c n : ℝ)|
            ≤ 1 * (n : ℝ) ^ (3 / 2 : ℝ) :=
              mul_le_mul (pow_le_one₀ (abs_nonneg _) hchi) hc_le (abs_nonneg _) (by norm_num)
          _ = (n : ℝ) ^ (3 / 2 : ℝ) := one_mul _
      have hpow_ge : (n : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) ^ (s + 3) := pow_le_pow_right₀ hn1r (by omega)
      calc |(chiFull n : ℝ)| ^ s * |(c n : ℝ)| / (n : ℝ) ^ (s + 3)
          ≤ (n : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) ^ 3 :=
            div_le_div₀ (Real.rpow_nonneg hnpos.le _) hnum (pow_pos hnpos 3) hpow_ge
        _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_sub hnpos]; norm_num
  have htsum_odd : ∀ F : ℕ → ℝ, Summable F → (∀ m : ℕ, F (2 * m) = 0) →
      ∑' n : ℕ, F n = ∑' j : ℕ, F (2 * j + 1) := by
    intro F hF h0
    rw [← tsum_even_add_odd (hF.comp_injective (fun a b h => by omega))
      (hF.comp_injective (fun a b h => by omega))]
    simp [h0]
  have hf_eq : ∑' n : ℕ, f n = Lval (s + 1) := by
    rw [htsum_odd f hf_sum (fun m => by simp [f])]
    unfold Lval
    congr 1; ext j
    have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
    simp only [f, hodd, ite_false, chiFull_odd_eq, Int.cast_pow, Int.cast_neg, Int.cast_one,
      ← pow_mul, Nat.add_sub_cancel]
  have hg_eq : ∑' n : ℕ, g n =
      ∑' j : ℕ, (-1 : ℝ) ^ (j * s) * (c (2 * j + 1) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ (s + 3) := by
    rw [htsum_odd g hg_sum (fun m => by simp [g])]
    congr 1; ext j
    have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
    simp only [g, hodd, ite_false, chiFull_odd_eq, Int.cast_pow, Int.cast_neg, Int.cast_one,
      ← pow_mul]
  have hh_sum : Summable h := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (s + 3)) := by
      simpa [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < s + 3)
    refine Summable.of_norm_bounded h1 fun n => ?_
    dsimp only [h]
    split_ifs
    · simp
    · have hnn : 0 ≤ (n : ℝ) ^ (s + 3) := pow_nonneg (Nat.cast_nonneg n) _
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hnn]
      have hchi : |(chiFull n : ℝ)| ≤ 1 := by unfold chiFull; split_ifs <;> norm_num
      exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hchi) hnn
  have hh_eq : ∑' n : ℕ, h n = Lval (s + 2) := by
    rw [htsum_odd h hh_sum (fun m => by simp [h])]
    unfold Lval
    congr 1; ext j
    have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
    simp only [h, hodd, ite_false, chiFull_odd_eq, Int.cast_pow, Int.cast_neg, Int.cast_one,
      ← pow_mul]
    congr 2 <;> omega
  rw [← hf_eq, ← hg_eq, ← hh_eq]
  -- Now prove (∑' a, f a) * (∑' b, g b) = ∑' n, h n via tsum_prod' + divisor grouping!
  have hprod_sum : Summable (fun p : ℕ × ℕ => f p.1 * g p.2) :=
    summable_mul_of_summable_norm hf_sum.norm hg_sum.norm
  have hprod_eq : (∑' a : ℕ, f a) * (∑' b : ℕ, g b) = ∑' p : ℕ × ℕ, f p.1 * g p.2 := by
    calc (∑' a : ℕ, f a) * (∑' b : ℕ, g b)
        = ∑' a : ℕ, f a * (∑' b : ℕ, g b) := tsum_mul_right.symm
      _ = ∑' a : ℕ, ∑' b : ℕ, f a * g b := tsum_congr fun a => tsum_mul_left.symm
      _ = ∑' p : ℕ × ℕ, f p.1 * g p.2 :=
          (Summable.tsum_prod' hprod_sum fun a => hg_sum.mul_left (f a)).symm
  rw [hprod_eq]
  -- Group (a, b) by n = a * b using Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 * p.2)
  -- Since f 0 = 0 and g 0 = 0, terms with a * b = 0 are 0; for n ≥ 1, fiber is n.divisors!
  have hfiber : ∀ n : ℕ,
      ∑' (p : {p : ℕ × ℕ // p.1 * p.2 = n}), f p.1.1 * g p.1.2 = h n := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have hzero : ∀ p : {p : ℕ × ℕ // p.1 * p.2 = 0}, f p.1.1 * g p.1.2 = 0 := by
        rintro ⟨⟨a, b⟩, hab⟩
        rcases mul_eq_zero.mp hab with rfl | rfl <;> simp [f, g]
      simp [hzero, h]
    · -- Fiber is finite and bijects with n.divisors via d ↦ (n / d, d)
      let emb : n.divisors ≃ {p : ℕ × ℕ // p.1 * p.2 = n} :=
        { toFun := fun ⟨d, hd⟩ => ⟨(n / d, d), Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)⟩
          invFun := fun ⟨⟨a, b⟩, hab⟩ => ⟨b, Nat.mem_divisors.mpr ⟨⟨a, by linarith⟩, hn0⟩⟩
          left_inv := fun ⟨d, _⟩ => rfl
          right_inv := fun ⟨⟨a, b⟩, hab⟩ => by
            apply Subtype.ext; apply Prod.ext
            · dsimp
              have hb0 : 0 < b := Nat.pos_of_ne_zero fun hb => hn0 (by rw [← hab, hb, mul_zero])
              rw [← hab, Nat.mul_div_cancel a hb0]
            · rfl }
      rw [← Equiv.tsum_eq emb, tsum_fintype, Finset.univ_eq_attach]
      have hsum_div : ∑ x ∈ n.divisors.attach, f (emb x).1.1 * g (emb x).1.2 =
          ∑ d ∈ n.divisors, f (n / d) * g d := by
        simpa [emb] using Finset.sum_attach n.divisors (fun d => f (n / d) * g d)
      rw [hsum_div]
      by_cases hneven : n % 2 = 0
      · simp only [h, hneven, ite_true]
        apply Finset.sum_eq_zero
        intro d hd
        have hdm : n / d * d = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
        by_cases hd2 : d % 2 = 0
        · simp [g, hd2]
        · have hq2 : (n / d) % 2 = 0 := by
            have h1 : (n / d * d) % 2 = 0 := by rwa [hdm]
            have hd1 : d % 2 = 1 := by omega
            rw [Nat.mul_mod, hd1, mul_one, Nat.mod_mod] at h1
            exact h1
          simp [f, hq2]
      · have hnodd : n % 2 = 1 := by omega
        simp only [h, hneven, ite_false]
        have hterm_odd : ∀ d ∈ n.divisors,
            f (n / d) * g d =
              ((chiFull n : ℝ) ^ s / (n : ℝ) ^ (s + 3)) * (((n / d : ℕ) : ℝ) * (c d : ℝ)) := by
          intro d hd
          have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
          have hdm : n / d * d = n := Nat.div_mul_cancel hdvd
          have hd2 : d % 2 ≠ 0 := by
            intro h0; have : (n / d * d) % 2 = 0 := by rw [Nat.mul_mod, h0]; norm_num
            rw [hdm] at this; exact hneven this
          have hq2 : (n / d) % 2 ≠ 0 := by
            intro h0; have : (n / d * d) % 2 = 0 := by rw [Nat.mul_mod, h0]; norm_num
            rw [hdm] at this; exact hneven this
          simp only [f, g, hd2, hq2, ite_false]
          have hchi_mul : (chiFull (n / d) : ℝ) * (chiFull d : ℝ) = (chiFull n : ℝ) := by
            have := chiFull_mul (n / d) d
            rw [hdm] at this
            exact_mod_cast this.symm
          have hmul_r : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by exact_mod_cast hdm
          have hdpos : (0 : ℝ) < d := by
            have : 0 < d := Nat.pos_of_ne_zero fun h0 => hd2 (by simp [h0])
            exact_mod_cast this
          have hqpos : (0 : ℝ) < (n / d : ℕ) := by
            have : 0 < n / d := Nat.pos_of_ne_zero fun h0 => hq2 (by simp [h0])
            exact_mod_cast this
          have hnpos : (0 : ℝ) < n := by positivity
          calc ((chiFull (n / d) : ℝ) ^ s / ((n / d : ℕ) : ℝ) ^ (s + 2)) *
                ((chiFull d : ℝ) ^ s * (c d : ℝ) / (d : ℝ) ^ (s + 3))
              = (((chiFull (n / d) : ℝ) * (chiFull d : ℝ)) ^ s * ((n / d : ℕ) : ℝ) * (c d : ℝ)) /
                  ((((n / d : ℕ) : ℝ) * (d : ℝ)) ^ (s + 3)) := by
                rw [mul_pow, mul_pow, pow_succ ((n / d : ℕ) : ℝ) (s + 2)]
                field_simp [hdpos.ne', hqpos.ne']
            _ = (chiFull n : ℝ) ^ s / (n : ℝ) ^ (s + 3) * (((n / d : ℕ) : ℝ) * (c d : ℝ)) := by
                rw [hchi_mul, hmul_r]; ring
        rw [Finset.sum_congr rfl hterm_odd, ← Finset.mul_sum]
        have hconv : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℝ) * (c d : ℝ) = (chiFull n : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) (conv_c_odd n hnodd)
          simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using this
        rw [hconv, pow_succ]
        ring
  rw [← (Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 * p.2)).tsum_eq]
  have hsig_sum : Summable (fun c : (y : ℕ) × {x : ℕ × ℕ // x.1 * x.2 = y} => f c.2.1.1 * g c.2.1.2) :=
    hprod_sum.comp_injective (Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 * p.2)).injective
  have hsig : ∑' (c : (y : ℕ) × {x : ℕ × ℕ // x.1 * x.2 = y}), f c.2.1.1 * g c.2.1.2 =
      ∑' (n : ℕ), ∑' (p : {x : ℕ × ℕ // x.1 * x.2 = n}), f p.1.1 * g p.1.2 :=
    Summable.tsum_sigma' (fun n => hsig_sum.comp_injective (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)) hsig_sum
  exact hsig.trans (tsum_congr hfiber)

end MO452239Proof

theorem OMA.solution : type_of% @OMA.S_mo_452239.main := by
  constructor
  · -- Part (a): a s → 2 / π
    have heq : (fun s : ℕ => (OMA.S_mo_452239.a s : ℝ)) =
        fun s : ℕ => (2 / Real.pi) * (MO452239Proof.Lval (s + 2) / MO452239Proof.Lval (s + 1)) :=
      funext MO452239Proof.a_eq_ratio_Lval
    rw [heq]
    have h1 : Filter.Tendsto (fun s : ℕ => MO452239Proof.Lval (s + 1)) Filter.atTop (nhds 1) :=
      MO452239Proof.tendsto_Lval
    have h2 : Filter.Tendsto (fun s : ℕ => MO452239Proof.Lval (s + 2)) Filter.atTop (nhds 1) :=
      MO452239Proof.tendsto_Lval.comp (Filter.tendsto_add_atTop_nat 1)
    have hdiv : Filter.Tendsto (fun s : ℕ => MO452239Proof.Lval (s + 2) / MO452239Proof.Lval (s + 1))
        Filter.atTop (nhds (1 / 1)) := h2.div h1 one_ne_zero
    simpa using hdiv.const_mul (2 / Real.pi)
  · -- Part (b): exact Dirichlet series for every s
    intro s
    rw [MO452239Proof.a_eq_ratio_Lval s, ← MO452239Proof.Lval_mul_c_series s]
    have hL : MO452239Proof.Lval (s + 1) ≠ 0 := (MO452239Proof.Lval_pos (s + 1) (by omega)).ne'
    rw [mul_div_cancel_left₀ _ hL]
