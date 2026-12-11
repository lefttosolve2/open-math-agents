import OMAStatements.S_mo_260441

namespace OMA.S_mo_260441_Proof

open OMA.S_mo_260441

/-!
# Proof of mo-260441: Action of the Weight Stabilizer on $\mathrm{GL}_n$-Weight Spaces

We prove all seven parts of `OMA.S_mo_260441.main` with zero extra imports beyond
`OMAStatements.S_mo_260441`.
-/

-- ============================================================================
-- Section 0: Basic algebraic lemmas for `spechtAct` and `tensorSdAct`
-- ============================================================================

private lemma spechtAct_one (K : Type*) [CommRing K] {d : ℕ} (lam : Partition d)
    (x : SpechtModule K lam) : spechtAct K lam 1 x = x := by
  apply Subtype.ext
  funext ρ
  simp [spechtAct, leftRegAct]

private lemma spechtAct_mul (K : Type*) [CommRing K] {d : ℕ} (lam : Partition d)
    (π1 π2 : Equiv.Perm (Fin d)) (x : SpechtModule K lam) :
    spechtAct K lam (π1 * π2) x = spechtAct K lam π1 (spechtAct K lam π2 x) := by
  apply Subtype.ext
  funext ρ
  simp [spechtAct, leftRegAct, mul_assoc]

private lemma spechtAct_add (K : Type*) [CommRing K] {d : ℕ} (lam : Partition d)
    (π : Equiv.Perm (Fin d)) (x y : SpechtModule K lam) :
    spechtAct K lam π (x + y) = spechtAct K lam π x + spechtAct K lam π y :=
  Subtype.ext rfl

private lemma spechtAct_smul (K : Type*) [CommRing K] {d : ℕ} (lam : Partition d)
    (π : Equiv.Perm (Fin d)) (c : K) (x : SpechtModule K lam) :
    spechtAct K lam π (c • x) = c • spechtAct K lam π x :=
  Subtype.ext rfl

private lemma wordContent_pos_of_eq {d n : ℕ} (w : Fin d → Fin n) (t : Fin d) :
    0 < wordContent w (w t) := by
  unfold wordContent
  exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩

-- ============================================================================
-- Section 1: Decomposition `W_μ ≃* ∀ k, Perm {i : Fin n // μ i = k}`
-- ============================================================================

def weightStabEquiv {n : ℕ} (μ : Fin n → ℕ) :
    WeightStab μ ≃* ∀ k : ℕ, Equiv.Perm {i : Fin n // μ i = k} where
  toFun σ k :=
    { toFun := fun x => ⟨σ.1 x.1, by rw [σ.2, x.2]⟩
      invFun := fun x => ⟨(σ.1 : Equiv.Perm (Fin n))⁻¹ x.1, by
        have h := σ.2 ((σ.1 : Equiv.Perm (Fin n))⁻¹ x.1)
        simpa [x.2] using h.symm⟩
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp }
  invFun f :=
    ⟨{ toFun := fun i => (f (μ i) ⟨i, rfl⟩).1
       invFun := fun i => ((f (μ i))⁻¹ ⟨i, rfl⟩).1
       left_inv := fun i => by
         have hμ : μ (f (μ i) ⟨i, rfl⟩).1 = μ i := (f (μ i) ⟨i, rfl⟩).2
         have hsub : (⟨(f (μ i) ⟨i, rfl⟩).1, hμ⟩ : {j : Fin n // μ j = μ i}) = f (μ i) ⟨i, rfl⟩ :=
           Subtype.ext rfl
         have hfun : ∀ k (hk : k = μ i),
             ((f k)⁻¹ ⟨(f (μ i) ⟨i, rfl⟩).1, hk.symm ▸ hμ⟩).1 = i := by
           rintro _ rfl
           change ((f (μ i))⁻¹ (f (μ i) ⟨i, rfl⟩)).1 = i
           simp
         exact hfun (μ (f (μ i) ⟨i, rfl⟩).1) hμ
       right_inv := fun i => by
         have hμ : μ ((f (μ i))⁻¹ ⟨i, rfl⟩).1 = μ i := ((f (μ i))⁻¹ ⟨i, rfl⟩).2
         have hfun : ∀ k (hk : k = μ i),
             (f k ⟨((f (μ i))⁻¹ ⟨i, rfl⟩).1, hk.symm ▸ hμ⟩).1 = i := by
           rintro _ rfl
           change (f (μ i) ((f (μ i))⁻¹ ⟨i, rfl⟩)).1 = i
           simp
         exact hfun (μ ((f (μ i))⁻¹ ⟨i, rfl⟩).1) hμ },
     fun i => (f (μ i) ⟨i, rfl⟩).2⟩
  left_inv σ := by
    ext i
    rfl
  right_inv f := by
    funext k
    ext x
    cases x with
    | mk i hi =>
      subst hi
      rfl
  map_mul' σ1 σ2 := by
    funext k
    ext x
    rfl

-- ============================================================================
-- Section 2: Triviality of `ZeroPartStab μ` on `WeightSpace K lam μ`
-- ============================================================================

lemma zeroPartStab_trivial (K : Type*) [CommRing K] {d n : ℕ}
    (lam : Partition d) (μ : Fin n → ℕ)
    (σ : ZeroPartStab μ) (φ : WeightSpace K lam μ) :
    weightSpaceAct K σ.1 φ = φ := by
  apply Subtype.ext
  ext x w
  change φ.1 x ⟨fun t => (σ.1.1 : Equiv.Perm (Fin n))⁻¹ (w.1 t), _⟩ = φ.1 x w
  refine congrArg (φ.1 x) (Subtype.ext (funext fun t => ?_))
  have hpos : 0 < μ (w.1 t) := by
    rw [← congrFun w.2 (w.1 t)]
    exact wordContent_pos_of_eq w.1 t
  have hfix : σ.1.1 (w.1 t) = w.1 t := σ.2 (w.1 t) (Nat.ne_of_gt hpos)
  exact (Equiv.Perm.inv_eq_iff_eq).2 hfix.symm

-- ============================================================================
-- Section 3: Stabilization in `n` under `padZero μ m`
-- ============================================================================

private def padWordEquiv {d n : ℕ} (μ : Fin n → ℕ) (m : ℕ) :
    WeightWord (d := d) μ ≃ WeightWord (d := d) (padZero μ m) where
  toFun w :=
    ⟨fun t => ⟨(w.1 t).val, Nat.lt_of_lt_of_le (w.1 t).isLt (Nat.le_add_right n m)⟩, by
      funext i
      by_cases h : i.val < n
      · simp only [padZero, h, ↓reduceDIte]
        rw [← congrFun w.2 ⟨i.val, h⟩]
        unfold wordContent
        congr 1
        ext t
        simp [Fin.ext_iff]
      · simp only [padZero, h, ↓reduceDIte]
        unfold wordContent
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ heq
        have hlt : (w.1 t).val < n := (w.1 t).isLt
        have hval : (w.1 t).val = i.val := congrArg Fin.val heq
        exact h (hval ▸ hlt)⟩
  invFun w' :=
    ⟨fun t => ⟨(w'.1 t).val, by
        by_contra h
        have hpos : 0 < wordContent w'.1 (w'.1 t) := wordContent_pos_of_eq w'.1 t
        rw [congrFun w'.2 (w'.1 t)] at hpos
        simp [padZero, h] at hpos⟩, by
      funext i
      have hlt : i.val < n := i.isLt
      have hpad := congrFun w'.2 ⟨i.val, Nat.lt_of_lt_of_le hlt (Nat.le_add_right n m)⟩
      simp only [padZero, hlt, ↓reduceDIte] at hpad
      rw [← hpad]
      unfold wordContent
      congr 1
      ext t
      simp [Fin.ext_iff]⟩
  left_inv w := by
    apply Subtype.ext
    funext t
    exact Fin.ext rfl
  right_inv w' := by
    apply Subtype.ext
    funext t
    exact Fin.ext rfl

noncomputable def stabilizationEquiv (K : Type*) [CommRing K] {d n : ℕ}
    (lam : Partition d) (μ : Fin n → ℕ) (m : ℕ) :
    EquivLinearEquiv (K := K)
      (weightSpacePosAct K (lam := lam) (μ := μ))
      (fun σ : PosPartStab μ => weightSpacePosAct K (lam := lam) (padPosStab μ m σ)) where
  toLinearEquiv :=
    { toFun := fun φ =>
        ⟨{ toFun := fun x w' => φ.1 x ((padWordEquiv μ m).symm w')
           map_add' := fun x y => by funext w'; simp
           map_smul' := fun c x => by funext w'; simp },
         fun τ x => by
           funext w'
           change φ.1 (spechtAct K lam τ x) ((padWordEquiv μ m).symm w') =
             φ.1 x ((padWordEquiv μ m).symm ⟨w'.1 ∘ τ, _⟩)
           rw [φ.2 τ x]
           exact congrArg (φ.1 x) (Subtype.ext (funext fun _ => Fin.ext rfl))⟩
      invFun := fun ψ =>
        ⟨{ toFun := fun x w => ψ.1 x (padWordEquiv μ m w)
           map_add' := fun x y => by funext w; simp
           map_smul' := fun c x => by funext w; simp },
         fun τ x => by
           funext w
           change ψ.1 (spechtAct K lam τ x) (padWordEquiv μ m w) =
             ψ.1 x (padWordEquiv μ m ⟨w.1 ∘ τ, _⟩)
           rw [ψ.2 τ x]
           exact congrArg (ψ.1 x) (Subtype.ext (funext fun _ => Fin.ext rfl))⟩
      map_add' := fun φ1 φ2 => by apply Subtype.ext; ext x w'; rfl
      map_smul' := fun c φ => by apply Subtype.ext; ext x w'; rfl
      left_inv := fun φ => by
        apply Subtype.ext
        ext x w
        change φ.1 x ((padWordEquiv μ m).symm (padWordEquiv μ m w)) = φ.1 x w
        rw [Equiv.symm_apply_apply]
      right_inv := fun ψ => by
        apply Subtype.ext
        ext x w'
        change ψ.1 x (padWordEquiv μ m ((padWordEquiv μ m).symm w')) = ψ.1 x w'
        rw [Equiv.apply_symm_apply] }
  map_act := fun σ φ => by
    apply Subtype.ext
    ext x w'
    change φ.1 x ⟨fun t => (σ.1.1 : Equiv.Perm (Fin n))⁻¹ (((padWordEquiv μ m).symm w').1 t), _⟩ =
      φ.1 x ((padWordEquiv μ m).symm ⟨fun t => ((padPosStab μ m σ).1.1 : Equiv.Perm (Fin (n + m)))⁻¹ (w'.1 t), _⟩)
    refine congrArg (φ.1 x) (Subtype.ext (funext fun t => ?_))
    have htlt : (w'.1 t).val < n := ((padWordEquiv μ m).symm w').1 t |>.isLt
    change (σ.1.1 : Equiv.Perm (Fin n))⁻¹ ⟨(w'.1 t).val, htlt⟩ =
      ⟨(((padPosStab μ m σ).1.1 : Equiv.Perm (Fin (n + m)))⁻¹ (w'.1 t)).val, _⟩
    apply Fin.ext
    change ((σ.1.1 : Equiv.Perm (Fin n))⁻¹ ⟨(w'.1 t).val, htlt⟩).val =
      (((padPosStab μ m σ).1.1 : Equiv.Perm (Fin (n + m)))⁻¹ (w'.1 t)).val
    simp [padPosStab, htlt]

-- ============================================================================
-- Section 4: Canonical Word Properties & Transitivity of `S_d` on `WeightWord μ`
-- ============================================================================

private lemma prefixSum_zero {n : ℕ} (μ : Fin n → ℕ) : prefixSum μ 0 = 0 := by
  unfold prefixSum
  have : (Finset.univ.filter fun j : Fin n => j.val < 0) = ∅ := by
    ext j; simp
  rw [this, Finset.sum_empty]

private lemma prefixSum_succ {n : ℕ} (μ : Fin n → ℕ) (i : Fin n) :
    prefixSum μ (i.val + 1) = prefixSum μ i.val + μ i := by
  unfold prefixSum
  have hdisj : i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
    simp
  have heq : (Finset.univ.filter fun j : Fin n => j.val < i.val + 1) =
      insert i (Finset.univ.filter fun j : Fin n => j.val < i.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [heq, Finset.sum_insert hdisj, add_comm]

private lemma prefixSum_mono {n : ℕ} (μ : Fin n → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefixSum μ a ≤ prefixSum μ b := by
  unfold prefixSum
  have hsub : (Finset.univ.filter fun j : Fin n => j.val < a) ⊆
      (Finset.univ.filter fun j : Fin n => j.val < b) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  rw [← Finset.sum_sdiff hsub]
  exact Nat.le_add_left _ _

private lemma prefixSum_full {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    prefixSum μ n = d := by
  unfold prefixSum
  have : (Finset.univ.filter fun j : Fin n => j.val < n) = Finset.univ := by
    ext j; simp
  rw [this, hμ]

private lemma canonWordFun_eq_iff {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (t : Fin d) (i : Fin n) :
    canonWordFun μ hμ t = i ↔ prefixSum μ i.val ≤ t.val ∧ t.val < prefixSum μ (i.val + 1) := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => prefixSum μ (j.val + 1) ≤ t.val
  have hS_down : ∀ a b : Fin n, a.val ≤ b.val → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact le_trans (prefixSum_mono μ (Nat.add_le_add_right hab 1)) hb
  have hS_eq : S = Finset.univ.filter fun j : Fin n => j.val < S.card := by
    have hcard_lt : S.card < n := (canonWordFun μ hμ t).isLt
    have hnotmem : (⟨S.card, hcard_lt⟩ : Fin n) ∉ S := by
      intro hmem
      have hsub : (Finset.univ.filter fun j : Fin n => j.val ≤ S.card) ⊆ S := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hS_down j ⟨S.card, hcard_lt⟩ hj hmem
      have hcard_le := Finset.card_le_card hsub
      have hcard_lhs : (Finset.univ.filter fun j : Fin n => j.val ≤ S.card).card = S.card + 1 := by
        rw [← Finset.card_range (S.card + 1)]
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        · intro j1 _ j2 _ h
          exact Fin.ext h
        · intro a ha
          have halt : a < S.card + 1 := Finset.mem_range.mp ha
          exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
      omega
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      by_contra hge
      have : S.card ≤ j.val := Nat.le_of_not_lt hge
      exact hnotmem (hS_down ⟨S.card, hcard_lt⟩ j this hj)
    · intro hj
      by_contra hjn
      have hsub : S ⊆ Finset.univ.filter fun a : Fin n => a.val < j.val := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hage
        exact hjn (hS_down j a (Nat.le_of_not_lt hage) ha)
      have hle := Finset.card_le_card hsub
      have hcard_rhs : (Finset.univ.filter fun a : Fin n => a.val < j.val).card = j.val := by
        have : (Finset.univ.filter fun a : Fin n => a.val < j.val) =
            (Finset.range j.val).attach.map
              ⟨fun x => ⟨x.1, by
                  have hx := Finset.mem_range.mp x.2
                  exact lt_trans hx j.isLt⟩,
               fun x y h => Subtype.ext (congrArg Fin.val h)⟩ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_range]
          constructor
          · intro ha; exact ⟨a.val, ha, Fin.ext rfl⟩
          · rintro ⟨b, hb, rfl⟩; exact hb
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      omega
  have hval : (canonWordFun μ hμ t).val = S.card := rfl
  constructor
  · intro heq
    have hcard : S.card = i.val := by rw [← hval, heq]
    have hnot : i ∉ S := by
      rw [hS_eq]; simp [hcard]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    refine ⟨?_, hnot⟩
    cases hi : i.val with
    | zero => rw [prefixSum_zero]; exact Nat.zero_le _
    | succ k =>
      have hprev : (⟨k, by omega⟩ : Fin n) ∈ S := by
        rw [hS_eq]; simp [hcard, hi]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hprev
      exact hprev
  · rintro ⟨hle, hlt⟩
    apply Fin.ext
    rw [hval]
    have hnot : i ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact hlt
    have hcard_le : S.card ≤ i.val := by
      by_contra hgt
      have : i ∈ S := by rw [hS_eq]; simp; omega
      exact hnot this
    have hle_card : i.val ≤ S.card := by
      cases hi : i.val with
      | zero => exact Nat.zero_le _
      | succ k =>
        have hmem : (⟨k, by omega⟩ : Fin n) ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hi ▸ hle
        rw [hS_eq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        omega
    omega

private lemma canonWordFun_content {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    wordContent (canonWordFun μ hμ) = μ := by
  funext i
  unfold wordContent
  have hle_d : prefixSum μ (i.val + 1) ≤ d := by
    rw [← prefixSum_full μ hμ]
    exact prefixSum_mono μ i.isLt
  have hsucc := prefixSum_succ μ i
  have hbij : (Finset.univ.filter fun t : Fin d => canonWordFun μ hμ t = i).card =
      (Finset.range (μ i)).card := by
    refine Finset.card_bij
      (fun t _ => t.val - prefixSum μ i.val) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have ⟨h1, h2⟩ := (canonWordFun_eq_iff μ hμ t i).mp ht
      simp only [Finset.mem_range]
      omega
    · intro t1 ht1 t2 ht2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
      have ⟨h1, _⟩ := (canonWordFun_eq_iff μ hμ t1 i).mp ht1
      have ⟨h2, _⟩ := (canonWordFun_eq_iff μ hμ t2 i).mp ht2
      apply Fin.ext
      omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      refine ⟨⟨prefixSum μ i.val + r, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (canonWordFun_eq_iff μ hμ ⟨prefixSum μ i.val + r, by omega⟩ i).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
  rw [hbij, Finset.card_range]

private def canonWord {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    WeightWord (d := d) μ :=
  ⟨canonWordFun μ hμ, canonWordFun_content μ hμ⟩

private lemma exists_perm_eq_canon {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (w : WeightWord (d := d) μ) :
    ∃ τ : Equiv.Perm (Fin d), ∀ t : Fin d, canonWordFun μ hμ (τ t) = w.1 t := by
  have hfib : ∀ i : Fin n,
      Nonempty ({t : Fin d // w.1 t = i} ≃ {t : Fin d // canonWordFun μ hμ t = i}) := by
    intro i
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun t : Fin d => w.1 t = i).card = μ i := congrFun w.2 i
    have h2 : (Finset.univ.filter fun t : Fin d => canonWordFun μ hμ t = i).card = μ i :=
      congrFun (canonWordFun_content μ hμ) i
    rw [h1, h2]
  let e := fun i => Classical.choice (hfib i)
  refine ⟨{ toFun := fun t => (e (w.1 t) ⟨t, rfl⟩).1
            invFun := fun s => ((e (canonWordFun μ hμ s)).symm ⟨s, rfl⟩).1
            left_inv := fun t => by
              have hc : canonWordFun μ hμ (e (w.1 t) ⟨t, rfl⟩).1 = w.1 t := (e (w.1 t) ⟨t, rfl⟩).2
              have hfun : ∀ i (hi : i = w.1 t),
                  ((e i).symm ⟨(e (w.1 t) ⟨t, rfl⟩).1, hi.symm ▸ hc⟩).1 = t := by
                rintro _ rfl
                change ((e (w.1 t)).symm (e (w.1 t) ⟨t, rfl⟩)).1 = t
                simp
              exact hfun (canonWordFun μ hμ (e (w.1 t) ⟨t, rfl⟩).1) hc
            right_inv := fun s => by
              have hc : w.1 ((e (canonWordFun μ hμ s)).symm ⟨s, rfl⟩).1 = canonWordFun μ hμ s :=
                ((e (canonWordFun μ hμ s)).symm ⟨s, rfl⟩).2
              have hfun : ∀ i (hi : i = canonWordFun μ hμ s),
                  (e i ⟨((e (canonWordFun μ hμ s)).symm ⟨s, rfl⟩).1, hi.symm ▸ hc⟩).1 = s := by
                rintro _ rfl
                change (e (canonWordFun μ hμ s) ((e (canonWordFun μ hμ s)).symm ⟨s, rfl⟩)).1 = s
                simp
              exact hfun (w.1 ((e (canonWordFun μ hμ s)).symm ⟨s, rfl⟩).1) hc },
          fun t => (e (w.1 t) ⟨t, rfl⟩).2⟩

-- ============================================================================
-- Section 5: Split Wreath Exact Sequence `1 → S_μ → N_μ → W_μ^+ → 1`
-- ============================================================================

private lemma wreath_unique {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (τ : Equiv.Perm (Fin d)) (σ1 σ2 : PosPartStab μ)
    (h1 : ∀ t : Fin d, canonWordFun μ hμ (τ t) = σ1.1.1 (canonWordFun μ hμ t))
    (h2 : ∀ t : Fin d, canonWordFun μ hμ (τ t) = σ2.1.1 (canonWordFun μ hμ t)) :
    σ1 = σ2 := by
  ext i
  by_cases hi : μ i = 0
  · rw [σ1.2 i hi, σ2.2 i hi]
  · have hpos : 0 < wordContent (canonWordFun μ hμ) i := by
      rw [congrFun (canonWordFun_content μ hμ) i]
      exact Nat.pos_of_ne_zero hi
    rcases Finset.card_pos.mp hpos with ⟨t, ht⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have ha := h1 t
    have hb := h2 t
    rw [ht] at ha hb
    rw [← ha, hb]

noncomputable def wreathProj {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    WreathNormalizer μ hμ →* PosPartStab μ where
  toFun τ := Classical.choose τ.2
  map_one' := by
    refine wreath_unique μ hμ 1 (Classical.choose (WreathNormalizer μ hμ).one_mem) 1
      (Classical.choose_spec (WreathNormalizer μ hμ).one_mem) (fun _ => rfl)
  map_mul' τ1 τ2 := by
    refine wreath_unique μ hμ (τ1.1 * τ2.1)
      (Classical.choose (τ1 * τ2).2)
      (Classical.choose τ1.2 * Classical.choose τ2.2)
      (Classical.choose_spec (τ1 * τ2).2) ?_
    intro t
    have h1 := Classical.choose_spec τ1.2 (τ2.1 t)
    have h2 := Classical.choose_spec τ2.2 t
    change canonWordFun μ hμ (τ1.1 (τ2.1 t)) = _
    rw [h1, h2]
    rfl

lemma wreathProj_spec {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (τ : WreathNormalizer μ hμ) (t : Fin d) :
    canonWordFun μ hμ (τ.1 t) = (wreathProj μ hμ τ).1.1 (canonWordFun μ hμ t) :=
  Classical.choose_spec τ.2 t

lemma wreathProj_eq_one_iff {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (τ : WreathNormalizer μ hμ) :
    wreathProj μ hμ τ = 1 ↔ τ.1 ∈ YoungSubgroup μ hμ := by
  constructor
  · intro h t
    have hs := wreathProj_spec μ hμ τ t
    rw [h] at hs
    exact hs
  · intro h
    exact wreath_unique μ hμ τ.1 (wreathProj μ hμ τ) 1 (wreathProj_spec μ hμ τ) h

def wreathSecFun {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (σ : PosPartStab μ) (t : Fin d) : Fin d :=
  let i := canonWordFun μ hμ t
  ⟨prefixSum μ (σ.1.1 i).val + (t.val - prefixSum μ i.val), by
    have ⟨h1, h2⟩ := (canonWordFun_eq_iff μ hμ t i).mp rfl
    have hsi := prefixSum_succ μ i
    have hss := prefixSum_succ μ (σ.1.1 i)
    have hμeq : μ (σ.1.1 i) = μ i := σ.1.2 i
    have hle_d : prefixSum μ ((σ.1.1 i).val + 1) ≤ d := by
      rw [← prefixSum_full μ hμ]
      exact prefixSum_mono μ (σ.1.1 i).isLt
    omega⟩

private lemma canonWordFun_wreathSecFun {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (σ : PosPartStab μ) (t : Fin d) :
    canonWordFun μ hμ (wreathSecFun μ hμ σ t) = σ.1.1 (canonWordFun μ hμ t) := by
  have ⟨h1, h2⟩ := (canonWordFun_eq_iff μ hμ t (canonWordFun μ hμ t)).mp rfl
  have hsi := prefixSum_succ μ (canonWordFun μ hμ t)
  have hss := prefixSum_succ μ (σ.1.1 (canonWordFun μ hμ t))
  have hμeq : μ (σ.1.1 (canonWordFun μ hμ t)) = μ (canonWordFun μ hμ t) := σ.1.2 (canonWordFun μ hμ t)
  exact (canonWordFun_eq_iff μ hμ (wreathSecFun μ hμ σ t) (σ.1.1 (canonWordFun μ hμ t))).mpr ⟨by
    dsimp only [wreathSecFun]; omega, by dsimp only [wreathSecFun]; omega⟩

lemma wreathSecFun_mul {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (σ1 σ2 : PosPartStab μ) (t : Fin d) :
    wreathSecFun μ hμ (σ1 * σ2) t = wreathSecFun μ hμ σ1 (wreathSecFun μ hμ σ2 t) := by
  apply Fin.ext
  have hc := canonWordFun_wreathSecFun μ hμ σ2 t
  have h1 : prefixSum μ (canonWordFun μ hμ t).val ≤ t.val :=
    ((canonWordFun_eq_iff μ hμ t (canonWordFun μ hμ t)).mp rfl).1
  have hlhs : (wreathSecFun μ hμ (σ1 * σ2) t).val =
      prefixSum μ (σ1.1.1 (σ2.1.1 (canonWordFun μ hμ t))).val +
        (t.val - prefixSum μ (canonWordFun μ hμ t).val) := rfl
  have hrhs : (wreathSecFun μ hμ σ1 (wreathSecFun μ hμ σ2 t)).val =
      prefixSum μ (σ1.1.1 (canonWordFun μ hμ (wreathSecFun μ hμ σ2 t))).val +
        ((wreathSecFun μ hμ σ2 t).val - prefixSum μ (canonWordFun μ hμ (wreathSecFun μ hμ σ2 t)).val) := rfl
  rw [hlhs, hrhs, hc]
  dsimp only [wreathSecFun]
  omega

private lemma wreathSecFun_one {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (t : Fin d) : wreathSecFun μ hμ 1 t = t := by
  apply Fin.ext
  have h1 : prefixSum μ (canonWordFun μ hμ t).val ≤ t.val :=
    ((canonWordFun_eq_iff μ hμ t (canonWordFun μ hμ t)).mp rfl).1
  simp only [wreathSecFun]
  change prefixSum μ (canonWordFun μ hμ t).val + (t.val - prefixSum μ (canonWordFun μ hμ t).val) = t.val
  omega

private def wreathSec {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    PosPartStab μ →* WreathNormalizer μ hμ where
  toFun σ :=
    ⟨{ toFun := wreathSecFun μ hμ σ
       invFun := wreathSecFun μ hμ σ⁻¹
       left_inv := fun t => by
         rw [← wreathSecFun_mul, inv_mul_cancel, wreathSecFun_one]
       right_inv := fun t => by
         rw [← wreathSecFun_mul, mul_inv_cancel, wreathSecFun_one] },
     ⟨σ, canonWordFun_wreathSecFun μ hμ σ⟩⟩
  map_one' := by
    apply Subtype.ext
    ext t
    exact congrArg Fin.val (wreathSecFun_one μ hμ t)
  map_mul' σ1 σ2 := by
    apply Subtype.ext
    ext t
    exact congrArg Fin.val (wreathSecFun_mul μ hμ σ1 σ2 t)

lemma wreathProj_wreathSec {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (σ : PosPartStab μ) : wreathProj μ hμ (wreathSec μ hμ σ) = σ := by
  exact wreath_unique μ hμ (wreathSec μ hμ σ).1
    (wreathProj μ hμ (wreathSec μ hμ σ)) σ
    (wreathProj_spec μ hμ (wreathSec μ hμ σ))
    (canonWordFun_wreathSecFun μ hμ σ)

-- ============================================================================
-- Section 6: Gay's Theorem `WeightSpace K lam μ ≃ₗ[K] YoungInvariantDual K lam μ hμ`
-- ============================================================================

private noncomputable def permOfWord {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (w : WeightWord (d := d) μ) : Equiv.Perm (Fin d) :=
  Classical.choose (exists_perm_eq_canon μ hμ w)

private lemma permOfWord_spec {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (w : WeightWord (d := d) μ) (t : Fin d) :
    canonWordFun μ hμ (permOfWord μ hμ w t) = w.1 t :=
  Classical.choose_spec (exists_perm_eq_canon μ hμ w) t

private lemma youngInv_eq_of_comp {K : Type*} [CommRing K] {d n : ℕ}
    {lam : Partition d} {μ : Fin n → ℕ} {hμ : (∑ i : Fin n, μ i) = d}
    (α : YoungInvariantDual K lam μ hμ) (τ1 τ2 : Equiv.Perm (Fin d))
    (h : ∀ t : Fin d, canonWordFun μ hμ (τ1 t) = canonWordFun μ hμ (τ2 t))
    (x : SpechtModule K lam) :
    α.1 (spechtAct K lam τ1 x) = α.1 (spechtAct K lam τ2 x) := by
  have hmem : τ1 * τ2⁻¹ ∈ YoungSubgroup μ hμ := by
    intro t
    change canonWordFun μ hμ (τ1 (τ2⁻¹ t)) = canonWordFun μ hμ t
    rw [h (τ2⁻¹ t)]
    simp
  have hstep : spechtAct K lam τ1 x = spechtAct K lam (τ1 * τ2⁻¹) (spechtAct K lam τ2 x) := by
    rw [← spechtAct_mul]
    simp
  rw [hstep]
  exact α.2 ⟨τ1 * τ2⁻¹, hmem⟩ (spechtAct K lam τ2 x)

noncomputable def gayEquiv (K : Type*) [CommRing K] {d n : ℕ}
    (lam : Partition d) (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    WeightSpace K lam μ ≃ₗ[K] YoungInvariantDual K lam μ hμ where
  toFun φ :=
    ⟨{ toFun := fun x => φ.1 x (canonWord μ hμ)
       map_add' := fun x y => by simp
       map_smul' := fun c x => by simp },
     fun τ x => by
       change φ.1 (spechtAct K lam τ.1 x) (canonWord μ hμ) = φ.1 x (canonWord μ hμ)
       rw [φ.2 τ.1 x]
       exact congrArg (φ.1 x) (Subtype.ext (funext fun t => τ.2 t))⟩
  invFun α :=
    ⟨{ toFun := fun x w => α.1 (spechtAct K lam (permOfWord μ hμ w) x)
       map_add' := fun x y => by
         funext w
         change α.1 (spechtAct K lam (permOfWord μ hμ w) (x + y)) = _
         rw [spechtAct_add, map_add]
         rfl
       map_smul' := fun c x => by
         funext w
         change α.1 (spechtAct K lam (permOfWord μ hμ w) (c • x)) = _
         rw [spechtAct_smul, map_smul]
         rfl },
     fun τ x => by
       funext w
       change α.1 (spechtAct K lam (permOfWord μ hμ w) (spechtAct K lam τ x)) =
         α.1 (spechtAct K lam (permOfWord μ hμ ⟨w.1 ∘ τ, _⟩) x)
       rw [← spechtAct_mul]
       refine youngInv_eq_of_comp α (permOfWord μ hμ w * τ) (permOfWord μ hμ ⟨w.1 ∘ τ, _⟩) ?_ x
       intro t
       change canonWordFun μ hμ (permOfWord μ hμ w (τ t)) =
         canonWordFun μ hμ (permOfWord μ hμ ⟨w.1 ∘ τ, _⟩ t)
       rw [permOfWord_spec, permOfWord_spec]
       rfl⟩
  map_add' φ1 φ2 := by apply Subtype.ext; ext x; rfl
  map_smul' c φ := by apply Subtype.ext; ext x; rfl
  left_inv φ := by
    apply Subtype.ext
    ext x w
    change φ.1 (spechtAct K lam (permOfWord μ hμ w) x) (canonWord μ hμ) = φ.1 x w
    rw [φ.2 (permOfWord μ hμ w) x]
    exact congrArg (φ.1 x) (Subtype.ext (funext fun t => permOfWord_spec μ hμ w t))
  right_inv α := by
    apply Subtype.ext
    ext x
    change α.1 (spechtAct K lam (permOfWord μ hμ (canonWord μ hμ)) x) = α.1 x
    have h := youngInv_eq_of_comp α (permOfWord μ hμ (canonWord μ hμ)) 1 (fun t => by
      exact permOfWord_spec μ hμ (canonWord μ hμ) t) x
    rw [h, spechtAct_one]

lemma gayEquiv_map_act (K : Type*) [CommRing K] {d n : ℕ}
    (lam : Partition d) (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (σ : PosPartStab μ) (φ : WeightSpace K lam μ) (x : SpechtModule K lam) :
    (gayEquiv K lam μ hμ (weightSpacePosAct K σ φ)).1 x =
      (gayEquiv K lam μ hμ φ).1 (spechtAct K lam (wreathSec μ hμ σ).1⁻¹ x) := by
  have hφ := congrFun (φ.2 (wreathSec μ hμ σ).1⁻¹ x) (canonWord μ hμ)
  change φ.1 x _ = φ.1 (spechtAct K lam (wreathSec μ hμ σ).1⁻¹ x) (canonWord μ hμ)
  rw [hφ]
  refine congrArg (φ.1 x) (Subtype.ext (funext fun t => ?_))
  change (σ.1.1 : Equiv.Perm (Fin n))⁻¹ (canonWordFun μ hμ t) =
    canonWordFun μ hμ (((wreathSec μ hμ σ).1 : Equiv.Perm (Fin d))⁻¹ t)
  have hs := canonWordFun_wreathSecFun μ hμ σ (((wreathSec μ hμ σ).1 : Equiv.Perm (Fin d))⁻¹ t)
  change canonWordFun μ hμ ((wreathSec μ hμ σ).1 (((wreathSec μ hμ σ).1 : Equiv.Perm (Fin d))⁻¹ t)) =
    σ.1.1 (canonWordFun μ hμ (((wreathSec μ hμ σ).1 : Equiv.Perm (Fin d))⁻¹ t)) at hs
  have hinv : (wreathSec μ hμ σ).1 (((wreathSec μ hμ σ).1 : Equiv.Perm (Fin d))⁻¹ t) = t :=
    Equiv.apply_symm_apply (wreathSec μ hμ σ).1 t
  rw [hinv] at hs
  have hs' := congrArg (fun j => (σ.1.1 : Equiv.Perm (Fin n))⁻¹ j) hs
  exact hs'.trans (Equiv.symm_apply_apply (σ.1.1 : Equiv.Perm (Fin n)) _)

-- ============================================================================
-- Section 7: Plethysm / Frobenius Reciprocity
-- ============================================================================

private lemma wreath_action_eq {K : Type*} [CommRing K] {d n : ℕ}
    {lam : Partition d} {μ : Fin n → ℕ} {hμ : (∑ i : Fin n, μ i) = d}
    (α : YoungInvariantDual K lam μ hμ) (η : WreathNormalizer μ hμ) (x : SpechtModule K lam) :
    α.1 (spechtAct K lam η.1 x) = α.1 (spechtAct K lam (wreathSec μ hμ (wreathProj μ hμ η)).1 x) := by
  refine youngInv_eq_of_comp α η.1 (wreathSec μ hμ (wreathProj μ hμ η)).1 ?_ x
  intro t
  rw [wreathProj_spec μ hμ η t]
  exact (canonWordFun_wreathSecFun μ hμ (wreathProj μ hμ η) t).symm

private lemma equivLinearMap_ext {G K M N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {actM : G → M → M} {actN : G → N → N}
    {f g : EquivLinearMap (K := K) actM actN} (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f; cases g; cases h; rfl

private noncomputable def plethysmToFunElem (K : Type) [CommRing K] {d n : ℕ}
    (lam : Partition d) (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    {U : Type} [AddCommGroup U] [Module K U] (R : LinearRep (PosPartStab μ) K U)
    (F : EquivLinearMap (K := K) R.act (weightSpacePosAct K (lam := lam) (μ := μ)))
    (x : SpechtModule K lam) :
    CoIndSpace d (WreathNormalizer μ hμ) K (U →ₗ[K] K) (dualInflRep (wreathProj μ hμ) R) :=
  ⟨fun τ =>
    { toFun := fun u => (gayEquiv K lam μ hμ (F.toLinearMap u)).1 (spechtAct K lam τ x)
      map_add' := fun u1 u2 => by
        rw [F.toLinearMap.map_add, (gayEquiv K lam μ hμ).map_add]
        rfl
      map_smul' := fun c u => by
        rw [F.toLinearMap.map_smul, (gayEquiv K lam μ hμ).map_smul]
        rfl },
   fun η τ => by
     ext u
     change (gayEquiv K lam μ hμ (F.toLinearMap u)).1 (spechtAct K lam (η.1 * τ) x) =
       (gayEquiv K lam μ hμ (F.toLinearMap (R.act (wreathProj μ hμ η)⁻¹ u))).1
         (spechtAct K lam τ x)
     rw [F.map_act, gayEquiv_map_act, spechtAct_mul]
     have hsec : (wreathSec μ hμ (wreathProj μ hμ η)⁻¹).1⁻¹ =
         (wreathSec μ hμ (wreathProj μ hμ η)).1 := by
       rw [map_inv, Subgroup.coe_inv, inv_inv]
     rw [hsec]
     exact wreath_action_eq (gayEquiv K lam μ hμ (F.toLinearMap u)) η (spechtAct K lam τ x)⟩

private noncomputable def plethysmToFun (K : Type) [CommRing K] {d n : ℕ}
    (lam : Partition d) (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    {U : Type} [AddCommGroup U] [Module K U] (R : LinearRep (PosPartStab μ) K U)
    (F : EquivLinearMap (K := K) R.act (weightSpacePosAct K (lam := lam) (μ := μ))) :
    EquivLinearMap (K := K) (spechtAct K lam)
      (coIndAct (R := dualInflRep (wreathProj μ hμ) R)) where
  toLinearMap :=
    { toFun := plethysmToFunElem K lam μ hμ R F
      map_add' := fun x y => by
        refine Subtype.ext (funext fun τ => LinearMap.ext fun u => ?_)
        have hlin := (gayEquiv K lam μ hμ (F.toLinearMap u)).1.map_add
          (spechtAct K lam τ x) (spechtAct K lam τ y)
        change (gayEquiv K lam μ hμ (F.toLinearMap u)).1 (spechtAct K lam τ (x + y)) = _
        rw [spechtAct_add, hlin]
        rfl
      map_smul' := fun c x => by
        refine Subtype.ext (funext fun τ => LinearMap.ext fun u => ?_)
        have hlin := (gayEquiv K lam μ hμ (F.toLinearMap u)).1.map_smul
          c (spechtAct K lam τ x)
        change (gayEquiv K lam μ hμ (F.toLinearMap u)).1 (spechtAct K lam τ (c • x)) = _
        rw [spechtAct_smul, hlin]
        rfl }
  map_act := fun ρ x => by
    refine Subtype.ext (funext fun τ => LinearMap.ext fun u => ?_)
    change (gayEquiv K lam μ hμ (F.toLinearMap u)).1 (spechtAct K lam τ (spechtAct K lam ρ x)) =
      (gayEquiv K lam μ hμ (F.toLinearMap u)).1 (spechtAct K lam (τ * ρ) x)
    rw [spechtAct_mul]

private noncomputable def plethysmInvG (K : Type) [CommRing K] {d n : ℕ}
    (lam : Partition d) (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    {U : Type} [AddCommGroup U] [Module K U] (R : LinearRep (PosPartStab μ) K U)
    (H : EquivLinearMap (K := K) (spechtAct K lam)
      (coIndAct (R := dualInflRep (wreathProj μ hμ) R))) :
    U →ₗ[K] YoungInvariantDual K lam μ hμ where
  toFun u :=
    ⟨{ toFun := fun x => (H.toLinearMap x).1 1 u
       map_add' := fun x y => by rw [H.toLinearMap.map_add]; rfl
       map_smul' := fun c x => by rw [H.toLinearMap.map_smul]; rfl },
     fun τ x => by
       change (H.toLinearMap (spechtAct K lam τ.1 x)).1 1 u = (H.toLinearMap x).1 1 u
       rw [H.map_act]
       change (H.toLinearMap x).1 (1 * τ.1) u = (H.toLinearMap x).1 1 u
       have hmem : τ.1 ∈ WreathNormalizer μ hμ := ⟨1, τ.2⟩
       have hproj : wreathProj μ hμ ⟨τ.1, hmem⟩ = 1 :=
         (wreathProj_eq_one_iff μ hμ ⟨τ.1, hmem⟩).mpr τ.2
       have hco := (H.toLinearMap x).2 ⟨τ.1, hmem⟩ 1
       rw [mul_one] at hco
       rw [one_mul, hco]
       change ((H.toLinearMap x).1 1) (R.act (wreathProj μ hμ ⟨τ.1, hmem⟩)⁻¹ u) = _
       rw [hproj, inv_one, R.act_one]⟩
  map_add' u1 u2 := by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    exact ((H.toLinearMap x).1 1).map_add u1 u2
  map_smul' c u := by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    exact ((H.toLinearMap x).1 1).map_smul c u

private noncomputable def plethysmInvFun (K : Type) [CommRing K] {d n : ℕ}
    (lam : Partition d) (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    {U : Type} [AddCommGroup U] [Module K U] (R : LinearRep (PosPartStab μ) K U)
    (H : EquivLinearMap (K := K) (spechtAct K lam)
      (coIndAct (R := dualInflRep (wreathProj μ hμ) R))) :
    EquivLinearMap (K := K) R.act (weightSpacePosAct K (lam := lam) (μ := μ)) where
  toLinearMap := (gayEquiv K lam μ hμ).symm.toLinearMap.comp (plethysmInvG K lam μ hμ R H)
  map_act σ u := by
    apply (gayEquiv K lam μ hμ).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    rw [gayEquiv_map_act, LinearEquiv.apply_symm_apply]
    change (H.toLinearMap x).1 1 (R.act σ u) =
      (H.toLinearMap (spechtAct K lam (wreathSec μ hμ σ).1⁻¹ x)).1 1 u
    rw [H.map_act]
    change (H.toLinearMap x).1 1 (R.act σ u) = (H.toLinearMap x).1 (1 * (wreathSec μ hμ σ).1⁻¹) u
    rw [one_mul]
    have hco := (H.toLinearMap x).2 (wreathSec μ hμ σ)⁻¹ 1
    rw [mul_one] at hco
    change (H.toLinearMap x).1 1 (R.act σ u) = (H.toLinearMap x).1 ((wreathSec μ hμ σ)⁻¹).1 u
    rw [hco]
    change (H.toLinearMap x).1 1 (R.act σ u) =
      (H.toLinearMap x).1 1 (R.act (wreathProj μ hμ (wreathSec μ hμ σ)⁻¹)⁻¹ u)
    rw [map_inv, inv_inv, wreathProj_wreathSec]

noncomputable def plethysmEquiv (K : Type) [CommRing K] {d n : ℕ}
    (lam : Partition d) (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    {U : Type} [AddCommGroup U] [Module K U] (R : LinearRep (PosPartStab μ) K U) :
    EquivLinearMap (K := K) R.act (weightSpacePosAct K (lam := lam) (μ := μ)) ≃
      EquivLinearMap (K := K) (spechtAct K lam)
        (coIndAct (R := dualInflRep (wreathProj μ hμ) R)) where
  toFun := plethysmToFun K lam μ hμ R
  invFun := plethysmInvFun K lam μ hμ R
  left_inv F := by
    refine equivLinearMap_ext (LinearMap.ext fun u => ?_)
    apply (gayEquiv K lam μ hμ).injective
    simp only [plethysmInvFun, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    change (gayEquiv K lam μ hμ (F.toLinearMap u)).1 (spechtAct K lam 1 x) =
      (gayEquiv K lam μ hμ (F.toLinearMap u)).1 x
    rw [spechtAct_one]
  right_inv H := by
    refine equivLinearMap_ext (LinearMap.ext fun x =>
      Subtype.ext (funext fun τ => LinearMap.ext fun u => ?_))
    change (gayEquiv K lam μ hμ ((gayEquiv K lam μ hμ).symm
      (plethysmInvG K lam μ hμ R H u))).1 (spechtAct K lam τ x) =
      (H.toLinearMap x).1 τ u
    rw [LinearEquiv.apply_symm_apply]
    change (H.toLinearMap (spechtAct K lam τ x)).1 1 u = (H.toLinearMap x).1 τ u
    rw [H.map_act]
    change (H.toLinearMap x).1 (1 * τ) u = (H.toLinearMap x).1 τ u
    rw [one_mul]

-- ============================================================================
-- Section 8: Kostant--Gay Special Case `μ = oneWeight d n` (`d ≤ n`)
-- ============================================================================

private def oneWord {d n : ℕ} (hdn : d ≤ n) : WeightWord (d := d) (oneWeight d n) :=
  ⟨fun t => ⟨t.val, Nat.lt_of_lt_of_le t.isLt hdn⟩, by
    funext i
    unfold wordContent oneWeight
    by_cases h : i.val < d
    · simp only [h, ↓reduceIte]
      have : (Finset.univ.filter fun t : Fin d => (⟨t.val, Nat.lt_of_lt_of_le t.isLt hdn⟩ : Fin n) = i) =
          {⟨i.val, h⟩} := by
        ext t
        simp [Fin.ext_iff]
      rw [this, Finset.card_singleton]
    · simp only [h, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ heq
      have : t.val = i.val := congrArg Fin.val heq
      exact h (this ▸ t.isLt)⟩

private noncomputable def permOfOneWord {d n : ℕ} (w : WeightWord (d := d) (oneWeight d n)) :
    Equiv.Perm (Fin d) :=
  let f : Fin d → Fin d := fun t => ⟨(w.1 t).val, by
    by_contra h
    have hpos := wordContent_pos_of_eq w.1 t
    rw [congrFun w.2 (w.1 t)] at hpos
    simp [oneWeight, h] at hpos⟩
  have hfinj : Function.Injective f := by
    intro t1 t2 heq
    have hval : (f t1).val = (f t2).val := congrArg Fin.val heq
    have hw : w.1 t1 = w.1 t2 := Fin.ext hval
    have hcard : (Finset.univ.filter fun t : Fin d => w.1 t = w.1 t1).card = 1 := by
      have hlt : (w.1 t1).val < d := (f t1).isLt
      have h1 := congrFun w.2 (w.1 t1)
      simp only [oneWeight, hlt, ↓reduceIte] at h1
      exact h1
    rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
    have hm1 : t1 ∈ ({a} : Finset (Fin d)) := ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ t1, rfl⟩
    have hm2 : t2 ∈ ({a} : Finset (Fin d)) := ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ t2, hw.symm⟩
    simp only [Finset.mem_singleton] at hm1 hm2
    rw [hm1, hm2]
  Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj)

noncomputable def kostantGayEquiv (K : Type*) [CommRing K] {d n : ℕ}
    (lam : Partition d) (hdn : d ≤ n) :
    EquivLinearEquiv (K := K)
      (fun τ : Equiv.Perm (Fin d) =>
        weightSpaceAct K (lam := lam) (μ := oneWeight d n)
          ⟨{ toFun := fun i => if h : i.val < d then ⟨(τ ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (τ ⟨i.val, h⟩).isLt hdn⟩ else i
             invFun := fun i => if h : i.val < d then ⟨(τ⁻¹ ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (τ⁻¹ ⟨i.val, h⟩).isLt hdn⟩ else i
             left_inv := fun i => by by_cases h : i.val < d <;> simp [h]
             right_inv := fun i => by by_cases h : i.val < d <;> simp [h] },
           fun i => by by_cases h : i.val < d <;> simp [oneWeight, h]⟩)
      (spechtDualAct K lam) where
  toLinearEquiv :=
    { toFun := fun φ =>
        { toFun := fun x => φ.1 x (oneWord hdn)
          map_add' := fun x y => by simp
          map_smul' := fun c x => by simp }
      invFun := fun α =>
        ⟨{ toFun := fun x w => α (spechtAct K lam (permOfOneWord w) x)
           map_add' := fun x y => by
             funext w
             change α (spechtAct K lam (permOfOneWord w) (x + y)) = _
             rw [spechtAct_add, map_add]; rfl
           map_smul' := fun c x => by
             funext w
             change α (spechtAct K lam (permOfOneWord w) (c • x)) = _
             rw [spechtAct_smul, map_smul]; rfl },
         fun τ x => by
           funext w
           change α (spechtAct K lam (permOfOneWord w) (spechtAct K lam τ x)) =
             α (spechtAct K lam (permOfOneWord ⟨w.1 ∘ τ, _⟩) x)
           rw [← spechtAct_mul]
           refine congrArg α (congrArg (fun π => spechtAct K lam π x) ?_)
           ext t
           rfl⟩
      map_add' := fun φ1 φ2 => by ext x; rfl
      map_smul' := fun c φ => by ext x; rfl
      left_inv := fun φ => by
        apply Subtype.ext
        ext x w
        change φ.1 (spechtAct K lam (permOfOneWord w) x) (oneWord hdn) = φ.1 x w
        rw [φ.2 (permOfOneWord w) x]
        exact congrArg (φ.1 x) (Subtype.ext (funext fun _ => Fin.ext rfl))
      right_inv := fun α => by
        ext x
        change α (spechtAct K lam (permOfOneWord (oneWord hdn)) x) = α x
        have hone : permOfOneWord (oneWord hdn) = 1 := by
          ext t
          rfl
        rw [hone, spechtAct_one] }
  map_act := fun τ φ => by
    ext x
    change φ.1 x ⟨fun t => _, _⟩ = φ.1 (spechtAct K lam τ⁻¹ x) (oneWord hdn)
    rw [φ.2 τ⁻¹ x]
    refine congrArg (φ.1 x) (Subtype.ext (funext fun t => Fin.ext ?_))
    change (if h : t.val < d then (⟨(τ⁻¹ ⟨t.val, h⟩).val, _⟩ : Fin n) else ⟨t.val, _⟩).val =
      (τ⁻¹ t).val
    simp [t.isLt]

end OMA.S_mo_260441_Proof

open OMA.S_mo_260441 OMA.S_mo_260441_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_260441.main := by
  intro K _ _ d n lam μ hμ
  refine ⟨⟨weightStabEquiv μ⟩, zeroPartStab_trivial K lam μ,
    fun m => ⟨stabilizationEquiv K lam μ m⟩, ?_, fun hdn => ⟨kostantGayEquiv K lam hdn⟩⟩
  refine ⟨wreathProj μ hμ, wreathSec μ hμ, ?_, wreathProj_eq_one_iff μ hμ,
    wreathProj_wreathSec μ hμ, ?_, fun R => ⟨plethysmEquiv K lam μ hμ R⟩⟩
  · intro σ
    exact ⟨wreathSec μ hμ σ, wreathProj_wreathSec μ hμ σ⟩
  · refine ⟨{ toLinearEquiv := gayEquiv K lam μ hμ
              map_act := fun σ φ => by
                apply Subtype.ext
                ext x
                exact gayEquiv_map_act K lam μ hμ σ φ x }⟩
