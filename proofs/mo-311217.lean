import OMAStatements.S_mo_311217

/-!
# Negative association of threshold events in sampling without replacement

We prove the negative association inequality for increasing functions on disjoint
subsets of draws in sampling without replacement.

The proof proceeds in four elementary steps:
1. Uniformity of fibers: every m-subset M of Fin n has the same number of permutations
   whose threshold set equals M, reducing the inequality from permutations to uniform
   m-subsets.
2. Stratification by intersection size: decomposing each m-subset M as X ∪ Y with
   X = M ∩ A and Y = M \ A reduces the sums to weighted sums over r = |M ∩ A|.
3. Monotonicity of layer averages: double counting pairs (X, Y) with X ⊆ Y shows that
   the average of a monotone function over r-subsets of a fixed finset is increasing in r.
4. Weighted Chebyshev sum inequality: since the conditional expectation of f increases
   with r while that of g decreases with r, the covariance is nonpositive.
-/

open OMA.S_mo_311217

private lemma card_initSet {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < m)).card = m := by
  have h : Finset.univ.filter (fun i : Fin n => i.val < m) =
      Finset.univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_successSet {n m : ℕ} (hm : m ≤ n) (σ : Equiv.Perm (Fin n)) :
    (successSet m σ).card = m := by
  have h : successSet m σ =
      (Finset.univ.filter (fun i : Fin n => i.val < m)).map σ.symm.toEmbedding := by
    ext i
    simp [successSet]
  rw [h, Finset.card_map, card_initSet hm]

private lemma exists_perm_map_eq {n : ℕ} (S T : Finset (Fin n)) (hcard : S.card = T.card) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i : Fin n, τ i ∈ T ↔ i ∈ S := by
  have h1 : Fintype.card {x : Fin n // x ∈ S} = Fintype.card {x : Fin n // x ∈ T} := by
    simp [Fintype.card_coe, hcard]
  have h2 : Fintype.card {x : Fin n // x ∉ S} = Fintype.card {x : Fin n // x ∉ T} := by
    simp [Fintype.card_subtype_compl, Fintype.card_coe, hcard]
  let e1 := Fintype.equivOfCardEq h1
  let e2 := Fintype.equivOfCardEq h2
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨τ, fun i => ?_⟩
  by_cases hi : i ∈ S
  · simp [τ, Equiv.sumCompl_symm_apply_of_pos hi, hi]
  · simp only [τ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, hi, iff_false]
    exact (e2 ⟨i, hi⟩).2

private lemma fiber_card_eq {n m : ℕ} (hm : m ≤ n) (M : Finset (Fin n))
    (hM : M ∈ (Finset.univ : Finset (Fin n)).powersetCard m) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => successSet m σ = M)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        successSet m σ = Finset.univ.filter (fun i : Fin n => i.val < m))).card := by
  set M0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < m)
  have hcard : M0.card = M.card := by
    rw [card_initSet hm, (Finset.mem_powersetCard.mp hM).2]
  obtain ⟨τ, hτ⟩ := exists_perm_map_eq M0 M hcard
  symm
  refine Finset.card_bij (fun σ _ => τ.symm.trans σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    ext i
    have hi : τ.symm i ∈ M0 ↔ i ∈ M := by
      have := hτ (τ.symm i)
      simpa using this.symm
    rw [← hi, ← hσ]
    simp only [successSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · intro σ1 _ σ2 _ h
    refine Equiv.ext fun i => ?_
    have := Equiv.congr_fun h (τ i)
    simpa using this
  · intro σ hσ
    refine ⟨τ.trans σ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      ext i
      rw [← hτ i, ← hσ]
      simp only [successSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    · exact Equiv.ext fun i => by simp

private lemma sum_perm_eq_const_mul_sum_powersetCard {n m : ℕ} (hm : m ≤ n)
    (φ : Finset (Fin n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), φ (successSet m σ) =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        successSet m σ = Finset.univ.filter (fun i : Fin n => i.val < m))).card : ℝ) *
      ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, φ M := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin n)).powersetCard m)
    (g := successSet m)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    calc
      ∑ σ ∈ Finset.univ.filter (fun σ => successSet m σ = M), φ (successSet m σ)
          = ∑ _σ ∈ Finset.univ.filter (fun σ => successSet m σ = M), φ M :=
        Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
      _ = ((Finset.univ.filter (fun σ => successSet m σ = M)).card : ℝ) * φ M := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by rw [fiber_card_eq hm M hM]
  · intro σ _
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, card_successSet hm σ⟩

private lemma sum_powersetCard_split {n m : ℕ} (A : Finset (Fin n))
    (φ : Finset (Fin n) → Finset (Fin n) → ℝ) :
    ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, φ (M ∩ A) (M \ A) =
      ∑ r ∈ Finset.range (m + 1),
        ∑ X ∈ A.powersetCard r, ∑ Y ∈ Aᶜ.powersetCard (m - r), φ X Y := by
  have hsigma :
      ∑ r ∈ Finset.range (m + 1),
        ∑ X ∈ A.powersetCard r, ∑ Y ∈ Aᶜ.powersetCard (m - r), φ X Y =
      ∑ p ∈ (Finset.range (m + 1)).sigma (fun r => A.powersetCard r ×ˢ Aᶜ.powersetCard (m - r)),
        φ p.2.1 p.2.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_product]
  rw [hsigma]
  refine Finset.sum_bij
    (fun M _ => ⟨(M ∩ A).card, (M ∩ A, M \ A)⟩) ?_ ?_ ?_ ?_
  · intro M hM
    have hMcard : M.card = m := (Finset.mem_powersetCard.mp hM).2
    have hr : (M ∩ A).card ≤ m := hMcard ▸ Finset.card_le_card Finset.inter_subset_left
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨Nat.lt_succ_of_le hr, ⟨Finset.inter_subset_right, trivial⟩, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_compl]
      exact (Finset.mem_sdiff.mp hx).2
    · have hpart := Finset.card_inter_add_card_sdiff M A
      omega
  · intro M1 _ M2 _ h
    have h1 : M1 ∩ A = M2 ∩ A := by
      simpa using congrArg (fun p => p.2.1) h
    have h2 : M1 \ A = M2 \ A := by
      simpa using congrArg (fun p => p.2.2) h
    rw [← Finset.sdiff_union_inter M1 A, ← Finset.sdiff_union_inter M2 A, h1, h2]
  · rintro ⟨r, ⟨X, Y⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      Finset.mem_powersetCard] at hp
    rcases hp with ⟨hr, ⟨hXA, hXcard⟩, ⟨hYAc, hYcard⟩⟩
    have hdisj : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro x hxX hxY
      exact (Finset.mem_compl.mp (hYAc hxY)) (hXA hxX)
    have hYdisjA : Disjoint Y A := by
      rw [Finset.disjoint_left]
      intro x hxY hxA
      exact (Finset.mem_compl.mp (hYAc hxY)) hxA
    refine ⟨X ∪ Y, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hXcard, hYcard]
      omega
    · have hcap : (X ∪ Y) ∩ A = X := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hXA,
          Finset.disjoint_iff_inter_eq_empty.mp hYdisjA, Finset.union_empty]
      have hsdiff : (X ∪ Y) \ A = Y := by
        rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hXA,
          Finset.empty_union, Finset.sdiff_eq_self_of_disjoint hYdisjA]
      ext
      · simp [hcap, hXcard]
      · simp [hcap, hsdiff]
  · intro M _
    rfl

private lemma avg_powersetCard_step {n : ℕ} (U : Finset (Fin n)) (h : Finset (Fin n) → ℝ)
    (hh : Monotone h) {r : ℕ} (hr : r + 1 ≤ U.card) :
    (∑ X ∈ U.powersetCard r, h X) / ((U.powersetCard r).card : ℝ) ≤
      (∑ Y ∈ U.powersetCard (r + 1), h Y) / ((U.powersetCard (r + 1)).card : ℝ) := by
  have hstep :
      ((U.card - r : ℕ) : ℝ) * (∑ X ∈ U.powersetCard r, h X) ≤
        ((r + 1 : ℕ) : ℝ) * (∑ Y ∈ U.powersetCard (r + 1), h Y) := by
    have hlhs :
        ((U.card - r : ℕ) : ℝ) * (∑ X ∈ U.powersetCard r, h X) =
          ∑ X ∈ U.powersetCard r, ∑ _u ∈ U \ X, h X := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun X hX => ?_
      rcases Finset.mem_powersetCard.mp hX with ⟨hXU, hXcard⟩
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff, Finset.inter_eq_left.mpr hXU, hXcard]
    have hle :
        ∑ X ∈ U.powersetCard r, ∑ _u ∈ U \ X, h X ≤
          ∑ X ∈ U.powersetCard r, ∑ u ∈ U \ X, h (insert u X) := by
      refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun u _ => ?_
      exact hh (Finset.subset_insert u X)
    have hbij :
        ∑ X ∈ U.powersetCard r, ∑ u ∈ U \ X, h (insert u X) =
          ∑ Y ∈ U.powersetCard (r + 1), ∑ _u ∈ Y, h Y := by
      have hL :
          ∑ X ∈ U.powersetCard r, ∑ u ∈ U \ X, h (insert u X) =
            ∑ p ∈ (U.powersetCard r).sigma (fun X => U \ X), h (insert p.2 p.1) :=
        (Finset.sum_sigma (U.powersetCard r) (fun X => U \ X) (fun p => h (insert p.2 p.1))).symm
      have hR :
          ∑ Y ∈ U.powersetCard (r + 1), ∑ _u ∈ Y, h Y =
            ∑ p ∈ (U.powersetCard (r + 1)).sigma (fun Y => Y), h p.1 :=
        (Finset.sum_sigma (U.powersetCard (r + 1)) (fun Y => Y) (fun p => h p.1)).symm
      rw [hL, hR]
      refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨X, u⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
        rcases hp with ⟨⟨hXU, hXcard⟩, huU, huX⟩
        refine ⟨⟨Finset.insert_subset huU hXU, ?_⟩, Finset.mem_insert_self u X⟩
        rw [Finset.card_insert_of_notMem huX, hXcard]
      · rintro ⟨X1, u1⟩ hp1 ⟨X2, u2⟩ hp2 hEq
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp1 hp2
        have hu : u1 = u2 := by simpa using congrArg Sigma.snd hEq
        subst hu
        have hY : insert u1 X1 = insert u1 X2 := by simpa using congrArg Sigma.fst hEq
        have hX : X1 = X2 := by
          have := congrArg (fun S => S.erase u1) hY
          rwa [Finset.erase_insert hp1.2.2, Finset.erase_insert hp2.2.2] at this
        subst hX
        rfl
      · rintro ⟨Y, u⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp
        rcases hp with ⟨⟨hYU, hYcard⟩, huY⟩
        refine ⟨⟨Y.erase u, u⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
          refine ⟨⟨(Finset.erase_subset u Y).trans hYU, ?_⟩, hYU huY, Finset.notMem_erase u Y⟩
          rw [Finset.card_erase_of_mem huY, hYcard]
          simp
        · ext
          · simp [Finset.insert_erase huY]
          · rfl
      · rintro ⟨X, u⟩ _
        rfl
    have hrhs :
        ∑ Y ∈ U.powersetCard (r + 1), ∑ _u ∈ Y, h Y =
          ((r + 1 : ℕ) : ℝ) * (∑ Y ∈ U.powersetCard (r + 1), h Y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y hY => ?_
      rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hY).2]
    linarith
  have hchoose :
      (U.powersetCard r).card * (U.card - r) = (U.powersetCard (r + 1)).card * (r + 1) := by
    rw [Finset.card_powersetCard, Finset.card_powersetCard]
    have := Nat.choose_succ_right_eq U.card r
    linarith
  have hc1_pos : (0 : ℝ) < ((U.powersetCard r).card : ℝ) := by
    rw [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_pos (by omega)
  have hc2_pos : (0 : ℝ) < ((U.powersetCard (r + 1)).card : ℝ) := by
    rw [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_pos hr
  have hsub_pos : (0 : ℝ) < ((U.card - r : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < U.card - r by omega)
  have hchooseR :
      ((U.powersetCard r).card : ℝ) * ((U.card - r : ℕ) : ℝ) =
        ((U.powersetCard (r + 1)).card : ℝ) * ((r + 1 : ℕ) : ℝ) := by
    exact_mod_cast hchoose
  rw [div_le_div_iff₀ hc1_pos hc2_pos]
  have hmul :
      (∑ X ∈ U.powersetCard r, h X) * ((U.powersetCard (r + 1)).card : ℝ) *
          ((U.card - r : ℕ) : ℝ) ≤
        (∑ Y ∈ U.powersetCard (r + 1), h Y) * ((U.powersetCard r).card : ℝ) *
          ((U.card - r : ℕ) : ℝ) := by
    calc
      (∑ X ∈ U.powersetCard r, h X) * ((U.powersetCard (r + 1)).card : ℝ) *
          ((U.card - r : ℕ) : ℝ)
          = ((U.powersetCard (r + 1)).card : ℝ) *
              (((U.card - r : ℕ) : ℝ) * (∑ X ∈ U.powersetCard r, h X)) := by ring
      _ ≤ ((U.powersetCard (r + 1)).card : ℝ) *
            (((r + 1 : ℕ) : ℝ) * (∑ Y ∈ U.powersetCard (r + 1), h Y)) :=
        mul_le_mul_of_nonneg_left hstep (le_of_lt hc2_pos)
      _ = (∑ Y ∈ U.powersetCard (r + 1), h Y) *
            (((U.powersetCard (r + 1)).card : ℝ) * ((r + 1 : ℕ) : ℝ)) := by ring
      _ = (∑ Y ∈ U.powersetCard (r + 1), h Y) *
            (((U.powersetCard r).card : ℝ) * ((U.card - r : ℕ) : ℝ)) := by rw [hchooseR]
      _ = (∑ Y ∈ U.powersetCard (r + 1), h Y) * ((U.powersetCard r).card : ℝ) *
            ((U.card - r : ℕ) : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hsub_pos

private lemma avg_powersetCard_mono {n : ℕ} (U : Finset (Fin n)) (h : Finset (Fin n) → ℝ)
    (hh : Monotone h) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ U.card) :
    (∑ X ∈ U.powersetCard r, h X) / ((U.powersetCard r).card : ℝ) ≤
      (∑ Y ∈ U.powersetCard s, h Y) / ((U.powersetCard s).card : ℝ) := by
  induction hrs with
  | refl => exact le_rfl
  | @step k hk ih =>
    exact le_trans (ih (Nat.le_of_succ_le hs)) (avg_powersetCard_step U h hh hs)

private lemma chebyshev_weighted (I : Finset ℕ) (w u v : ℕ → ℝ)
    (hw : ∀ r ∈ I, 0 ≤ w r)
    (hu : ∀ r ∈ I, ∀ s ∈ I, r ≤ s → u r ≤ u s)
    (hv : ∀ r ∈ I, ∀ s ∈ I, r ≤ s → v s ≤ v r) :
    (∑ r ∈ I, w r) * (∑ r ∈ I, w r * u r * v r) ≤
      (∑ r ∈ I, w r * u r) * (∑ r ∈ I, w r * v r) := by
  have hterm :
      ∀ r ∈ I, ∀ s ∈ I, w r * w s * (u r - u s) * (v r - v s) ≤ 0 := by
    intro r hr s hs
    have hww : 0 ≤ w r * w s := mul_nonneg (hw r hr) (hw s hs)
    rcases le_total r s with hrs | hsr
    · have h1 : u r - u s ≤ 0 := sub_nonpos.mpr (hu r hr s hs hrs)
      have h2 : 0 ≤ v r - v s := sub_nonneg.mpr (hv r hr s hs hrs)
      have h12 : (u r - u s) * (v r - v s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h2
      simpa [mul_assoc] using mul_nonpos_of_nonneg_of_nonpos hww h12
    · have h1 : 0 ≤ u r - u s := sub_nonneg.mpr (hu s hs r hr hsr)
      have h2 : v r - v s ≤ 0 := sub_nonpos.mpr (hv s hs r hr hsr)
      have h12 : (u r - u s) * (v r - v s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 h2
      simpa [mul_assoc] using mul_nonpos_of_nonneg_of_nonpos hww h12
  have hsum_nonpos :
      ∑ r ∈ I, ∑ s ∈ I, w r * w s * (u r - u s) * (v r - v s) ≤ 0 :=
    Finset.sum_nonpos fun r hr => Finset.sum_nonpos fun s hs => hterm r hr s hs
  have hexpand :
      ∑ r ∈ I, ∑ s ∈ I, w r * w s * (u r - u s) * (v r - v s) =
        2 * ((∑ r ∈ I, w r) * (∑ r ∈ I, w r * u r * v r) -
          (∑ r ∈ I, w r * u r) * (∑ r ∈ I, w r * v r)) := by
    have hsplit : ∀ r s : ℕ,
        w r * w s * (u r - u s) * (v r - v s) =
          (w r * u r * v r) * w s + w r * (w s * u s * v s) -
            (w r * u r) * (w s * v s) - (w r * v r) * (w s * u s) := fun r s => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_311217.main := by
  intro n _k m _hk hm A B _hAB hdisj f g hf hg
  set c : ℝ :=
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      successSet m σ = Finset.univ.filter (fun i : Fin n => i.val < m))).card : ℝ)
  have hcard_perm :
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
        c * ((Finset.univ : Finset (Fin n)).powersetCard m).card := by
    have h := sum_perm_eq_const_mul_sum_powersetCard hm (fun _ => (1 : ℝ))
    simpa [c] using h
  have hsum_fg :
      ∑ σ : Equiv.Perm (Fin n), f (successSet m σ ∩ A) * g (successSet m σ ∩ B) =
        c * ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f (M ∩ A) * g (M ∩ B) :=
    sum_perm_eq_const_mul_sum_powersetCard hm (fun M => f (M ∩ A) * g (M ∩ B))
  have hsum_f :
      ∑ σ : Equiv.Perm (Fin n), f (successSet m σ ∩ A) =
        c * ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f (M ∩ A) :=
    sum_perm_eq_const_mul_sum_powersetCard hm (fun M => f (M ∩ A))
  have hsum_g :
      ∑ σ : Equiv.Perm (Fin n), g (successSet m σ ∩ B) =
        c * ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, g (M ∩ B) :=
    sum_perm_eq_const_mul_sum_powersetCard hm (fun M => g (M ∩ B))
  rw [hcard_perm, hsum_fg, hsum_f, hsum_g]
  suffices hpow :
      (((Finset.univ : Finset (Fin n)).powersetCard m).card : ℝ) *
          (∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f (M ∩ A) * g (M ∩ B)) ≤
        (∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f (M ∩ A)) *
        (∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, g (M ∩ B)) by
    have hc2 : 0 ≤ c * c := mul_self_nonneg c
    have hmul := mul_le_mul_of_nonneg_left hpow hc2
    linarith
  have hB : ∀ M : Finset (Fin n), M ∩ B = (M \ A) ∩ B := by
    intro M
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxM, hxB⟩
      exact ⟨⟨hxM, fun hxA => Finset.disjoint_left.mp hdisj hxA hxB⟩, hxB⟩
    · rintro ⟨⟨hxM, _⟩, hxB⟩
      exact ⟨hxM, hxB⟩
  let a : ℕ → ℝ := fun r => ((A.powersetCard r).card : ℝ)
  let b : ℕ → ℝ := fun r => ((Aᶜ.powersetCard (m - r)).card : ℝ)
  let w : ℕ → ℝ := fun r => a r * b r
  let F : ℕ → ℝ := fun r => ∑ X ∈ A.powersetCard r, f X
  let G : ℕ → ℝ := fun r => ∑ Y ∈ Aᶜ.powersetCard (m - r), g (Y ∩ B)
  let uf : ℕ → ℝ := fun r => F r / a r
  let ug : ℕ → ℝ := fun r => G r / b r
  have hF_zero : ∀ r, a r = 0 → F r = 0 := by
    intro r har
    have hcard0 : (A.powersetCard r).card = 0 := Nat.cast_eq_zero.mp har
    rw [Finset.card_eq_zero] at hcard0
    simp [F, hcard0]
  have hG_zero : ∀ r, b r = 0 → G r = 0 := by
    intro r hbr
    have hcard0 : (Aᶜ.powersetCard (m - r)).card = 0 := Nat.cast_eq_zero.mp hbr
    rw [Finset.card_eq_zero] at hcard0
    simp [G, hcard0]
  have hcard_split :
      (((Finset.univ : Finset (Fin n)).powersetCard m).card : ℝ) =
        ∑ r ∈ Finset.range (m + 1), w r := by
    have h := sum_powersetCard_split (m := m) A (fun _ _ => (1 : ℝ))
    simpa [a, b, w] using h
  have hfg_split :
      ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f (M ∩ A) * g (M ∩ B) =
        ∑ r ∈ Finset.range (m + 1), w r * uf r * ug r := by
    have h1 :
        ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f (M ∩ A) * g (M ∩ B) =
          ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f (M ∩ A) * g ((M \ A) ∩ B) :=
      Finset.sum_congr rfl fun M _ => by rw [hB M]
    rw [h1, sum_powersetCard_split (m := m) A (fun X Y => f X * g (Y ∩ B))]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hprod :
        ∑ X ∈ A.powersetCard r, ∑ Y ∈ Aᶜ.powersetCard (m - r), f X * g (Y ∩ B) =
          F r * G r := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, F, G]
    rw [hprod]
    by_cases ha : a r = 0
    · simp [w, ha, hF_zero r ha]
    · by_cases hb : b r = 0
      · simp [w, hb, hG_zero r hb]
      · simp only [w, uf, ug]
        field_simp [ha, hb]
  have hf_split :
      ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f (M ∩ A) =
        ∑ r ∈ Finset.range (m + 1), w r * uf r := by
    rw [sum_powersetCard_split (m := m) A (fun X _ => f X)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hprod :
        ∑ X ∈ A.powersetCard r, ∑ _Y ∈ Aᶜ.powersetCard (m - r), f X = F r * b r := by
      simp [F, b, Finset.sum_mul, mul_comm]
    rw [hprod]
    by_cases ha : a r = 0
    · simp [w, ha, hF_zero r ha]
    · simp only [w, uf]
      field_simp [ha]
  have hg_split :
      ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, g (M ∩ B) =
        ∑ r ∈ Finset.range (m + 1), w r * ug r := by
    have h1 :
        ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, g (M ∩ B) =
          ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, g ((M \ A) ∩ B) :=
      Finset.sum_congr rfl fun M _ => by rw [hB M]
    rw [h1, sum_powersetCard_split (m := m) A (fun _ Y => g (Y ∩ B))]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hprod :
        ∑ _X ∈ A.powersetCard r, ∑ Y ∈ Aᶜ.powersetCard (m - r), g (Y ∩ B) = a r * G r := by
      simp [a, G]
    rw [hprod]
    by_cases hb : b r = 0
    · simp [w, hb, hG_zero r hb]
    · simp only [w, ug]
      field_simp [hb]
  rw [hcard_split, hfg_split, hf_split, hg_split]
  set I : Finset ℕ := (Finset.range (m + 1)).filter (fun r => 0 < w r)
  have hw_nonneg : ∀ r, 0 ≤ w r := fun r => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfilter : ∀ t : ℕ → ℝ,
      ∑ r ∈ Finset.range (m + 1), w r * t r = ∑ r ∈ I, w r * t r := by
    intro t
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun r => 0 < w r)]
    have hzero :
        ∑ r ∈ (Finset.range (m + 1)).filter (fun r => ¬ 0 < w r), w r * t r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hle : w r ≤ 0 := not_lt.mp (Finset.mem_filter.mp hr).2
      have h0 : w r = 0 := le_antisymm hle (hw_nonneg r)
      simp [h0]
    rw [hzero, add_zero]
  have h1 : ∑ r ∈ Finset.range (m + 1), w r = ∑ r ∈ I, w r := by
    simpa using hfilter (fun _ => (1 : ℝ))
  have h2 : ∑ r ∈ Finset.range (m + 1), w r * uf r * ug r = ∑ r ∈ I, w r * uf r * ug r := by
    simpa [mul_assoc] using hfilter (fun r => uf r * ug r)
  have h3 : ∑ r ∈ Finset.range (m + 1), w r * uf r = ∑ r ∈ I, w r * uf r := hfilter uf
  have h4 : ∑ r ∈ Finset.range (m + 1), w r * ug r = ∑ r ∈ I, w r * ug r := hfilter ug
  rw [h1, h2, h3, h4]
  refine chebyshev_weighted I w uf ug (fun r _ => hw_nonneg r) ?_ ?_
  · intro r _ s hs hrs
    have hws : 0 < w s := (Finset.mem_filter.mp hs).2
    have has : 0 < (A.powersetCard s).card := by
      by_contra h0
      have h0' : (A.powersetCard s).card = 0 := by omega
      have hws' : w s = 0 := by
        change ((A.powersetCard s).card : ℝ) * b s = 0
        rw [h0']
        simp
      linarith
    have hsA : s ≤ A.card := by
      rw [Finset.card_powersetCard] at has
      by_contra hlt
      exact absurd (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)) (Nat.ne_of_gt has)
    exact avg_powersetCard_mono A f hf hrs hsA
  · intro r hr s _ hrs
    have hwr : 0 < w r := (Finset.mem_filter.mp hr).2
    have hbr : 0 < (Aᶜ.powersetCard (m - r)).card := by
      by_contra h0
      have h0' : (Aᶜ.powersetCard (m - r)).card = 0 := by omega
      have hwr' : w r = 0 := by
        change a r * ((Aᶜ.powersetCard (m - r)).card : ℝ) = 0
        rw [h0']
        simp
      linarith
    have hrAc : m - r ≤ Aᶜ.card := by
      rw [Finset.card_powersetCard] at hbr
      by_contra hlt
      exact absurd (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)) (Nat.ne_of_gt hbr)
    have hmg : Monotone (fun Y : Finset (Fin n) => g (Y ∩ B)) :=
      fun Y1 Y2 hY => hg (Finset.inter_subset_inter_right hY)
    exact avg_powersetCard_mono Aᶜ (fun Y => g (Y ∩ B)) hmg (Nat.sub_le_sub_left hrs m) hrAc
