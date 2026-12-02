import OMAReductions.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1

-- Step H2 of reduction opg-bounding-the-chromatic-number-of-triangle-free-graphs-with-fixed-maximum-degree.R1 (reductions/opg-bounding-the-chromatic-number-of-triangle-free-graphs-with-fixed-maximum-degree.R1.lean)
-- Credit: @julianibarz

namespace OMA_H2_TriangleFree

open Finset

section LLL

lemma one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    nlinarith [sq_nonneg x]

lemma lopsided_lll {Ω ι : Type*} [DecidableEq Ω] [DecidableEq ι]
    (U : Finset Ω) (hU : U.Nonempty)
    (I : Finset ι) (A : ι → Finset Ω) (Γ : ι → Finset ι)
    (D : ℕ) (hD : 1 ≤ D) (p : ℝ) (hp0 : 0 ≤ p)
    (hΓ_card : ∀ i ∈ I, (Γ i).card ≤ D)
    (hpD : 4 * (D : ℝ) * p ≤ 1)
    (hcond : ∀ i ∈ I, ∀ S ⊆ I, i ∉ S → Disjoint S (Γ i) →
      let F := U \ S.biUnion A
      ((F ∩ A i).card : ℝ) ≤ p * (F.card : ℝ)) :
    ∃ ω ∈ U, ∀ i ∈ I, ω ∉ A i := by
  set x : ℝ := 1 / (2 * (D : ℝ))
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)
  have hx0 : 0 ≤ x := by positivity
  have hx_le_half : x ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hx1 : x ≤ 1 := by linarith
  have h2p_le_x : 2 * p ≤ x := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  let F : Finset ι → Finset Ω := fun S => U \ S.biUnion A
  have hF_mem : ∀ (S : Finset ι) (ω : Ω), ω ∈ F S ↔ ω ∈ U ∧ ∀ j ∈ S, ω ∉ A j := by
    intro S ω
    simp [F]
  have hF_split : ∀ (S : Finset ι) (j : ι),
      (F (insert j S)).card + (F S ∩ A j).card = (F S).card := by
    intro S j
    have hdisj : Disjoint (F (insert j S)) (F S ∩ A j) := by
      rw [Finset.disjoint_left]
      intro ω h1 h2
      have h1' := (hF_mem (insert j S) ω).mp h1
      exact h1'.2 j (mem_insert_self j S) (mem_inter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext ω
    simp only [mem_union, mem_inter, hF_mem, mem_insert, forall_eq_or_imp]
    tauto
  have hmain : ∀ n : ℕ, ∀ S ⊆ I, S.card ≤ n →
      0 < (F S).card ∧
      ∀ i ∈ I, i ∉ S → ((F S ∩ A i).card : ℝ) ≤ x * ((F S).card : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro S hSI hScard
      have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hScard)
      subst hSe
      have hF0 : F ∅ = U := by
        ext ω
        simp [hF_mem]
      refine ⟨?_, ?_⟩
      · rw [hF0]; exact hU.card_pos
      · intro i hi _
        have hc := hcond i hi ∅ (empty_subset I) (notMem_empty i) (disjoint_empty_left _)
        have hFnonneg : (0 : ℝ) ≤ ((F ∅).card : ℝ) := Nat.cast_nonneg _
        nlinarith
    | succ n ih =>
      intro S hSI hScard
      have hpos : 0 < (F S).card := by
        by_cases hSe : S = ∅
        · subst hSe
          have hF0 : F ∅ = U := by ext ω; simp [hF_mem]
          rw [hF0]; exact hU.card_pos
        · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
          set S' := S.erase j
          have hS'I : S' ⊆ I := (erase_subset j S).trans hSI
          have hS'card : S'.card ≤ n := by
            have hce : S'.card = S.card - 1 := card_erase_of_mem hj
            omega
          have ⟨hS'pos, hS'bound⟩ := ih S' hS'I hS'card
          have hjb := hS'bound j (hSI hj) (notMem_erase j S)
          have hins : insert j S' = S := insert_erase hj
          have hsp := hF_split S' j
          rw [hins] at hsp
          have hspR : ((F S).card : ℝ) + ((F S' ∩ A j).card : ℝ) = ((F S').card : ℝ) := by
            exact_mod_cast hsp
          have hS'posR : (0 : ℝ) < ((F S').card : ℝ) := by exact_mod_cast hS'pos
          have hFSposR : (0 : ℝ) < ((F S).card : ℝ) := by nlinarith
          exact_mod_cast hFSposR
      refine ⟨hpos, ?_⟩
      intro i hi hiS
      set S1 := S ∩ Γ i
      set S2 := S \ Γ i
      have hS2I : S2 ⊆ I := sdiff_subset.trans hSI
      have hiS2 : i ∉ S2 := fun h => hiS (sdiff_subset h)
      have hdisj : Disjoint S2 (Γ i) := disjoint_sdiff_self_left
      have hS_eq : S1 ∪ S2 = S := by
        ext z
        simp only [S1, S2, mem_union, mem_inter, mem_sdiff]
        tauto
      have hdisj12 : Disjoint S1 S2 := disjoint_of_subset_left inter_subset_right disjoint_sdiff_self_right
      have hsub : F S ∩ A i ⊆ F S2 ∩ A i := by
        intro ω hω
        simp only [mem_inter, hF_mem] at hω ⊢
        exact ⟨⟨hω.1.1, fun j hj => hω.1.2 j (sdiff_subset hj)⟩, hω.2⟩
      have hnum : ((F S ∩ A i).card : ℝ) ≤ p * ((F S2).card : ℝ) := by
        have h1 : ((F S ∩ A i).card : ℝ) ≤ ((F S2 ∩ A i).card : ℝ) := by
          exact_mod_cast card_le_card hsub
        exact h1.trans (hcond i hi S2 hS2I hiS2 hdisj)
      have hden : (1 - x) ^ S1.card * ((F S2).card : ℝ) ≤ ((F (S1 ∪ S2)).card : ℝ) := by
        have hstep : ∀ T ⊆ S1, (1 - x) ^ T.card * ((F S2).card : ℝ) ≤ ((F (T ∪ S2)).card : ℝ) := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            intro _; simp
          | @insert j T' hjT' ihT =>
            intro hTS1
            have hjS1 : j ∈ S1 := hTS1 (mem_insert_self j T')
            have hT'S1 : T' ⊆ S1 := (subset_insert j T').trans hTS1
            have hIH := ihT hT'S1
            have hj_not_T'S2 : j ∉ T' ∪ S2 := by
              intro hmem
              rcases mem_union.mp hmem with h1 | h2
              · exact hjT' h1
              · exact Finset.disjoint_left.mp hdisj12 hjS1 h2
            have hT'S2_sub_S : T' ∪ S2 ⊆ S := by
              rw [← hS_eq]
              exact union_subset_union_left hT'S1
            have hT'S2_card : (T' ∪ S2).card ≤ n := by
              have hjS : j ∈ S := inter_subset_left hjS1
              have hss : T' ∪ S2 ⊂ S := by
                refine Finset.ssubset_iff_subset_ne.mpr ⟨hT'S2_sub_S, ?_⟩
                intro heq
                rw [heq] at hj_not_T'S2
                exact hj_not_T'S2 hjS
              have hlt := card_lt_card hss
              omega
            have hT'S2_I : T' ∪ S2 ⊆ I := hT'S2_sub_S.trans hSI
            have hjb := (ih (T' ∪ S2) hT'S2_I hT'S2_card).2 j (hSI (inter_subset_left hjS1)) hj_not_T'S2
            have hsp := hF_split (T' ∪ S2) j
            have hspR : ((F (insert j (T' ∪ S2))).card : ℝ) +
                ((F (T' ∪ S2) ∩ A j).card : ℝ) = ((F (T' ∪ S2)).card : ℝ) := by
              exact_mod_cast hsp
            rw [insert_union, card_insert_of_notMem hjT', pow_succ']
            have h1 : (1 - x) * ((F (T' ∪ S2)).card : ℝ) ≤ ((F (insert j (T' ∪ S2))).card : ℝ) := by
              linarith
            have h2 : (1 - x) * ((1 - x) ^ T'.card * ((F S2).card : ℝ)) ≤
                (1 - x) * ((F (T' ∪ S2)).card : ℝ) :=
              mul_le_mul_of_nonneg_left hIH (by linarith)
            linarith
        exact hstep S1 (Subset.refl S1)
      rw [hS_eq] at hden
      have hS1_le_D : S1.card ≤ D :=
        (card_le_card inter_subset_right).trans (hΓ_card i hi)
      have hbern : (1 / 2 : ℝ) ≤ (1 - x) ^ S1.card := by
        have hb := one_sub_mul_le_pow_real hx1 S1.card
        have hS1R : (S1.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hS1_le_D
        have hmul : (S1.card : ℝ) * x ≤ (D : ℝ) * x := mul_le_mul_of_nonneg_right hS1R hx0
        have hDx : (D : ℝ) * x = 1 / 2 := by
          dsimp [x]
          field_simp
        linarith
      have hFS2_nonneg : (0 : ℝ) ≤ ((F S2).card : ℝ) := Nat.cast_nonneg _
      have hFS2_le : ((F S2).card : ℝ) ≤ 2 * ((F S).card : ℝ) := by
        have : (1 / 2 : ℝ) * ((F S2).card : ℝ) ≤ (1 - x) ^ S1.card * ((F S2).card : ℝ) :=
          mul_le_mul_of_nonneg_right hbern hFS2_nonneg
        linarith
      have hp_mul : p * ((F S2).card : ℝ) ≤ 2 * p * ((F S).card : ℝ) := by
        nlinarith
      have hx_mul : 2 * p * ((F S).card : ℝ) ≤ x * ((F S).card : ℝ) :=
        mul_le_mul_of_nonneg_right h2p_le_x (Nat.cast_nonneg _)
      linarith
  have hIpos := (hmain I.card I (Subset.refl I) (le_refl _)).1
  obtain ⟨ω, hω⟩ := Finset.card_pos.mp hIpos
  exact ⟨ω, ((hF_mem I ω).mp hω).1, ((hF_mem I ω).mp hω).2⟩

end LLL

section ProdSpace

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

def prodSpace (N : Finset V) (S : V → Finset α) (base : V → α) : Finset (V → α) :=
  Finset.univ.filter (fun φ => (∀ u ∈ N, φ u ∈ S u) ∧ (∀ u, u ∉ N → φ u = base u))

lemma mem_prodSpace {N : Finset V} {S : V → Finset α} {base φ : V → α} :
    φ ∈ prodSpace N S base ↔ (∀ u ∈ N, φ u ∈ S u) ∧ (∀ u, u ∉ N → φ u = base u) := by
  simp [prodSpace]

lemma prodSpace_empty (S : V → Finset α) (base : V → α) :
    prodSpace (∅ : Finset V) S base = {base} := by
  ext φ
  simp [mem_prodSpace, funext_iff]

lemma prodSpace_insert_injOn {N : Finset V} {S : V → Finset α} {base : V → α}
    {a : V} (ha : a ∉ N) :
    Set.InjOn (fun p : (V → α) × α => Function.update p.1 a p.2)
      (↑(prodSpace N S base ×ˢ S a) : Set ((V → α) × α)) := by
  rintro ⟨ψ₁, c₁⟩ h₁ ⟨ψ₂, c₂⟩ h₂ heq
  simp only [coe_product, Set.mem_prod, mem_coe, mem_prodSpace] at h₁ h₂
  have hc : c₁ = c₂ := by
    have := congrFun heq a
    simpa using this
  have hψ : ψ₁ = ψ₂ := by
    funext u
    by_cases hu : u = a
    · rw [hu, h₁.1.2 a ha, h₂.1.2 a ha]
    · have := congrFun heq u
      simpa [Function.update_of_ne hu] using this
  exact Prod.ext hψ hc

lemma prodSpace_insert {N : Finset V} {S : V → Finset α} {base : V → α}
    {a : V} (ha : a ∉ N) :
    prodSpace (insert a N) S base =
      (prodSpace N S base ×ˢ S a).image (fun p => Function.update p.1 a p.2) := by
  ext φ
  simp only [mem_prodSpace, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Function.update φ a (base a), φ a, ⟨⟨?_, ?_⟩, h1 a (mem_insert_self a N)⟩, ?_⟩
    · intro u hu
      have hua : u ≠ a := fun h => ha (h ▸ hu)
      rw [Function.update_of_ne hua]
      exact h1 u (mem_insert_of_mem hu)
    · intro u hu
      by_cases hua : u = a
      · subst hua; simp
      · rw [Function.update_of_ne hua]
        exact h2 u (by simp [hua, hu])
    · funext u
      by_cases hua : u = a
      · subst hua; simp
      · simp [Function.update_of_ne hua]
  · rintro ⟨ψ, c, ⟨⟨hψ1, hψ2⟩, hc⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | huN
      · simpa using hc
      · have hua : u ≠ a := fun h => ha (h ▸ huN)
        rw [Function.update_of_ne hua]
        exact hψ1 u huN
    · intro u hu
      have hua : u ≠ a := fun h => hu (h ▸ mem_insert_self a N)
      have huN : u ∉ N := fun h => hu (mem_insert_of_mem h)
      rw [Function.update_of_ne hua]
      exact hψ2 u huN

lemma sum_prodSpace_insert {β : Type*} [AddCommMonoid β]
    {N : Finset V} {S : V → Finset α} {base : V → α}
    {a : V} (ha : a ∉ N) (F : (V → α) → β) :
    ∑ φ ∈ prodSpace (insert a N) S base, F φ =
      ∑ ψ ∈ prodSpace N S base, ∑ c ∈ S a, F (Function.update ψ a c) := by
  rw [prodSpace_insert ha, sum_image (prodSpace_insert_injOn ha), sum_product]

lemma card_prodSpace_insert {N : Finset V} {S : V → Finset α} {base : V → α}
    {a : V} (ha : a ∉ N) :
    (prodSpace (insert a N) S base).card = (prodSpace N S base).card * (S a).card := by
  rw [prodSpace_insert ha, card_image_of_injOn (prodSpace_insert_injOn ha), card_product]

lemma card_prodSpace (N : Finset V) (S : V → Finset α) (base : V → α) :
    (prodSpace N S base).card = ∏ u ∈ N, (S u).card := by
  induction N using Finset.induction_on with
  | empty => simp [prodSpace_empty]
  | @insert a N ha ih =>
    rw [card_prodSpace_insert ha, prod_insert ha, ih, mul_comm]

lemma card_prodSpace_pos {N : Finset V} {S : V → Finset α} {base : V → α}
    (hS : ∀ u ∈ N, (S u).Nonempty) :
    0 < (prodSpace N S base).card := by
  rw [card_prodSpace]
  exact Finset.prod_pos (fun u hu => (hS u hu).card_pos)

lemma avg_prodSpace_insert {N : Finset V} {S : V → Finset α} {base : V → α}
    {a : V} (ha : a ∉ N) (f : (V → α) → ℝ) :
    (∑ φ ∈ prodSpace (insert a N) S base, f φ) / ((prodSpace (insert a N) S base).card : ℝ) =
      (∑ ψ ∈ prodSpace N S base, (∑ c ∈ S a, f (Function.update ψ a c)) / ((S a).card : ℝ)) /
        ((prodSpace N S base).card : ℝ) := by
  simp only [sum_prodSpace_insert ha, card_prodSpace_insert ha, Nat.cast_mul]
  rw [← Finset.sum_div, div_div, mul_comm ((S a).card : ℝ)]

lemma exp_le_one_add_add_sq {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2
  linarith

lemma mcdiarmid_mgf (N : Finset V) (S : V → Finset α) (base : V → α)
    (hS : ∀ u ∈ N, (S u).Nonempty)
    (f : (V → α) → ℝ)
    (hf : ∀ φ ∈ prodSpace N S base, ∀ u ∈ N, ∀ c ∈ S u,
      |f (Function.update φ u c) - f φ| ≤ 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑ φ ∈ prodSpace N S base,
        Real.exp (s * ((∑ ψ ∈ prodSpace N S base, f ψ) / ((prodSpace N S base).card : ℝ) - f φ))) /
      ((prodSpace N S base).card : ℝ)
      ≤ Real.exp (s ^ 2 * (N.card : ℝ)) := by
  induction N using Finset.induction_on generalizing f with
  | empty =>
    simp [prodSpace_empty]
  | @insert a N ha ih =>
    have hSa_ne : (S a).Nonempty := hS a (mem_insert_self a N)
    have hSa_pos : (0 : ℝ) < ((S a).card : ℝ) := by exact_mod_cast hSa_ne.card_pos
    have hSN : ∀ u ∈ N, (S u).Nonempty := fun u hu => hS u (mem_insert_of_mem hu)
    have hP_pos : (0 : ℝ) < ((prodSpace N S base).card : ℝ) := by
      exact_mod_cast card_prodSpace_pos hSN
    let g : (V → α) → ℝ := fun ψ => (∑ c ∈ S a, f (Function.update ψ a c)) / ((S a).card : ℝ)
    have hg_lip : ∀ ψ ∈ prodSpace N S base, ∀ u ∈ N, ∀ d ∈ S u,
        |g (Function.update ψ u d) - g ψ| ≤ 1 := by
      intro ψ hψ u hu d hd
      have hua : u ≠ a := fun h => ha (h ▸ hu)
      have hdiff : g (Function.update ψ u d) - g ψ =
          (∑ c ∈ S a, (f (Function.update (Function.update ψ a c) u d) - f (Function.update ψ a c))) /
            ((S a).card : ℝ) := by
        dsimp only [g]
        rw [← sub_div, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Function.update_comm hua]
      rw [hdiff, abs_div, abs_of_pos hSa_pos, div_le_one hSa_pos]
      calc |∑ c ∈ S a, (f (Function.update (Function.update ψ a c) u d) - f (Function.update ψ a c))|
          ≤ ∑ c ∈ S a, |f (Function.update (Function.update ψ a c) u d) - f (Function.update ψ a c)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c ∈ S a, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun c hc => ?_)
            have hmem : Function.update ψ a c ∈ prodSpace (insert a N) S base := by
              rw [prodSpace_insert ha]
              exact mem_image.mpr ⟨(ψ, c), mem_product.mpr ⟨hψ, hc⟩, rfl⟩
            exact hf _ hmem u (mem_insert_of_mem hu) d hd
        _ = ((S a).card : ℝ) := by simp
    have hμ : (∑ φ ∈ prodSpace (insert a N) S base, f φ) / ((prodSpace (insert a N) S base).card : ℝ) =
        (∑ ψ ∈ prodSpace N S base, g ψ) / ((prodSpace N S base).card : ℝ) :=
      avg_prodSpace_insert ha f
    have hinner : ∀ ψ ∈ prodSpace N S base,
        (∑ c ∈ S a, Real.exp (s * (g ψ - f (Function.update ψ a c)))) / ((S a).card : ℝ)
          ≤ Real.exp (s ^ 2) := by
      intro ψ hψ
      have hbound_c : ∀ c ∈ S a,
          Real.exp (s * (g ψ - f (Function.update ψ a c)))
            ≤ 1 + s * (g ψ - f (Function.update ψ a c)) + s ^ 2 := by
        intro c hc
        have hmem : Function.update ψ a c ∈ prodSpace (insert a N) S base := by
          rw [prodSpace_insert ha]
          exact mem_image.mpr ⟨(ψ, c), mem_product.mpr ⟨hψ, hc⟩, rfl⟩
        have hdiff_abs : |g ψ - f (Function.update ψ a c)| ≤ 1 := by
          have h1 : g ψ - f (Function.update ψ a c) =
              (∑ c' ∈ S a, (f (Function.update ψ a c') - f (Function.update ψ a c))) /
                ((S a).card : ℝ) := by
            dsimp only [g]
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
              mul_div_cancel_left₀ _ (ne_of_gt hSa_pos)]
          rw [h1, abs_div, abs_of_pos hSa_pos, div_le_one hSa_pos]
          calc |∑ c' ∈ S a, (f (Function.update ψ a c') - f (Function.update ψ a c))|
              ≤ ∑ c' ∈ S a, |f (Function.update ψ a c') - f (Function.update ψ a c)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _c' ∈ S a, (1 : ℝ) := by
                refine Finset.sum_le_sum (fun c' hc' => ?_)
                have hupd : Function.update (Function.update ψ a c) a c' = Function.update ψ a c' :=
                  Function.update_idem c c' ψ
                rw [← hupd]
                exact hf _ hmem a (mem_insert_self a N) c' hc'
            _ = ((S a).card : ℝ) := by simp
        have hst_abs : |s * (g ψ - f (Function.update ψ a c))| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hs0]
          nlinarith
        have hexp := exp_le_one_add_add_sq hst_abs
        have hsq : (s * (g ψ - f (Function.update ψ a c))) ^ 2 ≤ s ^ 2 := by
          have hle1 : (g ψ - f (Function.update ψ a c)) ^ 2 ≤ 1 := by
            rw [← sq_abs]
            nlinarith [abs_nonneg (g ψ - f (Function.update ψ a c))]
          rw [mul_pow]
          nlinarith [sq_nonneg s]
        linarith
      have hsum_zero : ∑ c ∈ S a, (g ψ - f (Function.update ψ a c)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        dsimp only [g]
        rw [mul_div_cancel₀ _ (ne_of_gt hSa_pos), sub_self]
      have hsum_le : ∑ c ∈ S a, Real.exp (s * (g ψ - f (Function.update ψ a c)))
          ≤ ((S a).card : ℝ) * (1 + s ^ 2) := by
        calc ∑ c ∈ S a, Real.exp (s * (g ψ - f (Function.update ψ a c)))
            ≤ ∑ c ∈ S a, (1 + s * (g ψ - f (Function.update ψ a c)) + s ^ 2) :=
              Finset.sum_le_sum hbound_c
          _ = ∑ _c ∈ S a, (1 + s ^ 2) + s * ∑ c ∈ S a, (g ψ - f (Function.update ψ a c)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun c _ => by ring)
          _ = ((S a).card : ℝ) * (1 + s ^ 2) := by
              rw [hsum_zero, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      calc (∑ c ∈ S a, Real.exp (s * (g ψ - f (Function.update ψ a c)))) / ((S a).card : ℝ)
          ≤ (((S a).card : ℝ) * (1 + s ^ 2)) / ((S a).card : ℝ) :=
            div_le_div_of_nonneg_right hsum_le (le_of_lt hSa_pos)
        _ = 1 + s ^ 2 := mul_div_cancel_left₀ _ (ne_of_gt hSa_pos)
        _ ≤ Real.exp (s ^ 2) := by linarith [Real.add_one_le_exp (s ^ 2)]
    rw [avg_prodSpace_insert ha, hμ]
    calc (∑ ψ ∈ prodSpace N S base,
            (∑ c ∈ S a, Real.exp (s * ((∑ χ ∈ prodSpace N S base, g χ) / ((prodSpace N S base).card : ℝ) -
              f (Function.update ψ a c)))) / ((S a).card : ℝ)) / ((prodSpace N S base).card : ℝ)
        = (∑ ψ ∈ prodSpace N S base,
            Real.exp (s * ((∑ χ ∈ prodSpace N S base, g χ) / ((prodSpace N S base).card : ℝ) - g ψ)) *
              ((∑ c ∈ S a, Real.exp (s * (g ψ - f (Function.update ψ a c)))) / ((S a).card : ℝ))) /
            ((prodSpace N S base).card : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl (fun ψ _ => ?_)
          rw [← mul_div_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ (∑ ψ ∈ prodSpace N S base,
            Real.exp (s * ((∑ χ ∈ prodSpace N S base, g χ) / ((prodSpace N S base).card : ℝ) - g ψ)) *
              Real.exp (s ^ 2)) / ((prodSpace N S base).card : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hP_pos)
          refine Finset.sum_le_sum (fun ψ hψ => ?_)
          exact mul_le_mul_of_nonneg_left (hinner ψ hψ) (le_of_lt (Real.exp_pos _))
      _ = ((∑ ψ ∈ prodSpace N S base,
            Real.exp (s * ((∑ χ ∈ prodSpace N S base, g χ) / ((prodSpace N S base).card : ℝ) - g ψ))) /
            ((prodSpace N S base).card : ℝ)) * Real.exp (s ^ 2) := by
          rw [← Finset.sum_mul, mul_div_right_comm]
      _ ≤ Real.exp (s ^ 2 * (N.card : ℝ)) * Real.exp (s ^ 2) :=
          mul_le_mul_of_nonneg_right (ih hSN g hg_lip) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (s ^ 2 * ((insert a N).card : ℝ)) := by
          rw [← Real.exp_add, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
          congr 1
          ring

lemma mcdiarmid_lower_tail (N : Finset V) (S : V → Finset α) (base : V → α)
    (hS : ∀ u ∈ N, (S u).Nonempty)
    (f : (V → α) → ℝ)
    (hf : ∀ φ ∈ prodSpace N S base, ∀ u ∈ N, ∀ c ∈ S u,
      |f (Function.update φ u c) - f φ| ≤ 1)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let P := prodSpace N S base
    let μ := (∑ ψ ∈ P, f ψ) / (P.card : ℝ)
    ((P.filter (fun φ => f φ ≤ μ - t)).card : ℝ)
      ≤ Real.exp (s ^ 2 * (N.card : ℝ) - s * t) * (P.card : ℝ) := by
  intro P μ
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast card_prodSpace_pos hS
  have hmgf := mcdiarmid_mgf N S base hS f hf hs0 hs1
  have hsum_le : ∑ φ ∈ P, Real.exp (s * (μ - f φ)) ≤ Real.exp (s ^ 2 * (N.card : ℝ)) * (P.card : ℝ) := by
    rwa [div_le_iff₀ hP_pos] at hmgf
  have hfilt : ((P.filter (fun φ => f φ ≤ μ - t)).card : ℝ) * Real.exp (s * t)
      ≤ ∑ φ ∈ P, Real.exp (s * (μ - f φ)) := by
    calc ((P.filter (fun φ => f φ ≤ μ - t)).card : ℝ) * Real.exp (s * t)
        = ∑ _φ ∈ P.filter (fun φ => f φ ≤ μ - t), Real.exp (s * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ φ ∈ P.filter (fun φ => f φ ≤ μ - t), Real.exp (s * (μ - f φ)) := by
          refine Finset.sum_le_sum (fun φ hφ => ?_)
          have hle : f φ ≤ μ - t := (mem_filter.mp hφ).2
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hs0)
      _ ≤ ∑ φ ∈ P, Real.exp (s * (μ - f φ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_of_lt (Real.exp_pos _))
  have h1 : ((P.filter (fun φ => f φ ≤ μ - t)).card : ℝ) * Real.exp (s * t)
      ≤ Real.exp (s ^ 2 * (N.card : ℝ)) * (P.card : ℝ) := hfilt.trans hsum_le
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-(s * t))))
  have hcancel : Real.exp (s * t) * Real.exp (-(s * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcombine : Real.exp (s ^ 2 * (N.card : ℝ)) * (P.card : ℝ) * Real.exp (-(s * t))
      = Real.exp (s ^ 2 * (N.card : ℝ) - s * t) * (P.card : ℝ) := by
    rw [mul_right_comm, ← Real.exp_add, sub_eq_add_neg]
  linarith [show ((P.filter (fun φ => f φ ≤ μ - t)).card : ℝ) * Real.exp (s * t) * Real.exp (-(s * t))
      = ((P.filter (fun φ => f φ ≤ μ - t)).card : ℝ) by rw [mul_assoc, hcancel, mul_one]]

end ProdSpace

section ColorBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma exp_jensen_fin {q : ℕ} (hq : 0 < q) (x : Fin q → ℝ) :
    (q : ℝ) * Real.exp ((∑ c : Fin q, x c) / (q : ℝ)) ≤ ∑ c : Fin q, Real.exp (x c) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set m : ℝ := (∑ c : Fin q, x c) / (q : ℝ)
  have hsum : (q : ℝ) ≤ ∑ c : Fin q, Real.exp (x c - m) := by
    calc (q : ℝ)
        = ∑ c : Fin q, (1 + (x c - m)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          dsimp only [m]
          rw [mul_div_cancel₀ _ (ne_of_gt hqpos), sub_self, add_zero]
      _ ≤ ∑ c : Fin q, Real.exp (x c - m) := by
          refine Finset.sum_le_sum (fun c _ => ?_)
          linarith [Real.add_one_le_exp (x c - m)]
  have hmul := mul_le_mul_of_nonneg_right hsum (le_of_lt (Real.exp_pos m))
  rw [Finset.sum_mul] at hmul
  have heq : ∑ c : Fin q, Real.exp (x c - m) * Real.exp m = ∑ c : Fin q, Real.exp (x c) := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [← Real.exp_add, sub_add_cancel]
  linarith

def availSet {q : ℕ} (N : Finset V) (φ : V → Option (Fin q)) : Finset (Fin q) :=
  Finset.univ.filter (fun c => ∀ u ∈ N, φ u ≠ some c)

def blankSet {q : ℕ} (N : Finset V) (φ : V → Option (Fin q)) : Finset V :=
  N.filter (fun u => φ u = none)

lemma avail_avg_ge {q : ℕ} (hq : 0 < q) (N : Finset V)
    (A : V → Finset (Fin q)) (base : V → Option (Fin q)) :
    let S : V → Finset (Option (Fin q)) := fun u => insert none ((A u).image some)
    (q : ℝ) * Real.exp (-((N.card : ℝ) / (q : ℝ)))
      ≤ (∑ φ ∈ prodSpace N S base, ((availSet N φ).card : ℝ)) / ((prodSpace N S base).card : ℝ) := by
  intro S
  have hS_ne : ∀ u ∈ N, (S u).Nonempty := fun u _ => ⟨none, mem_insert_self _ _⟩
  have hS_card : ∀ u, (S u).card = (A u).card + 1 := by
    intro u
    have hnone : (none : Option (Fin q)) ∉ (A u).image some := by simp
    rw [card_insert_of_notMem hnone, card_image_of_injective _ (Option.some_injective (Fin q))]
  have hfilter_eq : ∀ c : Fin q,
      (prodSpace N S base).filter (fun φ => ∀ u ∈ N, φ u ≠ some c)
        = prodSpace N (fun u => (S u).erase (some c)) base := by
    intro c
    ext φ
    simp only [mem_filter, mem_prodSpace, mem_erase]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun u hu => ⟨h3 u hu, h1 u hu⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun u hu => (h1 u hu).2, h2⟩, fun u hu => (h1 u hu).1⟩
  have hdouble : (∑ φ ∈ prodSpace N S base, ((availSet N φ).card : ℝ))
      = ∑ c : Fin q, (((prodSpace N S base).filter (fun φ => ∀ u ∈ N, φ u ≠ some c)).card : ℝ) := by
    have hnat : ∑ φ ∈ prodSpace N S base, (availSet N φ).card
        = ∑ c : Fin q, ((prodSpace N S base).filter (fun φ => ∀ u ∈ N, φ u ≠ some c)).card := by
      simp only [availSet, card_filter]
      rw [Finset.sum_comm]
    exact_mod_cast hnat
  let w : V → Fin q → ℝ := fun u c => if c ∈ A u then 1 / ((A u).card : ℝ) else 0
  have hcolor_lb : ∀ c : Fin q,
      Real.exp (-(∑ u ∈ N, w u c))
        ≤ (((prodSpace N S base).filter (fun φ => ∀ u ∈ N, φ u ≠ some c)).card : ℝ) /
            ((prodSpace N S base).card : ℝ) := by
    intro c
    rw [hfilter_eq c, card_prodSpace, card_prodSpace, Nat.cast_prod, Nat.cast_prod,
      ← Finset.prod_div_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun u _ => le_of_lt (Real.exp_pos _)) (fun u _ => ?_)
    by_cases hc : c ∈ A u
    · have hmem : some c ∈ S u := mem_insert_of_mem (mem_image_of_mem some hc)
      have hcard_er : ((S u).erase (some c)).card = (A u).card := by
        rw [card_erase_of_mem hmem, hS_card u, Nat.add_sub_cancel]
      have hl_pos : (0 : ℝ) < ((A u).card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨c, hc⟩)
      rw [hcard_er, hS_card u]
      dsimp only [w]
      rw [if_pos hc]
      have h1 : 1 + 1 / ((A u).card : ℝ) ≤ Real.exp (1 / ((A u).card : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / ((A u).card : ℝ))]
      have h2 : (((A u).card + 1 : ℕ) : ℝ) / ((A u).card : ℝ) = 1 + 1 / ((A u).card : ℝ) := by
        push_cast
        field_simp
      rw [← h2] at h1
      rw [Real.exp_neg]
      have h3 : ((((A u).card + 1 : ℕ) : ℝ) / ((A u).card : ℝ))⁻¹ =
          ((A u).card : ℝ) / (((A u).card + 1 : ℕ) : ℝ) := inv_div _ _
      rw [← h3]
      exact inv_anti₀ (by positivity) h1
    · have hnotmem : some c ∉ S u := by simp [S, hc]
      rw [erase_eq_of_notMem hnotmem]
      dsimp only [w]
      rw [if_neg hc, neg_zero, Real.exp_zero]
      have hpos : ((S u).card : ℝ) ≠ 0 := by
        rw [hS_card u]; positivity
      rw [div_self hpos]
  have hsum_w : ∑ c : Fin q, ∑ u ∈ N, w u c ≤ (N.card : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ u ∈ N, ∑ c : Fin q, w u c
        ≤ ∑ _u ∈ N, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun u _ => ?_)
          dsimp only [w]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfilt : (Finset.univ.filter (fun c => c ∈ A u)) = A u := by
            ext c; simp
          rw [hfilt]
          by_cases he : (A u).card = 0
          · simp [he]
          · have hne : ((A u).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he
            rw [mul_one_div_cancel hne]
      _ = (N.card : ℝ) := by simp
  rw [hdouble, Finset.sum_div]
  calc (q : ℝ) * Real.exp (-((N.card : ℝ) / (q : ℝ)))
      ≤ (q : ℝ) * Real.exp ((∑ c : Fin q, -(∑ u ∈ N, w u c)) / (q : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg q)
        rw [Finset.sum_neg_distrib, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right hsum_w (Nat.cast_nonneg q))
    _ ≤ ∑ c : Fin q, Real.exp (-(∑ u ∈ N, w u c)) := exp_jensen_fin hq _
    _ ≤ ∑ c : Fin q, (((prodSpace N S base).filter (fun φ => ∀ u ∈ N, φ u ≠ some c)).card : ℝ) /
          ((prodSpace N S base).card : ℝ) := Finset.sum_le_sum (fun c _ => hcolor_lb c)

lemma blanks_tail_nat {q : ℕ} (N : Finset V) (S : V → Finset (Option (Fin q)))
    (base : V → Option (Fin q)) (L M : ℕ)
    (hS : ∀ u ∈ N, none ∈ S u ∧ M ≤ (S u).card) :
    ((prodSpace N S base).filter (fun φ => L ≤ (blankSet N φ).card)).card * L.choose 4 * M ^ 4
      ≤ N.card.choose 4 * (prodSpace N S base).card := by
  set P := prodSpace N S base
  have hsubset_card : ∀ T ∈ N.powersetCard 4,
      (P.filter (fun φ => T ⊆ blankSet N φ)).card * M ^ 4 ≤ P.card := by
    intro T hT
    have hTN : T ⊆ N := (mem_powersetCard.mp hT).1
    have hTcard : T.card = 4 := (mem_powersetCard.mp hT).2
    have hfeq : P.filter (fun φ => T ⊆ blankSet N φ) =
        prodSpace N (fun u => if u ∈ T then {none} else S u) base := by
      ext φ
      simp only [P, mem_filter, mem_prodSpace, blankSet, Finset.subset_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨fun u hu => ?_, h2⟩
        by_cases huT : u ∈ T
        · rw [if_pos huT, mem_singleton]
          exact (h3 huT).2
        · rw [if_neg huT]
          exact h1 u hu
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun u hu => ?_, h2⟩, fun u huT => ?_⟩
        · by_cases huT : u ∈ T
          · have hφu := h1 u hu
            rw [if_pos huT, mem_singleton] at hφu
            rw [hφu]
            exact (hS u hu).1
          · have hφu := h1 u hu
            rwa [if_neg huT] at hφu
        · have huN : u ∈ N := hTN huT
          have hφu := h1 u huN
          rw [if_pos huT, mem_singleton] at hφu
          exact ⟨huN, hφu⟩
    rw [hfeq, card_prodSpace, card_prodSpace]
    have hprod_split : (∏ u ∈ N, (if u ∈ T then ({none} : Finset (Option (Fin q))) else S u).card)
        * (∏ u ∈ T, (S u).card) = ∏ u ∈ N, (S u).card := by
      have h1 : ∏ u ∈ N, (if u ∈ T then ({none} : Finset (Option (Fin q))) else S u).card
          = ∏ u ∈ N \ T, (S u).card := by
        rw [← Finset.prod_sdiff hTN]
        have hT1 : ∏ u ∈ T, (if u ∈ T then ({none} : Finset (Option (Fin q))) else S u).card = 1 := by
          refine Finset.prod_eq_one (fun u hu => ?_)
          simp [hu]
        have hNT : ∏ u ∈ N \ T, (if u ∈ T then ({none} : Finset (Option (Fin q))) else S u).card
            = ∏ u ∈ N \ T, (S u).card := by
          refine Finset.prod_congr rfl (fun u hu => ?_)
          simp [(mem_sdiff.mp hu).2]
        rw [hT1, hNT, mul_one]
      rw [h1, Finset.prod_sdiff hTN]
    have hM4 : M ^ 4 ≤ ∏ u ∈ T, (S u).card := by
      calc M ^ 4 = M ^ T.card := by rw [hTcard]
        _ = ∏ _u ∈ T, M := by rw [Finset.prod_const]
        _ ≤ ∏ u ∈ T, (S u).card := Finset.prod_le_prod' (fun u hu => (hS u (hTN hu)).2)
    calc (∏ u ∈ N, (if u ∈ T then ({none} : Finset (Option (Fin q))) else S u).card) * M ^ 4
        ≤ (∏ u ∈ N, (if u ∈ T then ({none} : Finset (Option (Fin q))) else S u).card) *
            ∏ u ∈ T, (S u).card := Nat.mul_le_mul_left _ hM4
      _ = ∏ u ∈ N, (S u).card := hprod_split
  have hdouble : ∑ φ ∈ P, (blankSet N φ).card.choose 4
      = ∑ T ∈ N.powersetCard 4, (P.filter (fun φ => T ⊆ blankSet N φ)).card := by
    have h1 : ∀ φ ∈ P, (blankSet N φ).card.choose 4 =
        ((N.powersetCard 4).filter (fun T => T ⊆ blankSet N φ)).card := by
      intro φ _
      rw [← Finset.card_powersetCard]
      congr 1
      ext T
      simp only [mem_powersetCard, mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1.trans (filter_subset _ _), h2⟩, h1⟩
      · rintro ⟨⟨_, h2⟩, h1⟩
        exact ⟨h1, h2⟩
    calc ∑ φ ∈ P, (blankSet N φ).card.choose 4
        = ∑ φ ∈ P, ((N.powersetCard 4).filter (fun T => T ⊆ blankSet N φ)).card :=
          Finset.sum_congr rfl h1
      _ = ∑ φ ∈ P, ∑ T ∈ N.powersetCard 4, if T ⊆ blankSet N φ then 1 else 0 := by
          refine Finset.sum_congr rfl (fun φ _ => ?_)
          rw [card_filter]
      _ = ∑ T ∈ N.powersetCard 4, ∑ φ ∈ P, if T ⊆ blankSet N φ then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ T ∈ N.powersetCard 4, (P.filter (fun φ => T ⊆ blankSet N φ)).card := by
          refine Finset.sum_congr rfl (fun T _ => ?_)
          rw [card_filter]
  calc (P.filter (fun φ => L ≤ (blankSet N φ).card)).card * L.choose 4 * M ^ 4
      = (∑ _φ ∈ P.filter (fun φ => L ≤ (blankSet N φ).card), L.choose 4) * M ^ 4 := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (∑ φ ∈ P.filter (fun φ => L ≤ (blankSet N φ).card), (blankSet N φ).card.choose 4) * M ^ 4 := by
        refine Nat.mul_le_mul_right _ (Finset.sum_le_sum (fun φ hφ => ?_))
        exact Nat.choose_le_choose 4 (mem_filter.mp hφ).2
    _ ≤ (∑ φ ∈ P, (blankSet N φ).card.choose 4) * M ^ 4 := by
        refine Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset (filter_subset _ _))
    _ = ∑ T ∈ N.powersetCard 4, (P.filter (fun φ => T ⊆ blankSet N φ)).card * M ^ 4 := by
        rw [hdouble, Finset.sum_mul]
    _ ≤ ∑ _T ∈ N.powersetCard 4, P.card := Finset.sum_le_sum hsubset_card
    _ = N.card.choose 4 * P.card := by
        rw [Finset.sum_const, card_powersetCard, smul_eq_mul]

end ColorBounds

section GraphAndFibers

variable {V : Type*} [DecidableEq V]

def IsPartialColoring (G : SimpleGraph V) {q : ℕ} (φ : V → Option (Fin q)) : Prop :=
  ∀ u v, G.Adj u v → ∀ c : Fin q, φ u = some c → φ v ≠ some c

def restr {q : ℕ} (N : Finset V) (φ : V → Option (Fin q)) : V → Option (Fin q) :=
  fun u => if u ∈ N then none else φ u

lemma restr_isPartialColoring (G : SimpleGraph V) {q : ℕ} (N : Finset V)
    {φ : V → Option (Fin q)} (hφ : IsPartialColoring G φ) :
    IsPartialColoring G (restr N φ) := by
  intro x y hxy c hxc hyc
  dsimp only [restr] at hxc hyc
  split_ifs at hxc hyc
  exact hφ x y hxy c hxc hyc

lemma not_adj_of_cliqueFree3 {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {v u w : V} (hu : G.Adj v u) (hw : G.Adj v w) : ¬ G.Adj u w := by
  intro huw
  have hcl : G.IsNClique 3 {v, u, w} := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hu
      · exact hw
      · exact hu.symm
      · exact (hxy rfl).elim
      · exact huw
      · exact hw.symm
      · exact huw.symm
      · exact (hxy rfl).elim
    · have hvu : v ≠ u := hu.ne
      have hvw : v ≠ w := hw.ne
      have huw' : u ≠ w := huw.ne
      rw [card_insert_of_notMem (by simp [hvu, hvw]), card_insert_of_notMem (by simp [huw']),
        card_singleton]
  exact hcf {v, u, w} hcl

variable [Fintype V]

instance (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (φ : V → Option (Fin q)) :
    Decidable (IsPartialColoring G φ) := by
  unfold IsPartialColoring
  infer_instance

def partialColorings (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Finset (V → Option (Fin q)) :=
  Finset.univ.filter (fun φ => IsPartialColoring G φ)

lemma partialColorings_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    (partialColorings G q).Nonempty := by
  refine ⟨fun _ => none, ?_⟩
  rw [partialColorings, mem_filter]
  exact ⟨mem_univ _, fun _ _ _ _ h => by cases h⟩

def availG (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (v : V) (φ : V → Option (Fin q)) :
    Finset (Fin q) :=
  availSet (G.neighborFinset v) φ

def blanksG (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (v : V) (φ : V → Option (Fin q)) :
    Finset V :=
  blankSet (G.neighborFinset v) φ

lemma availG_eq_of_eq_on_nbhd (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (u : V) {φ ψ : V → Option (Fin q)}
    (heq : ∀ w ∈ G.neighborFinset u, φ w = ψ w) :
    availG G u φ = availG G u ψ := by
  ext c
  simp only [availG, availSet, mem_filter, mem_univ, true_and]
  constructor <;> intro h w hw
  · rw [← heq w hw]; exact h w hw
  · rw [heq w hw]; exact h w hw

end GraphAndFibers

section BlanksEq

variable {V : Type*} [Fintype V]

lemma blanksG_eq_of_eq_on_nbhd (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (u : V) {φ ψ : V → Option (Fin q)}
    (heq : ∀ w ∈ G.neighborFinset u, φ w = ψ w) :
    blankSet (G.neighborFinset u) φ = blankSet (G.neighborFinset u) ψ := by
  ext w
  simp only [blankSet, mem_filter]
  constructor <;> rintro ⟨hw, h⟩
  · exact ⟨hw, by rwa [← heq w hw]⟩
  · exact ⟨hw, by rwa [heq w hw]⟩

end BlanksEq

section GraphAndFibers2

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma greedy_extend (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} :
    ∀ n : ℕ, ∀ φ : V → Option (Fin q),
      IsPartialColoring G φ →
      (Finset.univ.filter (fun v => φ v = none)).card ≤ n →
      (∀ v : V, (blanksG G v φ).card < (availG G v φ).card) →
      G.Colorable q := by
  intro n
  induction n with
  | zero =>
    intro φ hφ hcard _
    have hall : ∀ v : V, (φ v).isSome := by
      intro v
      cases h : φ v with
      | some c => rfl
      | none =>
        have hmem : v ∈ Finset.univ.filter (fun v => φ v = none) := by simp [h]
        have hpos : 0 < (Finset.univ.filter (fun v => φ v = none)).card :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
    refine ⟨SimpleGraph.Coloring.mk (fun v => (φ v).get (hall v)) ?_⟩
    intro u v huv heq
    have hu : φ u = some ((φ u).get (hall u)) := (Option.some_get (hall u)).symm
    have hv : φ v = some ((φ v).get (hall v)) := (Option.some_get (hall v)).symm
    rw [heq] at hu
    exact hφ u v huv _ hu hv
  | succ n ih =>
    intro φ hφ hcard hgood
    by_cases hU : (Finset.univ.filter (fun v => φ v = none)) = ∅
    · exact ih φ hφ (by simp [hU]) hgood
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hU
      have hv_none : φ v = none := (mem_filter.mp hv).2
      have havail_ne : (availG G v φ).Nonempty := by
        have := hgood v
        exact Finset.card_pos.mp (by omega)
      obtain ⟨c, hc⟩ := havail_ne
      have hc_spec : ∀ u ∈ G.neighborFinset v, φ u ≠ some c := (mem_filter.mp hc).2
      set φ' : V → Option (Fin q) := Function.update φ v (some c)
      have hφ' : IsPartialColoring G φ' := by
        intro x y hxy d hxd hyd
        by_cases hxv : x = v
        · subst hxv
          have hy_ne : y ≠ x := hxy.ne'
          simp only [φ', Function.update_self, Option.some.injEq] at hxd
          subst hxd
          dsimp only [φ'] at hyd
          rw [Function.update_of_ne hy_ne] at hyd
          exact hc_spec y ((G.mem_neighborFinset x y).mpr hxy) hyd
        · by_cases hyv : y = v
          · subst hyv
            simp only [φ', Function.update_self, Option.some.injEq] at hyd
            subst hyd
            dsimp only [φ'] at hxd
            rw [Function.update_of_ne hxv] at hxd
            exact hc_spec x ((G.mem_neighborFinset y x).mpr hxy.symm) hxd
          · dsimp only [φ'] at hxd hyd
            rw [Function.update_of_ne hxv] at hxd
            rw [Function.update_of_ne hyv] at hyd
            exact hφ x y hxy d hxd hyd
      have hcard' : (Finset.univ.filter (fun u => φ' u = none)).card ≤ n := by
        have hfeq : Finset.univ.filter (fun u => φ' u = none) =
            (Finset.univ.filter (fun u => φ u = none)).erase v := by
          ext u
          by_cases huv : u = v
          · subst huv; simp [φ']
          · simp [φ', huv]
        rw [hfeq, card_erase_of_mem hv]
        omega
      have hgood' : ∀ w : V, (blanksG G w φ').card < (availG G w φ').card := by
        intro w
        by_cases hwv : G.Adj w v
        · have hv_in_blanks : v ∈ blanksG G w φ := by
            simp [blanksG, blankSet, G.mem_neighborFinset, hwv, hv_none]
          have hblanks_eq : blanksG G w φ' = (blanksG G w φ).erase v := by
            ext u
            by_cases huv : u = v
            · subst huv; simp [blanksG, blankSet, φ']
            · simp [blanksG, blankSet, φ', huv]
          have havail_sub : (availG G w φ).erase c ⊆ availG G w φ' := by
            intro d hd
            have hdc : d ≠ c := (mem_erase.mp hd).1
            have hd_av : ∀ u ∈ G.neighborFinset w, φ u ≠ some d :=
              (mem_filter.mp (mem_erase.mp hd).2).2
            refine mem_filter.mpr ⟨mem_univ d, fun u hu => ?_⟩
            by_cases huv : u = v
            · subst huv
              simp [φ', hdc.symm]
            · dsimp only [φ']
              rw [Function.update_of_ne huv]
              exact hd_av u hu
          have hbc : (blanksG G w φ').card = (blanksG G w φ).card - 1 := by
            rw [hblanks_eq, card_erase_of_mem hv_in_blanks]
          have hbc_pos : 0 < (blanksG G w φ).card := Finset.card_pos.mpr ⟨v, hv_in_blanks⟩
          have hac : (availG G w φ).card - 1 ≤ (availG G w φ').card := by
            calc (availG G w φ).card - 1
                ≤ ((availG G w φ).erase c).card := Finset.pred_card_le_card_erase
              _ ≤ (availG G w φ').card := Finset.card_le_card havail_sub
          have hgw := hgood w
          omega
        · have hne : ∀ u ∈ G.neighborFinset w, φ' u = φ u := by
            intro u hu
            have huv : u ≠ v := fun h => hwv (h ▸ (G.mem_neighborFinset w u).mp hu)
            dsimp only [φ']
            exact Function.update_of_ne huv _ _
          have hbl : blanksG G w φ' = blanksG G w φ := blanksG_eq_of_eq_on_nbhd G w hne
          rw [hbl, availG_eq_of_eq_on_nbhd G w hne]
          exact hgood w
      exact ih φ' hφ' hcard' hgood'

lemma availG_lip (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (v : V) (φ : V → Option (Fin q)) (u : V) (c : Option (Fin q)) :
    |((availG G v (Function.update φ u c)).card : ℝ) - ((availG G v φ).card : ℝ)| ≤ 1 := by
  have h1 : ∀ (ψ₁ ψ₂ : V → Option (Fin q)), (∀ w ≠ u, ψ₁ w = ψ₂ w) →
      (availG G v ψ₁).card ≤ (availG G v ψ₂).card + 1 := by
    intro ψ₁ ψ₂ heq
    cases hψ2u : ψ₂ u with
    | none =>
      have hsub : availG G v ψ₁ ⊆ availG G v ψ₂ := by
        intro d hd
        refine mem_filter.mpr ⟨mem_univ d, fun w hw => ?_⟩
        by_cases hwu : w = u
        · subst hwu; simp [hψ2u]
        · rw [← heq w hwu]
          exact (mem_filter.mp hd).2 w hw
      exact (Finset.card_le_card hsub).trans (Nat.le_succ _)
    | some c2 =>
      have hsub : (availG G v ψ₁).erase c2 ⊆ availG G v ψ₂ := by
        intro d hd
        have hdc : d ≠ c2 := (mem_erase.mp hd).1
        have hd1 := (mem_filter.mp (mem_erase.mp hd).2).2
        refine mem_filter.mpr ⟨mem_univ d, fun w hw => ?_⟩
        by_cases hwu : w = u
        · subst hwu; simp [hψ2u, hdc.symm]
        · rw [← heq w hwu]
          exact hd1 w hw
      have hcard_er : (availG G v ψ₁).card - 1 ≤ ((availG G v ψ₁).erase c2).card :=
        Finset.pred_card_le_card_erase
      have hle := Finset.card_le_card hsub
      omega
  have ha := h1 (Function.update φ u c) φ (fun w hw => Function.update_of_ne hw _ _)
  have hb := h1 φ (Function.update φ u c) (fun w hw => (Function.update_of_ne hw _ _).symm)
  rw [abs_le]
  constructor
  · have : ((availG G v φ).card : ℝ) ≤ ((availG G v (Function.update φ u c)).card : ℝ) + 1 := by
      exact_mod_cast hb
    linarith
  · have : ((availG G v (Function.update φ u c)).card : ℝ) ≤ ((availG G v φ).card : ℝ) + 1 := by
      exact_mod_cast ha
    linarith

lemma fiber_eq_prodSpace (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {q : ℕ} (v : V) {base : V → Option (Fin q)}
    (hbase_pc : IsPartialColoring G base)
    (hbase_none : ∀ u ∈ G.neighborFinset v, base u = none) :
    let N := G.neighborFinset v
    let S : V → Finset (Option (Fin q)) := fun u => insert none ((availG G u base).image some)
    (partialColorings G q).filter (fun φ => restr N φ = base) = prodSpace N S base := by
  intro N S
  ext φ
  simp only [partialColorings, prodSpace, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hφ, hrestr⟩
    have hout : ∀ u, u ∉ N → φ u = base u := by
      intro u hu
      have := congrFun hrestr u
      simpa [restr, hu] using this
    refine ⟨?_, hout⟩
    intro u hu
    cases hφu : φ u with
    | none => exact mem_insert_self _ _
    | some c =>
      refine mem_insert_of_mem (mem_image.mpr ⟨c, ?_, rfl⟩)
      refine mem_filter.mpr ⟨mem_univ c, fun w hw => ?_⟩
      have hw_not_N : w ∉ N := by
        intro hwN
        exact not_adj_of_cliqueFree3 hcf ((G.mem_neighborFinset v u).mp hu)
          ((G.mem_neighborFinset v w).mp hwN) ((G.mem_neighborFinset u w).mp hw)
      rw [← hout w hw_not_N]
      exact hφ u w ((G.mem_neighborFinset u w).mp hw) c hφu
  · rintro ⟨hin, hout⟩
    refine ⟨?_, ?_⟩
    · intro x y hxy c hxc hyc
      by_cases hxN : x ∈ N
      · have hyN : y ∉ N := fun hyN =>
          not_adj_of_cliqueFree3 hcf ((G.mem_neighborFinset v x).mp hxN)
            ((G.mem_neighborFinset v y).mp hyN) hxy
        have hxS := hin x hxN
        rw [hxc] at hxS
        have hc_av : c ∈ availG G x base := by
          simp only [S, mem_insert, mem_image, reduceCtorEq, false_or, Option.some.injEq,
            exists_eq_right] at hxS
          exact hxS
        have hy_base : base y = some c := by rw [← hout y hyN, hyc]
        exact (mem_filter.mp hc_av).2 y ((G.mem_neighborFinset x y).mpr hxy) hy_base
      · by_cases hyN : y ∈ N
        · have hyS := hin y hyN
          rw [hyc] at hyS
          have hc_av : c ∈ availG G y base := by
            simp only [S, mem_insert, mem_image, reduceCtorEq, false_or, Option.some.injEq,
              exists_eq_right] at hyS
            exact hyS
          exact (mem_filter.mp hc_av).2 x ((G.mem_neighborFinset y x).mpr hxy.symm)
            (by rw [← hout x hxN, hxc])
        · rw [hout x hxN] at hxc
          rw [hout y hyN] at hyc
          exact hbase_pc x y hxy c hxc hyc
    · funext u
      dsimp only [restr]
      by_cases hu : u ∈ N
      · rw [if_pos hu, hbase_none u hu]
      · rw [if_neg hu, hout u hu]

lemma fiberwise_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F E : Finset α) (f : α → β) (p : ℝ)
    (hfib : ∀ b ∈ F.image f,
      (((F.filter (fun x => f x = b)).filter (fun x => x ∈ E)).card : ℝ)
        ≤ p * ((F.filter (fun x => f x = b)).card : ℝ)) :
    ((F.filter (fun x => x ∈ E)).card : ℝ) ≤ p * (F.card : ℝ) := by
  have h1 : F.card = ∑ b ∈ F.image f, (F.filter (fun x => f x = b)).card :=
    Finset.card_eq_sum_card_image f F
  have h2 : (F.filter (fun x => x ∈ E)).card =
      ∑ b ∈ F.image f, ((F.filter (fun x => f x = b)).filter (fun x => x ∈ E)).card := by
    have hmap : (F.filter (fun x => x ∈ E)).image f ⊆ F.image f :=
      Finset.image_subset_image (filter_subset _ _)
    rw [Finset.card_eq_sum_card_image f (F.filter (fun x => x ∈ E))]
    have hzero : ∀ b ∈ F.image f, b ∉ (F.filter (fun x => x ∈ E)).image f →
        ((F.filter (fun x => x ∈ E)).filter (fun x => f x = b)).card = 0 := by
      intro b _ hb
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hfx
      exact hb (mem_image.mpr ⟨x, hx, hfx⟩)
    rw [Finset.sum_subset hmap hzero]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    congr 1
    ext x
    simp only [mem_filter]
    tauto
  have h1R : (F.card : ℝ) = ∑ b ∈ F.image f, ((F.filter (fun x => f x = b)).card : ℝ) := by
    exact_mod_cast h1
  have h2R : ((F.filter (fun x => x ∈ E)).card : ℝ) =
      ∑ b ∈ F.image f, (((F.filter (fun x => f x = b)).filter (fun x => x ∈ E)).card : ℝ) := by
    exact_mod_cast h2
  rw [h1R, h2R, Finset.mul_sum]
  exact Finset.sum_le_sum hfib

def supportG (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (b : Bool) : Finset V :=
  match b with
  | false => G.neighborFinset v
  | true => G.neighborFinset v ∪ (G.neighborFinset v).biUnion (fun u => G.neighborFinset u)

def depNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset (V × Bool) :=
  (Finset.univ : Finset (V × Bool)).filter (fun p => ¬ Disjoint (supportG G p.1 p.2) (G.neighborFinset v))

lemma depNbhd_card_le (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (depNbhd G v).card ≤ 2 * (G.maxDegree ^ 2 + G.maxDegree ^ 3) := by
  let W : Finset V := (G.neighborFinset v).biUnion (fun z =>
    G.neighborFinset z ∪ (G.neighborFinset z).biUnion (fun y => G.neighborFinset y))
  have hsub : depNbhd G v ⊆ W ×ˢ (Finset.univ : Finset Bool) := by
    intro ⟨w, b⟩ hp
    simp only [depNbhd, mem_filter, mem_univ, true_and, Finset.not_disjoint_iff] at hp
    obtain ⟨z, hz1, hz2⟩ := hp
    refine mem_product.mpr ⟨?_, mem_univ b⟩
    refine mem_biUnion.mpr ⟨z, hz2, ?_⟩
    cases b with
    | false =>
      simp only [supportG] at hz1
      exact mem_union_left _ ((G.mem_neighborFinset z w).mpr ((G.mem_neighborFinset w z).mp hz1).symm)
    | true =>
      simp only [supportG, mem_union, mem_biUnion] at hz1
      rcases hz1 with h1 | ⟨y, hy1, hy2⟩
      · exact mem_union_left _ ((G.mem_neighborFinset z w).mpr ((G.mem_neighborFinset w z).mp h1).symm)
      · refine mem_union_right _ (mem_biUnion.mpr ⟨y, ?_, ?_⟩)
        · exact (G.mem_neighborFinset z y).mpr ((G.mem_neighborFinset y z).mp hy2).symm
        · exact (G.mem_neighborFinset y w).mpr ((G.mem_neighborFinset w y).mp hy1).symm
  have hW_card : W.card ≤ G.maxDegree ^ 2 + G.maxDegree ^ 3 := by
    have hdeg : ∀ x : V, (G.neighborFinset x).card ≤ G.maxDegree := by
      intro x
      rw [G.card_neighborFinset_eq_degree]
      exact G.degree_le_maxDegree x
    calc W.card
        ≤ ∑ z ∈ G.neighborFinset v,
            (G.neighborFinset z ∪ (G.neighborFinset z).biUnion (fun y => G.neighborFinset y)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ G.neighborFinset v, (G.maxDegree + G.maxDegree ^ 2) := by
          refine Finset.sum_le_sum (fun z _ => ?_)
          calc (G.neighborFinset z ∪ (G.neighborFinset z).biUnion (fun y => G.neighborFinset y)).card
              ≤ (G.neighborFinset z).card +
                  ((G.neighborFinset z).biUnion (fun y => G.neighborFinset y)).card :=
                Finset.card_union_le _ _
            _ ≤ G.maxDegree + ∑ y ∈ G.neighborFinset z, (G.neighborFinset y).card :=
                Nat.add_le_add (hdeg z) Finset.card_biUnion_le
            _ ≤ G.maxDegree + ∑ _y ∈ G.neighborFinset z, G.maxDegree :=
                Nat.add_le_add_left (Finset.sum_le_sum (fun y _ => hdeg y)) _
            _ = G.maxDegree + (G.neighborFinset z).card * G.maxDegree := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ G.maxDegree + G.maxDegree * G.maxDegree :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ (hdeg z)) _
            _ = G.maxDegree + G.maxDegree ^ 2 := by ring
      _ = (G.neighborFinset v).card * (G.maxDegree + G.maxDegree ^ 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ G.maxDegree * (G.maxDegree + G.maxDegree ^ 2) :=
          Nat.mul_le_mul_right _ (hdeg v)
      _ = G.maxDegree ^ 2 + G.maxDegree ^ 3 := by ring
  calc (depNbhd G v).card
      ≤ (W ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_le_card hsub
    _ = W.card * 2 := by rw [card_product, card_univ, Fintype.card_bool]
    _ = 2 * W.card := mul_comm _ _
    _ ≤ 2 * (G.maxDegree ^ 2 + G.maxDegree ^ 3) := Nat.mul_le_mul_left 2 hW_card

end GraphAndFibers2

section Numerical

lemma exp_neg_two_ge : (1 / 9 : ℝ) ≤ Real.exp (-2 : ℝ) := by
  have he1 : Real.exp (1 : ℝ) ≤ 3 := by
    have h := exp_le_one_add_add_sq (t := (1 : ℝ)) (by norm_num)
    linarith
  have he2 : Real.exp (2 : ℝ) ≤ 9 := by
    have h2 : Real.exp (2 : ℝ) = Real.exp (1 : ℝ) * Real.exp (1 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos (1 : ℝ)]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos (2 : ℝ)) he2

lemma exp_neg_div_le {Δ : ℕ} (hΔ30 : 10 ^ 30 ≤ Δ) :
    Real.exp (-((Δ : ℝ) / 5184)) ≤ 1 / (16 * (Δ : ℝ) ^ 3) := by
  have hΔR : (10 ^ 30 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ30
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by linarith
  have hx : 0 ≤ (Δ : ℝ) / 5184 := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hx 5
  have hterm : ((Δ : ℝ) / 5184) ^ 4 / ((4 : ℕ).factorial : ℝ) ≤
      ∑ i ∈ Finset.range 5, ((Δ : ℝ) / 5184) ^ i / (i.factorial : ℝ) := by
    have h4mem : (4 : ℕ) ∈ Finset.range 5 := by simp
    exact Finset.single_le_sum (f := fun i => ((Δ : ℝ) / 5184) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) h4mem
  have hexp_lb : ((Δ : ℝ) / 5184) ^ 4 / 24 ≤ Real.exp ((Δ : ℝ) / 5184) := by
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [← hfac]
    exact hterm.trans hsum
  have h16 : 16 * (Δ : ℝ) ^ 3 ≤ ((Δ : ℝ) / 5184) ^ 4 / 24 := by
    have hconst : (16 : ℝ) * 24 * 5184 ^ 4 ≤ (Δ : ℝ) := by
      have : (16 : ℝ) * 24 * 5184 ^ 4 ≤ (10 ^ 30 : ℝ) := by norm_num
      linarith
    have hΔ3_pos : (0 : ℝ) ≤ (Δ : ℝ) ^ 3 := by positivity
    have hmul : 16 * 24 * 5184 ^ 4 * (Δ : ℝ) ^ 3 ≤ (Δ : ℝ) * (Δ : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hconst hΔ3_pos
    have hdiv : (0 : ℝ) < 5184 ^ 4 * 24 := by positivity
    rw [div_pow, div_div, le_div_iff₀ hdiv]
    linarith [show (Δ : ℝ) * (Δ : ℝ) ^ 3 = (Δ : ℝ) ^ 4 by ring]
  have hle : 16 * (Δ : ℝ) ^ 3 ≤ Real.exp ((Δ : ℝ) / 5184) := h16.trans hexp_lb
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) hle

lemma nat_choose4_eq (k : ℕ) : k.choose 4 * 24 = k * (k - 1) * (k - 2) * (k - 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 4
  have hfac : Nat.factorial 4 = 24 := by decide
  rw [hfac, mul_comm] at h
  rw [← h]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  ring

lemma nat_choose4_bound {Δ d : ℕ} (hΔ30 : 10 ^ 30 ≤ Δ) (hd : d ≤ Δ) :
    16 * Δ ^ 3 * d.choose 4 ≤ (Δ / 36).choose 4 * (Δ / 36 + 1) ^ 4 := by
  set L := Δ / 36
  have hL3 : Δ ≤ 40 * (L - 3) := by omega
  have hL1 : Δ ≤ 36 * (L + 1) := by omega
  have hch_d : d.choose 4 * 24 ≤ Δ ^ 4 := by
    rw [nat_choose4_eq]
    have h1 : d ≤ Δ := hd
    have h2 : d - 1 ≤ Δ := by omega
    have h3 : d - 2 ≤ Δ := by omega
    have h4 : d - 3 ≤ Δ := by omega
    calc d * (d - 1) * (d - 2) * (d - 3)
        ≤ Δ * Δ * Δ * Δ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      _ = Δ ^ 4 := by ring
  have hch_L : (L - 3) ^ 4 ≤ L.choose 4 * 24 := by
    rw [nat_choose4_eq]
    have h1 : L - 3 ≤ L := by omega
    have h2 : L - 3 ≤ L - 1 := by omega
    have h3 : L - 3 ≤ L - 2 := by omega
    calc (L - 3) ^ 4
        = (L - 3) * (L - 3) * (L - 3) * (L - 3) := by ring
      _ ≤ L * (L - 1) * (L - 2) * (L - 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) (le_refl _)
  have hC : 16 * 40 ^ 4 * 36 ^ 4 ≤ Δ := by
    have : 16 * 40 ^ 4 * 36 ^ 4 ≤ 10 ^ 30 := by norm_num
    omega
  have hbig : 16 * 40 ^ 4 * 36 ^ 4 * Δ ^ 7 ≤ Δ ^ 8 := by
    calc 16 * 40 ^ 4 * 36 ^ 4 * Δ ^ 7
        ≤ Δ * Δ ^ 7 := Nat.mul_le_mul_right _ hC
      _ = Δ ^ 8 := by ring
  have hlhs : (16 * Δ ^ 3 * d.choose 4) * (24 * 40 ^ 4 * 36 ^ 4) ≤ 16 * 40 ^ 4 * 36 ^ 4 * Δ ^ 7 := by
    calc (16 * Δ ^ 3 * d.choose 4) * (24 * 40 ^ 4 * 36 ^ 4)
        = 16 * 40 ^ 4 * 36 ^ 4 * Δ ^ 3 * (d.choose 4 * 24) := by ring
      _ ≤ 16 * 40 ^ 4 * 36 ^ 4 * Δ ^ 3 * Δ ^ 4 := Nat.mul_le_mul_left _ hch_d
      _ = 16 * 40 ^ 4 * 36 ^ 4 * Δ ^ 7 := by ring
  have hrhs : Δ ^ 8 ≤ (L.choose 4 * (L + 1) ^ 4) * (24 * 40 ^ 4 * 36 ^ 4) := by
    calc Δ ^ 8
        = Δ ^ 4 * Δ ^ 4 := by ring
      _ ≤ (40 * (L - 3)) ^ 4 * (36 * (L + 1)) ^ 4 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hL3 4) (Nat.pow_le_pow_left hL1 4)
      _ = (L - 3) ^ 4 * ((L + 1) ^ 4 * (40 ^ 4 * 36 ^ 4)) := by ring
      _ ≤ (L.choose 4 * 24) * ((L + 1) ^ 4 * (40 ^ 4 * 36 ^ 4)) := Nat.mul_le_mul_right _ hch_L
      _ = (L.choose 4 * (L + 1) ^ 4) * (24 * 40 ^ 4 * 36 ^ 4) := by ring
  have htot := (hlhs.trans hbig).trans hrhs
  exact Nat.le_of_mul_le_mul_right htot (by positivity)

lemma ten_pow_30_le_1000 : 10 ^ 30 ≤ 10 ^ 1000 :=
  Nat.pow_le_pow_right (Nat.zero_lt_succ 9) (by omega)

end Numerical

section FiberBounds

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma fiber_bound_avail (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ30 : 10 ^ 30 ≤ G.maxDegree) (v : V)
    (base : V → Option (Fin ((G.maxDegree + 1) / 2))) :
    let Δ := G.maxDegree
    let q := (Δ + 1) / 2
    let L := Δ / 36
    let N := G.neighborFinset v
    let S_base : V → Finset (Option (Fin q)) := fun u => insert none ((availG G u base).image some)
    let P := prodSpace N S_base base
    ((P.filter (fun φ => (availG G v φ).card < L)).card : ℝ)
      ≤ (1 / (16 * (Δ : ℝ) ^ 3)) * (P.card : ℝ) := by
  intro Δ q L N S_base P
  have hq_pos : 0 < q := by omega
  have hΔ_le_2q : Δ ≤ 2 * q := by omega
  have hN_le : N.card ≤ Δ := by
    change (G.neighborFinset v).card ≤ G.maxDegree
    rw [G.card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree v
  have hS_ne : ∀ u ∈ N, (S_base u).Nonempty := fun u _ => ⟨none, mem_insert_self _ _⟩
  let f : (V → Option (Fin q)) → ℝ := fun φ => ((availG G v φ).card : ℝ)
  set μ : ℝ := (∑ φ ∈ P, f φ) / (P.card : ℝ)
  have hμ_lb : (Δ : ℝ) / 18 ≤ μ := by
    have havg := avail_avg_ge hq_pos N (fun u => availG G u base) base
    have hN_div : ((N.card : ℝ) / (q : ℝ)) ≤ 2 := by
      have hNR : (N.card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hN_le
      have h2qR : (Δ : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hΔ_le_2q
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      rw [div_le_iff₀ hqR]
      linarith
    have hexp_ge : (1 / 9 : ℝ) ≤ Real.exp (-((N.card : ℝ) / (q : ℝ))) :=
      exp_neg_two_ge.trans (Real.exp_le_exp.mpr (by linarith))
    have hq_ge : (Δ : ℝ) / 2 ≤ (q : ℝ) := by
      have h2qR : (Δ : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hΔ_le_2q
      linarith
    have h1 : (Δ : ℝ) / 18 ≤ (q : ℝ) * Real.exp (-((N.card : ℝ) / (q : ℝ))) := by
      calc (Δ : ℝ) / 18 = ((Δ : ℝ) / 2) * (1 / 9) := by ring
        _ ≤ (q : ℝ) * Real.exp (-((N.card : ℝ) / (q : ℝ))) :=
            mul_le_mul hq_ge hexp_ge (by norm_num) (Nat.cast_nonneg q)
    exact h1.trans havg
  have hsub : P.filter (fun φ => (availG G v φ).card < L) ⊆
      P.filter (fun φ => f φ ≤ μ - (Δ : ℝ) / 36) := by
    intro φ hφ
    have hφP : φ ∈ P := (mem_filter.mp hφ).1
    have hlt : (availG G v φ).card < L := (mem_filter.mp hφ).2
    refine mem_filter.mpr ⟨hφP, ?_⟩
    have hLR : (L : ℝ) ≤ (Δ : ℝ) / 36 := by
      have hnat : 36 * L ≤ Δ := Nat.mul_div_le Δ 36
      have hnatR : (36 : ℝ) * (L : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hnat
      linarith
    have hf_lt : f φ < (L : ℝ) := by dsimp only [f]; exact_mod_cast hlt
    linarith
  have hcard_le : ((P.filter (fun φ => (availG G v φ).card < L)).card : ℝ) ≤
      ((P.filter (fun φ => f φ ≤ μ - (Δ : ℝ) / 36)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hlip : ∀ φ ∈ P, ∀ u ∈ N, ∀ c ∈ S_base u,
      |f (Function.update φ u c) - f φ| ≤ 1 :=
    fun φ _ u _ c _ => availG_lip G v φ u c
  have hmc := mcdiarmid_lower_tail N S_base base hS_ne f hlip
    (s := (1 / 72 : ℝ)) (t := (Δ : ℝ) / 36) (by norm_num) (by norm_num)
  have hexp_arg : (1 / 72 : ℝ) ^ 2 * (N.card : ℝ) - (1 / 72 : ℝ) * ((Δ : ℝ) / 36) ≤
      -((Δ : ℝ) / 5184) := by
    have hNR : (N.card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hN_le
    nlinarith
  have hexp_le : Real.exp ((1 / 72 : ℝ) ^ 2 * (N.card : ℝ) - (1 / 72 : ℝ) * ((Δ : ℝ) / 36)) ≤
      1 / (16 * (Δ : ℝ) ^ 3) :=
    (Real.exp_le_exp.mpr hexp_arg).trans (exp_neg_div_le hΔ30)
  have hP_nonneg : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
  exact hcard_le.trans (hmc.trans (mul_le_mul_of_nonneg_right hexp_le hP_nonneg))

lemma fiber_bound_blanks (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hΔ30 : 10 ^ 30 ≤ G.maxDegree) (v : V)
    (base : V → Option (Fin ((G.maxDegree + 1) / 2))) :
    let Δ := G.maxDegree
    let q := (Δ + 1) / 2
    let L := Δ / 36
    let N := G.neighborFinset v
    let S_base : V → Finset (Option (Fin q)) := fun u => insert none ((availG G u base).image some)
    let P := prodSpace N S_base base
    ((P.filter (fun φ => L ≤ (blanksG G v φ).card ∧
        ∀ u ∈ N, L ≤ (availG G u φ).card)).card : ℝ)
      ≤ (1 / (16 * (Δ : ℝ) ^ 3)) * (P.card : ℝ) := by
  intro Δ q L N S_base P
  have hΔ1 : 1 ≤ Δ := by omega
  have hL_ge4 : 4 ≤ L := by omega
  have hN_le : N.card ≤ Δ := by
    change (G.neighborFinset v).card ≤ G.maxDegree
    rw [G.card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree v
  have hΔposR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hΔ1)
  have hav_const : ∀ φ ∈ P, ∀ u ∈ N, availG G u φ = availG G u base := by
    intro φ hφ u hu
    refine availG_eq_of_eq_on_nbhd G u (fun w hw => ?_)
    have hw_not_N : w ∉ N := fun hwN =>
      not_adj_of_cliqueFree3 hcf ((G.mem_neighborFinset v u).mp hu)
        ((G.mem_neighborFinset v w).mp hwN) ((G.mem_neighborFinset u w).mp hw)
    exact (mem_prodSpace.mp hφ).2 w hw_not_N
  by_cases hall : ∀ u ∈ N, L ≤ (availG G u base).card
  · have hS_bound : ∀ u ∈ N, none ∈ S_base u ∧ L + 1 ≤ (S_base u).card := by
      intro u hu
      refine ⟨mem_insert_self _ _, ?_⟩
      have hnone : (none : Option (Fin q)) ∉ (availG G u base).image some := by simp
      rw [card_insert_of_notMem hnone, card_image_of_injective _ (Option.some_injective (Fin q))]
      have := hall u hu
      omega
    have hsub : P.filter (fun φ => L ≤ (blanksG G v φ).card ∧ ∀ u ∈ N, L ≤ (availG G u φ).card) ⊆
        P.filter (fun φ => L ≤ (blankSet N φ).card) := by
      intro φ hφ
      refine mem_filter.mpr ⟨(mem_filter.mp hφ).1, (mem_filter.mp hφ).2.1⟩
    have hbt := blanks_tail_nat N S_base base L (L + 1) hS_bound
    have hch_b := nat_choose4_bound hΔ30 hN_le
    have hLch_pos : 0 < L.choose 4 := Nat.choose_pos hL_ge4
    have hdenom_pos : 0 < L.choose 4 * (L + 1) ^ 4 := Nat.mul_pos hLch_pos (by positivity)
    set E := P.filter (fun φ => L ≤ (blanksG G v φ).card ∧ ∀ u ∈ N, L ≤ (availG G u φ).card)
    have hnat_bound : 16 * Δ ^ 3 * E.card ≤ P.card := by
      have h1 : E.card * (L.choose 4 * (L + 1) ^ 4) ≤ N.card.choose 4 * P.card := by
        calc E.card * (L.choose 4 * (L + 1) ^ 4)
            ≤ (P.filter (fun φ => L ≤ (blankSet N φ).card)).card * (L.choose 4 * (L + 1) ^ 4) :=
              Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
          _ = (P.filter (fun φ => L ≤ (blankSet N φ).card)).card * L.choose 4 * (L + 1) ^ 4 := by ring
          _ ≤ N.card.choose 4 * P.card := hbt
      have h2 : (16 * Δ ^ 3 * E.card) * (L.choose 4 * (L + 1) ^ 4) ≤
          P.card * (L.choose 4 * (L + 1) ^ 4) := by
        calc (16 * Δ ^ 3 * E.card) * (L.choose 4 * (L + 1) ^ 4)
            = 16 * Δ ^ 3 * (E.card * (L.choose 4 * (L + 1) ^ 4)) := by ring
          _ ≤ 16 * Δ ^ 3 * (N.card.choose 4 * P.card) := Nat.mul_le_mul_left _ h1
          _ = (16 * Δ ^ 3 * N.card.choose 4) * P.card := by ring
          _ ≤ (L.choose 4 * (L + 1) ^ 4) * P.card := Nat.mul_le_mul_right _ hch_b
          _ = P.card * (L.choose 4 * (L + 1) ^ 4) := mul_comm _ _
      exact Nat.le_of_mul_le_mul_right h2 hdenom_pos
    have hreal : (16 * (Δ : ℝ) ^ 3) * (E.card : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast hnat_bound
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · have hempty : P.filter (fun φ => L ≤ (blanksG G v φ).card ∧ ∀ u ∈ N, L ≤ (availG G u φ).card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro φ hφ hcond
      exact hall (fun u hu => by rw [← hav_const φ hφ u hu]; exact hcond.2 u hu)
    rw [hempty, card_empty, Nat.cast_zero]
    positivity

end FiberBounds

end OMA_H2_TriangleFree

open OMA_H2_TriangleFree Finset

theorem OMA.solution : OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1.H2 := by
  intro V _ G _ hcf hΔ
  let : DecidableEq V := Classical.decEq V
  have hΔ30 : 10 ^ 30 ≤ G.maxDegree := le_trans ten_pow_30_le_1000 hΔ
  clear hΔ
  set Δ := G.maxDegree
  have hΔ1 : 1 ≤ Δ := by omega
  have hΔposR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hΔ1)
  set q := (Δ + 1) / 2
  set L := Δ / 36
  set D := 4 * Δ ^ 3
  have hD1 : 1 ≤ D := by
    have : 1 ≤ Δ ^ 3 := one_le_pow₀ hΔ1
    omega
  set p : ℝ := 1 / (16 * (Δ : ℝ) ^ 3)
  have hp0 : 0 ≤ p := by positivity
  have hpD : 4 * (D : ℝ) * p ≤ 1 := by
    have hDR : (D : ℝ) = 4 * (Δ : ℝ) ^ 3 := by
      dsimp only [D]; push_cast; ring
    rw [hDR]
    dsimp only [p]
    have hne : (16 * (Δ : ℝ) ^ 3) ≠ 0 := by positivity
    field_simp
    norm_num
  let Ω := partialColorings G q
  have hΩ_ne : Ω.Nonempty := partialColorings_nonempty G q
  let A : V × Bool → Finset (V → Option (Fin q)) := fun i =>
    match i.2 with
    | false => Ω.filter (fun φ => (availG G i.1 φ).card < L)
    | true => Ω.filter (fun φ => L ≤ (blanksG G i.1 φ).card ∧
        ∀ u ∈ G.neighborFinset i.1, L ≤ (availG G u φ).card)
  let Γ : V × Bool → Finset (V × Bool) := fun i => depNbhd G i.1
  have hΓ_card : ∀ i ∈ (Finset.univ : Finset (V × Bool)), (Γ i).card ≤ D := by
    intro i _
    have h1 : (depNbhd G i.1).card ≤ 2 * (Δ ^ 2 + Δ ^ 3) := depNbhd_card_le G i.1
    have h2 : Δ ^ 2 ≤ Δ ^ 3 := Nat.pow_le_pow_right hΔ1 (by decide)
    change (depNbhd G i.1).card ≤ 4 * Δ ^ 3
    omega
  have hA_inv : ∀ (j : V × Bool) (N : Finset V), Disjoint (supportG G j.1 j.2) N →
      ∀ {φ ψ : V → Option (Fin q)}, φ ∈ Ω → ψ ∈ Ω →
        (∀ u, u ∉ N → φ u = ψ u) → (φ ∈ A j ↔ ψ ∈ A j) := by
    intro ⟨w, b⟩ N hdisj φ ψ hφ hψ heq
    have hnbhd : ∀ x ∈ G.neighborFinset w, φ x = ψ x := by
      intro x hx
      have hx_sup : x ∈ supportG G w b := by
        cases b
        · exact hx
        · exact mem_union_left _ hx
      exact heq x (Finset.disjoint_left.mp hdisj hx_sup)
    cases b with
    | false =>
      simp only [A, mem_filter]
      rw [availG_eq_of_eq_on_nbhd G w hnbhd]
      exact ⟨fun h => ⟨hψ, h.2⟩, fun h => ⟨hφ, h.2⟩⟩
    | true =>
      simp only [A, mem_filter]
      have hbl : blanksG G w φ = blanksG G w ψ := blanksG_eq_of_eq_on_nbhd G w hnbhd
      rw [hbl]
      have hav_u : ∀ u ∈ G.neighborFinset w, availG G u φ = availG G u ψ := by
        intro u hu
        refine availG_eq_of_eq_on_nbhd G u (fun z hz => ?_)
        have hz_sup : z ∈ supportG G w true :=
          mem_union_right _ (mem_biUnion.mpr ⟨u, hu, hz⟩)
        exact heq z (Finset.disjoint_left.mp hdisj hz_sup)
      constructor <;> rintro ⟨_, hb, hav⟩
      · exact ⟨hψ, hb, fun u hu => by rw [← hav_u u hu]; exact hav u hu⟩
      · exact ⟨hφ, hb, fun u hu => by rw [hav_u u hu]; exact hav u hu⟩
  have hlll : ∃ φ ∈ Ω, ∀ i ∈ (Finset.univ : Finset (V × Bool)), φ ∉ A i := by
    refine lopsided_lll Ω hΩ_ne Finset.univ A Γ D hD1 p hp0 hΓ_card hpD ?_
    rintro ⟨v, b⟩ _ S _ _ hdisj
    intro F
    set N := G.neighborFinset v
    have hinter_eq : F ∩ A (v, b) = F.filter (fun ω => ω ∈ A (v, b)) := by
      ext ω; simp
    rw [hinter_eq]
    refine fiberwise_bound F (A (v, b)) (restr N) p ?_
    intro base hbase_img
    obtain ⟨φ₀, hφ₀F, hφ₀r⟩ := mem_image.mp hbase_img
    have hφ₀Ω : φ₀ ∈ Ω := (mem_sdiff.mp hφ₀F).1
    have hφ₀_notA : ∀ j ∈ S, φ₀ ∉ A j := by
      have := (mem_sdiff.mp hφ₀F).2
      simpa using this
    have hφ₀_pc : IsPartialColoring G φ₀ := (mem_filter.mp hφ₀Ω).2
    have hbase_pc : IsPartialColoring G base := by
      rw [← hφ₀r]
      exact restr_isPartialColoring G N hφ₀_pc
    have hbase_none : ∀ u ∈ N, base u = none := by
      intro u hu
      rw [← hφ₀r]
      simp [restr, hu]
    let S_base : V → Finset (Option (Fin q)) := fun u => insert none ((availG G u base).image some)
    have hfib_eq : F.filter (fun φ => restr N φ = base) = prodSpace N S_base base := by
      have h1 : F.filter (fun φ => restr N φ = base) = Ω.filter (fun φ => restr N φ = base) := by
        ext φ
        simp only [F, mem_filter, mem_sdiff, mem_biUnion, not_exists, not_and]
        constructor
        · rintro ⟨⟨hφΩ, _⟩, hr⟩; exact ⟨hφΩ, hr⟩
        · rintro ⟨hφΩ, hr⟩
          refine ⟨⟨hφΩ, fun j hj => ?_⟩, hr⟩
          have hj_not_dep : j ∉ depNbhd G v := Finset.disjoint_left.mp hdisj hj
          have hj_disj : Disjoint (supportG G j.1 j.2) N := by
            simp only [depNbhd, mem_filter, mem_univ, true_and, not_not] at hj_not_dep
            exact hj_not_dep
          have heq_out : ∀ u, u ∉ N → φ u = φ₀ u := by
            intro u hu
            have h1 := congrFun hr u
            have h2 := congrFun hφ₀r u
            simp only [restr, if_neg hu] at h1 h2
            rw [h1, h2]
          rw [hA_inv j N hj_disj hφΩ hφ₀Ω heq_out]
          exact hφ₀_notA j hj
      rw [h1]
      exact fiber_eq_prodSpace G hcf v hbase_pc hbase_none
    rw [hfib_eq]
    have hP_sub_Ω : prodSpace N S_base base ⊆ Ω := by
      rw [← fiber_eq_prodSpace G hcf v hbase_pc hbase_none]
      exact filter_subset _ _
    cases b with
    | false =>
      have hfeq : (prodSpace N S_base base).filter (fun φ => φ ∈ A (v, false)) =
          (prodSpace N S_base base).filter (fun φ => (availG G v φ).card < L) := by
        ext φ
        simp only [A, mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hP_sub_Ω h.1, h.2⟩⟩
      rw [hfeq]
      exact fiber_bound_avail G hΔ30 v base
    | true =>
      have hfeq : (prodSpace N S_base base).filter (fun φ => φ ∈ A (v, true)) =
          (prodSpace N S_base base).filter (fun φ => L ≤ (blanksG G v φ).card ∧
            ∀ u ∈ N, L ≤ (availG G u φ).card) := by
        ext φ
        simp only [A, mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hP_sub_Ω h.1, h.2⟩⟩
      rw [hfeq]
      exact fiber_bound_blanks G hcf hΔ30 v base
  rcases hlll with ⟨φ, hφΩ, hφ_none_mem⟩
  have hφ_pc : IsPartialColoring G φ := (mem_filter.mp hφΩ).2
  have hφ_none : ∀ i : V × Bool, φ ∉ A i := fun i => hφ_none_mem i (mem_univ i)
  have hav_ge : ∀ v : V, L ≤ (availG G v φ).card := by
    intro v
    have hnot := hφ_none (v, false)
    simp only [A, mem_filter] at hnot
    by_contra hlt
    exact hnot ⟨hφΩ, by omega⟩
  have hgood : ∀ v : V, (blanksG G v φ).card < (availG G v φ).card := by
    intro v
    have hnot := hφ_none (v, true)
    simp only [A, mem_filter] at hnot
    have hbl_lt : (blanksG G v φ).card < L := by
      by_contra hge
      exact hnot ⟨hφΩ, by omega, fun u _ => hav_ge u⟩
    exact Nat.lt_of_lt_of_le hbl_lt (hav_ge v)
  have hcol : G.Colorable q :=
    greedy_extend G (Fintype.card V) φ hφ_pc
      ((Finset.card_le_univ _).trans (le_refl _)) hgood
  exact hcol.mono (by omega)
