import OMAStatements.S_mo_281253

open Finset

namespace MO281253

private lemma card_equivBitIndices_two_mul (m : ℕ) :
    (Finset.equivBitIndices (2 * m)).card = (Finset.equivBitIndices m).card := by
  have heq : Finset.equivBitIndices (2 * m) = (Finset.equivBitIndices m).image (· + 1) := by
    apply Finset.equivBitIndices.symm.injective
    rw [Equiv.symm_apply_apply]
    simp only [Finset.equivBitIndices_symm_apply,
      Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h), pow_succ', ← Finset.mul_sum,
      Finset.equivBitIndices_apply, Finset.sum_toFinset_bitIndices_two_pow]
  rw [heq, Finset.card_image_of_injective _ Nat.succ_injective]

private lemma card_equivBitIndices_two_mul_add_one (m : ℕ) :
    (Finset.equivBitIndices (2 * m + 1)).card = (Finset.equivBitIndices m).card + 1 := by
  have h0 : 0 ∉ (Finset.equivBitIndices m).image (· + 1) := by simp
  have heq : Finset.equivBitIndices (2 * m + 1) =
      insert 0 ((Finset.equivBitIndices m).image (· + 1)) := by
    apply Finset.equivBitIndices.symm.injective
    rw [Equiv.symm_apply_apply, Finset.equivBitIndices_symm_apply, Finset.sum_insert h0, pow_zero,
      Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    simp only [pow_succ', ← Finset.mul_sum, Finset.equivBitIndices_apply,
      Finset.sum_toFinset_bitIndices_two_pow]
    omega
  rw [heq, Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _ Nat.succ_injective]

/-- Total cardinality of the first `m` finite subsets of `ℕ` in colex order. -/
private def g (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (Finset.equivBitIndices j).card

private lemma g_zero : g 0 = 0 := by simp [g]

private lemma g_two_mul (m : ℕ) : g (2 * m) = 2 * g m + m := by
  induction m with
  | zero => simp [g]
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    unfold g at ih ⊢
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      card_equivBitIndices_two_mul, card_equivBitIndices_two_mul_add_one]
    omega

private lemma g_two_mul_add_one (m : ℕ) : g (2 * m + 1) = g (m + 1) + g m + m := by
  have h := g_two_mul m
  unfold g at h ⊢
  rw [Finset.sum_range_succ, Finset.sum_range_succ, card_equivBitIndices_two_mul]
  omega

/-- Hart's inequality: for `b ≤ a`, `g a + g b + b ≤ g (a + b)`. -/
private lemma g_hart : ∀ n a b : ℕ, a + b = n → b ≤ a → g a + g b + b ≤ g (a + b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab hba
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · simp [g_zero]
    by_cases heq : b = a
    · subst heq
      have h2 : b + b = 2 * b := by omega
      rw [h2, g_two_mul]
      omega
    have hlt : b < a := lt_of_le_of_ne hba heq
    set p := a / 2
    set q := b / 2
    have ha_div : a = 2 * p + a % 2 := (Nat.div_add_mod a 2).symm
    have hb_div : b = 2 * q + b % 2 := (Nat.div_add_mod b 2).symm
    have ha_mod : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
    have hb_mod : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
    rcases ha_mod with ha0 | ha1 <;> rcases hb_mod with hb0 | hb1
    · have ha' : a = 2 * p := by omega
      have hb' : b = 2 * q := by omega
      have hsum : a + b = 2 * (p + q) := by omega
      have h1 := ih (p + q) (by omega) p q rfl (by omega)
      rw [hsum, ha', hb', g_two_mul, g_two_mul, g_two_mul]
      omega
    · have ha' : a = 2 * p := by omega
      have hb' : b = 2 * q + 1 := by omega
      have hsum : a + b = 2 * (p + q) + 1 := by omega
      have h1 := ih (p + (q + 1)) (by omega) p (q + 1) rfl (by omega)
      have h2 := ih (p + q) (by omega) p q rfl (by omega)
      rw [hsum, ha', hb', g_two_mul, g_two_mul_add_one, g_two_mul_add_one]
      have h3 : p + (q + 1) = p + q + 1 := by omega
      rw [h3] at h1
      omega
    · have ha' : a = 2 * p + 1 := by omega
      have hb' : b = 2 * q := by omega
      have hsum : a + b = 2 * (p + q) + 1 := by omega
      have h1 := ih (p + 1 + q) (by omega) (p + 1) q rfl (by omega)
      have h2 := ih (p + q) (by omega) p q rfl (by omega)
      rw [hsum, ha', hb', g_two_mul_add_one, g_two_mul, g_two_mul_add_one]
      have h3 : p + 1 + q = p + q + 1 := by omega
      rw [h3] at h1
      omega
    · have ha' : a = 2 * p + 1 := by omega
      have hb' : b = 2 * q + 1 := by omega
      have hsum : a + b = 2 * (p + q + 1) := by omega
      have h1 := ih (p + 1 + q) (by omega) (p + 1) q rfl (by omega)
      have h2 := ih (p + (q + 1)) (by omega) p (q + 1) rfl (by omega)
      rw [hsum, ha', hb', g_two_mul_add_one, g_two_mul_add_one, g_two_mul]
      have h3 : p + 1 + q = p + q + 1 := by omega
      have h4 : p + (q + 1) = p + q + 1 := by omega
      rw [h3] at h1
      rw [h4] at h2
      omega

/-- Any finite colex initial segment `I` has total cardinality `g I.card`. -/
private lemma sum_card_colex_init (I : Finset (Finset ℕ))
    (hI : ∀ s ∈ I, ∀ t : Finset ℕ, toColex t < toColex s → t ∈ I) :
    ∑ A ∈ I, A.card = g I.card := by
  let J : Finset ℕ := I.image Finset.equivBitIndices.symm
  have hJ_card : J.card = I.card :=
    Finset.card_image_of_injective I Finset.equivBitIndices.symm.injective
  have hJ_lower : ∀ n ∈ J, ∀ r < n, r ∈ J := by
    intro n hn r hrn
    rcases Finset.mem_image.mp hn with ⟨s, hsI, rfl⟩
    refine Finset.mem_image.mpr ⟨Finset.equivBitIndices r, ?_, Equiv.symm_apply_apply _ r⟩
    apply hI s hsI
    rw [← Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (by omega : 2 ≤ 2)]
    simpa [Finset.equivBitIndices_symm_apply] using hrn
  have hJ_sub : J ⊆ Finset.range J.card := by
    intro x hx
    rw [Finset.mem_range]
    have hrx : Finset.range (x + 1) ⊆ J := fun r hr => by
      rw [Finset.mem_range] at hr
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
      · exact hJ_lower x hx r hlt
      · exact hx
    have hle := Finset.card_le_card hrx
    rw [Finset.card_range] at hle
    omega
  have hJ_eq : J = Finset.range I.card := by
    rw [← hJ_card]
    exact Finset.eq_of_subset_of_card_le hJ_sub (by simp)
  have hI_eq : I = (Finset.range I.card).image Finset.equivBitIndices := by
    rw [← hJ_eq]
    ext A
    simp only [J, Finset.mem_image]
    constructor
    · intro hA
      exact ⟨Finset.equivBitIndices.symm A, ⟨A, hA, rfl⟩, Equiv.apply_symm_apply _ A⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, hBA⟩
      rw [Equiv.apply_symm_apply] at hBA
      exact hBA ▸ hB
  conv_lhs => rw [hI_eq]
  rw [Finset.sum_image (fun _ _ _ _ h => Finset.equivBitIndices.injective h)]
  rfl

/-- Every finite down-set `F` of finite subsets of `ℕ` satisfies `∑ A ∈ F, A.card ≤ g F.card`. -/
private lemma sum_card_downset_le (N : ℕ) :
    ∀ F : Finset (Finset ℕ),
      IsLowerSet (F : Set (Finset ℕ)) →
      (∀ A ∈ F, ∀ x ∈ A, x < N) →
      ∑ A ∈ F, A.card ≤ g F.card := by
  induction N with
  | zero =>
    intro F _ hbound
    have hzero : ∀ A ∈ F, A.card = 0 := fun A hA => by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact Nat.not_lt_zero x (hbound A hA x hx)
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le _
  | succ N ih =>
    intro F hF hbound
    let F₀ : Finset (Finset ℕ) := F.filter (fun A => N ∉ A)
    let F₁_raw : Finset (Finset ℕ) := F.filter (fun A => N ∈ A)
    let F₁ : Finset (Finset ℕ) := F₁_raw.image (fun A => A.erase N)
    have hF₀_lower : IsLowerSet (F₀ : Set (Finset ℕ)) := by
      intro A B hBA hA
      rw [Finset.mem_coe, Finset.mem_filter] at hA ⊢
      exact ⟨hF hBA hA.1, fun hNB => hA.2 (hBA hNB)⟩
    have hF₀_bound : ∀ A ∈ F₀, ∀ x ∈ A, x < N := by
      intro A hA x hx
      rw [Finset.mem_filter] at hA
      have hlt := hbound A hA.1 x hx
      have hne : x ≠ N := fun h => hA.2 (h ▸ hx)
      omega
    have hF₁_lower : IsLowerSet (F₁ : Set (Finset ℕ)) := by
      intro B C hCB hB
      rw [Finset.mem_coe, Finset.mem_image] at hB ⊢
      rcases hB with ⟨A, hA, rfl⟩
      rw [Finset.mem_filter] at hA
      have hNC : N ∉ C := fun h => (Finset.notMem_erase N A) (hCB h)
      have hsub : insert N C ⊆ A := Finset.insert_subset hA.2 (hCB.trans (Finset.erase_subset N A))
      refine ⟨insert N C, Finset.mem_filter.mpr ⟨hF hsub hA.1, Finset.mem_insert_self N C⟩, ?_⟩
      exact Finset.erase_insert hNC
    have hF₁_bound : ∀ B ∈ F₁, ∀ x ∈ B, x < N := by
      intro B hB x hx
      rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      rw [Finset.mem_filter] at hA
      rw [Finset.mem_erase] at hx
      have hlt := hbound A hA.1 x hx.2
      omega
    have hF₁_sub_F₀ : F₁ ⊆ F₀ := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      rw [Finset.mem_filter] at hA ⊢
      exact ⟨hF (Finset.erase_subset N A) hA.1, Finset.notMem_erase N A⟩
    have hcard_le : F₁.card ≤ F₀.card := Finset.card_le_card hF₁_sub_F₀
    have herase_inj : Set.InjOn (fun A : Finset ℕ => A.erase N) (F₁_raw : Set (Finset ℕ)) := by
      intro A₁ hA₁ A₂ hA₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_filter] at hA₁ hA₂
      rw [← Finset.insert_erase hA₁.2, ← Finset.insert_erase hA₂.2, heq]
    have hF₁_card : F₁.card = F₁_raw.card := Finset.card_image_of_injOn herase_inj
    have hcard_sum : F₀.card + F₁.card = F.card := by
      rw [hF₁_card]
      have hs := Finset.sum_filter_add_sum_filter_not F (fun A => N ∈ A) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hs
      change F₁_raw.card + F₀.card = F.card at hs
      omega
    have hsum_F₁ : ∑ A ∈ F₁_raw, A.card = (∑ B ∈ F₁, B.card) + F₁.card := by
      calc ∑ A ∈ F₁_raw, A.card
          = ∑ A ∈ F₁_raw, ((A.erase N).card + 1) := by
            apply Finset.sum_congr rfl
            intro A hA
            exact (Finset.card_erase_add_one (Finset.mem_filter.mp hA).2).symm
        _ = (∑ A ∈ F₁_raw, (A.erase N).card) + F₁_raw.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ = (∑ B ∈ F₁, B.card) + F₁.card := by
            rw [← Finset.sum_image herase_inj, hF₁_card]
    have hsum_F : ∑ A ∈ F, A.card = (∑ A ∈ F₀, A.card) + (∑ B ∈ F₁, B.card) + F₁.card := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not F (fun A => N ∈ A) (fun A => A.card)).symm
      change ∑ A ∈ F, A.card = (∑ A ∈ F₁_raw, A.card) + (∑ A ∈ F₀, A.card) at hsplit
      rw [hsplit, hsum_F₁]
      omega
    have h0 := ih F₀ hF₀_lower hF₀_bound
    have h1 := ih F₁ hF₁_lower hF₁_bound
    have hhart := g_hart (F₀.card + F₁.card) F₀.card F₁.card rfl hcard_le
    rw [hcard_sum] at hhart
    omega

end MO281253

theorem OMA.solution : type_of% @OMA.S_mo_281253.main := by
  intro F I hF hI hcard
  rw [MO281253.sum_card_colex_init I hI, hcard]
  let N : ℕ := F.sup (fun A => A.sup (fun x => x + 1))
  refine MO281253.sum_card_downset_le N F hF (fun A hA x hx => ?_)
  have hx1 : x + 1 ≤ A.sup (fun y => y + 1) := Finset.le_sup (f := fun y => y + 1) hx
  have hA1 : A.sup (fun y => y + 1) ≤ N := Finset.le_sup (f := fun B => B.sup (fun y => y + 1)) hA
  omega
