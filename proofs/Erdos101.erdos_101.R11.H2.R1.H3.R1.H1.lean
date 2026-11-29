import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R11.H2.R1.H3.R1.H1

Elementary probabilistic method over `Z.powerset` with binomial weights
`w(S) = p ^ |S| * (1 - p) ^ (|Z| - |S|)` at `p = 1 / (8 * m)` where `m = √√|Z|`.
First-moment Markov bounds control `|S|^4 > |Z|^3` and hit quadruples `¬ Disjoint F S`,
while exact factorization over the pairwise-disjoint 3-element stars `F.erase x` yields
an exponential-moment tail bound for the low-degree bad event `X_x(S)^5 < |Z|`.
-/

namespace ProbR11H2R1H3R1H1

private def binomW {α : Type*} [DecidableEq α] (Z : Finset α) (p : ℝ) (S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (Z.card - S.card)

private lemma binomW_nonneg {α : Type*} [DecidableEq α] (Z : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) : 0 ≤ binomW Z p S := by
  unfold binomW
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

private lemma binomW_sum_eq_one {α : Type*} [DecidableEq α] (Z : Finset α) (p : ℝ) :
    ∑ S ∈ Z.powerset, binomW Z p S = 1 := by
  induction Z using Finset.induction_on with
  | empty =>
    simp [binomW]
  | @insert a Z ha ih =>
    have hdisj : Disjoint Z.powerset (Z.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_image] at hS2
      rcases hS2 with ⟨T, _, rfl⟩
      have haS : a ∈ Z := Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T)
      exact ha haS
    have hinj : Set.InjOn (insert a) (Z.powerset : Set (Finset α)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have := congrArg (fun X => X.erase a) heq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have h1 : ∑ S ∈ Z.powerset, binomW (insert a Z) p S =
        (1 - p) * ∑ S ∈ Z.powerset, binomW Z p S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hcard : S.card ≤ Z.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      have hsub : (insert a Z).card - S.card = (Z.card - S.card) + 1 := by
        rw [Finset.card_insert_of_notMem ha]
        omega
      unfold binomW
      rw [hsub, pow_succ]
      ring
    have h2 : ∑ S ∈ Z.powerset, binomW (insert a Z) p (insert a S) =
        p * ∑ S ∈ Z.powerset, binomW Z p S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
      have hsub : (insert a Z).card - (insert a S).card = Z.card - S.card := by
        rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haS]
        omega
      unfold binomW
      rw [hsub, Finset.card_insert_of_notMem haS, pow_succ]
      ring
    rw [h1, h2, ih]
    ring

private lemma binomW_sum_card {α : Type*} [DecidableEq α] (Z : Finset α) (p : ℝ) :
    ∑ S ∈ Z.powerset, binomW Z p S * (S.card : ℝ) = p * (Z.card : ℝ) := by
  induction Z using Finset.induction_on with
  | empty =>
    simp [binomW]
  | @insert a Z ha ih =>
    have hdisj : Disjoint Z.powerset (Z.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_image] at hS2
      rcases hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    have hinj : Set.InjOn (insert a) (Z.powerset : Set (Finset α)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have := congrArg (fun X => X.erase a) heq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have h1 : ∑ S ∈ Z.powerset, binomW (insert a Z) p S * (S.card : ℝ) =
        (1 - p) * ∑ S ∈ Z.powerset, binomW Z p S * (S.card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hcard : S.card ≤ Z.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      have hsub : (insert a Z).card - S.card = (Z.card - S.card) + 1 := by
        rw [Finset.card_insert_of_notMem ha]
        omega
      unfold binomW
      rw [hsub, pow_succ]
      ring
    have h2 : ∑ S ∈ Z.powerset, binomW (insert a Z) p (insert a S) * ((insert a S).card : ℝ) =
        p * (∑ S ∈ Z.powerset, binomW Z p S * (S.card : ℝ) +
          ∑ S ∈ Z.powerset, binomW Z p S) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
      have hsub : (insert a Z).card - (insert a S).card = Z.card - S.card := by
        rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haS]
        omega
      unfold binomW
      rw [hsub, Finset.card_insert_of_notMem haS, pow_succ]
      push_cast
      ring
    rw [h1, h2, ih, binomW_sum_eq_one, Finset.card_insert_of_notMem ha]
    push_cast
    ring

private lemma binomW_factor_subset {α : Type*} [DecidableEq α] {Z A : Finset α} (hA : A ⊆ Z)
    (p : ℝ) (f g : Finset α → ℝ) :
    ∑ S ∈ Z.powerset, binomW Z p S * f (S ∩ A) * g (S \ A) =
      (∑ S₁ ∈ A.powerset, binomW A p S₁ * f S₁) *
      (∑ S₂ ∈ (Z \ A).powerset, binomW (Z \ A) p S₂ * g S₂) := by
  have hcardZ : A.card + (Z \ A).card = Z.card := by
    have hdisjA : Disjoint A (Z \ A) :=
      Finset.disjoint_left.mpr fun x hx hxs => (Finset.mem_sdiff.mp hxs).2 hx
    have hunionA : A ∪ (Z \ A) = Z := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hx | ⟨hx, _⟩)
        · exact hA hx
        · exact hx
      · intro hx
        by_cases h : x ∈ A
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
    rw [← Finset.card_union_of_disjoint hdisjA, hunionA]
  have hbij : ∑ S ∈ Z.powerset, binomW Z p S * f (S ∩ A) * g (S \ A) =
      ∑ P ∈ A.powerset ×ˢ (Z \ A).powerset,
        (binomW A p P.1 * f P.1) * (binomW (Z \ A) p P.2 * g P.2) := by
    refine Finset.sum_nbij' (fun S => (S ∩ A, S \ A)) (fun P => P.1 ∪ P.2) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      refine ⟨Finset.inter_subset_right, fun x hx => ?_⟩
      obtain ⟨hxS, hxA⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hS hxS, hxA⟩
    · intro P hP
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hP
      rw [Finset.mem_powerset]
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact hA (hP.1 hx1)
      · exact (Finset.mem_sdiff.mp (hP.2 hx2)).1
    · intro S _
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases h : x ∈ A <;> simp [h]
    · intro P hP
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hP
      ext x
      · simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxA⟩
          · exact hx1
          · exact False.elim ((Finset.mem_sdiff.mp (hP.2 hx2)).2 hxA)
        · intro hx1
          exact ⟨Or.inl hx1, hP.1 hx1⟩
      · simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxA⟩
          · exact False.elim (hxA (hP.1 hx1))
          · exact hx2
        · intro hx2
          exact ⟨Or.inr hx2, (Finset.mem_sdiff.mp (hP.2 hx2)).2⟩
    · intro S hS
      have hdisj : Disjoint (S ∩ A) (S \ A) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
      have hunion : (S ∩ A) ∪ (S \ A) = S := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases h : x ∈ A <;> simp [h]
      have hcardS : (S ∩ A).card + (S \ A).card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hc1 : (S ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      have hsub2 : S \ A ⊆ Z \ A := fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hS (Finset.mem_sdiff.mp hx).1,
          (Finset.mem_sdiff.mp hx).2⟩
      have hc2 : (S \ A).card ≤ (Z \ A).card := Finset.card_le_card hsub2
      have hdiff : Z.card - S.card = (A.card - (S ∩ A).card) + ((Z \ A).card - (S \ A).card) := by
        omega
      dsimp only
      unfold binomW
      rw [hdiff, ← hcardS, pow_add, pow_add]
      ring
  rw [hbij, Finset.sum_product, Finset.sum_mul_sum]

private lemma binomW_prob_not_disjoint {α : Type*} [DecidableEq α] {Z F : Finset α}
    (hF : F ⊆ Z) (p : ℝ) :
    ∑ S ∈ Z.powerset.filter (fun S => ¬ Disjoint F S), binomW Z p S =
      1 - (1 - p) ^ F.card := by
  have hdisj_sum :
      ∑ S ∈ Z.powerset.filter (fun S => Disjoint F S), binomW Z p S = (1 - p) ^ F.card := by
    have hrew : ∑ S ∈ Z.powerset.filter (fun S => Disjoint F S), binomW Z p S =
        ∑ S ∈ Z.powerset, binomW Z p S * (if S ∩ F = ∅ then (1 : ℝ) else 0) * 1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hiff : Disjoint F S ↔ S ∩ F = ∅ := by
        rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
      by_cases h : Disjoint F S
      · have h' : S ∩ F = ∅ := hiff.mp h
        simp [h, h']
      · have h' : S ∩ F ≠ ∅ := fun he => h (hiff.mpr he)
        simp [h, h']
    rw [hrew, binomW_factor_subset hF p (fun S₁ => if S₁ = ∅ then (1 : ℝ) else 0) (fun _ => 1)]
    have hright : ∑ S₂ ∈ (Z \ F).powerset, binomW (Z \ F) p S₂ * 1 = 1 := by
      simpa using binomW_sum_eq_one (Z \ F) p
    have hleft : ∑ S₁ ∈ F.powerset, binomW F p S₁ * (if S₁ = ∅ then (1 : ℝ) else 0) =
        (1 - p) ^ F.card := by
      have : ∀ S₁ ∈ F.powerset,
          binomW F p S₁ * (if S₁ = ∅ then (1 : ℝ) else 0) =
          if S₁ = ∅ then binomW F p S₁ else 0 := by
        intro S₁ _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp [binomW]
    rw [hleft, hright, mul_one]
  have htot :
      (∑ S ∈ Z.powerset.filter (fun S => Disjoint F S), binomW Z p S) +
      (∑ S ∈ Z.powerset.filter (fun S => ¬ Disjoint F S), binomW Z p S) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, binomW_sum_eq_one]
  linarith

private lemma binomW_sum_pow_disjoint {α : Type*} [DecidableEq α]
    (T : Finset (Finset α)) (Z : Finset α)
    (hTZ : ∀ A ∈ T, A ⊆ Z)
    (hTdisj : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B)
    (p r : ℝ) :
    ∑ S ∈ Z.powerset, binomW Z p S * r ^ (T.filter (fun A => A ⊆ S)).card =
      ∏ A ∈ T, (1 - p ^ A.card + r * p ^ A.card) := by
  induction T using Finset.induction_on generalizing Z with
  | empty =>
    simpa using binomW_sum_eq_one Z p
  | @insert A T' hAT' ih =>
    have hAZ : A ⊆ Z := hTZ A (Finset.mem_insert_self A T')
    have hT'sub : ∀ B ∈ T', B ⊆ Z \ A := by
      intro B hB
      have hBZ : B ⊆ Z := hTZ B (Finset.mem_insert_of_mem hB)
      have hAB : Disjoint A B :=
        hTdisj A (Finset.mem_insert_self A T') B (Finset.mem_insert_of_mem hB)
          (fun he => hAT' (he ▸ hB))
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hBZ hx, Finset.disjoint_right.mp hAB hx⟩
    have hT'disj : ∀ B ∈ T', ∀ C ∈ T', B ≠ C → Disjoint B C :=
      fun B hB C hC hne =>
        hTdisj B (Finset.mem_insert_of_mem hB) C (Finset.mem_insert_of_mem hC) hne
    have hrew : ∀ S ∈ Z.powerset,
        binomW Z p S * r ^ ((insert A T').filter (fun B => B ⊆ S)).card =
        binomW Z p S * (if S ∩ A = A then r else 1) *
          r ^ (T'.filter (fun B => B ⊆ S \ A)).card := by
      intro S hS
      have hA_iff : A ⊆ S ↔ S ∩ A = A := by
        constructor
        · intro h
          ext x
          simp only [Finset.mem_inter]
          exact ⟨fun hx => hx.2, fun hx => ⟨h hx, hx⟩⟩
        · intro h x hx
          rw [← h] at hx
          exact (Finset.mem_inter.mp hx).1
      have hT'_eq : T'.filter (fun B => B ⊆ S) = T'.filter (fun B => B ⊆ S \ A) := by
        refine Finset.filter_congr fun B hB => ?_
        constructor
        · intro hBS x hx
          exact Finset.mem_sdiff.mpr ⟨hBS hx, (Finset.mem_sdiff.mp (hT'sub B hB hx)).2⟩
        · intro hBS x hx
          exact (Finset.mem_sdiff.mp (hBS hx)).1
      rw [Finset.filter_insert]
      by_cases hAS : A ⊆ S
      · have hAS' : S ∩ A = A := hA_iff.mp hAS
        have hnotmem : A ∉ T'.filter (fun B => B ⊆ S) := fun h =>
          hAT' (Finset.mem_filter.mp h).1
        rw [if_pos hAS, if_pos hAS', Finset.card_insert_of_notMem hnotmem, hT'_eq, pow_succ']
        ring
      · have hAS' : S ∩ A ≠ A := fun h => hAS (hA_iff.mpr h)
        rw [if_neg hAS, if_neg hAS', hT'_eq]
        ring
    rw [Finset.sum_congr rfl hrew,
      binomW_factor_subset hAZ p (fun S₁ => if S₁ = A then r else 1)
        (fun S₂ => r ^ (T'.filter (fun B => B ⊆ S₂)).card)]
    have hleft : ∑ S₁ ∈ A.powerset, binomW A p S₁ * (if S₁ = A then r else 1) =
        1 - p ^ A.card + r * p ^ A.card := by
      have hsplit : ∀ S₁ ∈ A.powerset,
          binomW A p S₁ * (if S₁ = A then r else 1) =
          binomW A p S₁ + (if S₁ = A then (r - 1) * binomW A p S₁ else 0) := by
        intro S₁ _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, binomW_sum_eq_one, Finset.sum_ite_eq']
      have hAmem : A ∈ A.powerset := Finset.mem_powerset.mpr (fun _ hx => hx)
      rw [if_pos hAmem]
      unfold binomW
      simp only [Nat.sub_self, pow_zero, mul_one]
      ring
    rw [hleft, ih (Z \ A) hT'sub hT'disj, Finset.prod_insert hAT']

private lemma sum_union_le_of_nonneg {β : Type*} [DecidableEq β]
    {s t : Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  rw [← Finset.sum_union_inter]
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_of_nonneg (s := t a) (t := s.biUnion t) hf
    linarith

private lemma pow_five_div_le_exp {u : ℝ} (hu : 0 ≤ u) :
    u ^ 5 / 3125 ≤ Real.exp u := by
  have h1 : u / 5 ≤ Real.exp (u / 5) := by
    have := Real.add_one_le_exp (u / 5)
    linarith
  have h2 : (u / 5) ^ 5 ≤ (Real.exp (u / 5)) ^ 5 :=
    pow_le_pow_left₀ (by linarith) h1 5
  have h3 : (Real.exp (u / 5)) ^ 5 = Real.exp u := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h3] at h2
  have h4 : (u / 5) ^ 5 = u ^ 5 / 3125 := by ring
  linarith

end ProbR11H2R1H3R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1.H1 := by
  intro η hη
  let c : ℝ := η / 2048
  have hc_pos : 0 < c := by positivity
  let M₀ : ℕ := max 10 (Nat.ceil (30000 * c⁻¹ ^ 5) + 1)
  refine ⟨M₀ ^ 4, fun α _ Z Q hN hQ4 hQpair hQdeg => ?_⟩
  set n : ℕ := Z.card
  set m : ℕ := Nat.sqrt (Nat.sqrt n)
  have hM0_le_m : M₀ ≤ m := by
    have h1 : M₀ ^ 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith)
    exact Nat.le_sqrt.mpr (by nlinarith)
  have hm10 : 10 ≤ m := (le_max_left 10 _).trans hM0_le_m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_thresh : 30000 * c⁻¹ ^ 5 < (m : ℝ) := by
    have hceil : 30000 * c⁻¹ ^ 5 ≤ (Nat.ceil (30000 * c⁻¹ ^ 5) : ℝ) := Nat.le_ceil _
    have hle1 : Nat.ceil (30000 * c⁻¹ ^ 5) + 1 ≤ M₀ := le_max_right 10 _
    have hle2 : ((Nat.ceil (30000 * c⁻¹ ^ 5) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hle1.trans hM0_le_m
    push_cast at hle2
    linarith
  have hc5m : 30000 < c ^ 5 * (m : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hm_thresh (pow_pos hc_pos 5)
    have hcancel : c ^ 5 * (30000 * c⁻¹ ^ 5) = 30000 := by
      have hcne : c ≠ 0 := ne_of_gt hc_pos
      field_simp [hcne]
    linarith
  have hm4_le_n : m ^ 4 ≤ n := by
    have h1 : m * m ≤ Nat.sqrt n := Nat.sqrt_le (Nat.sqrt n)
    have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    nlinarith
  have hn_lt_m14 : n < (m + 1) ^ 4 := by
    have h1 : Nat.sqrt n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (Nat.sqrt n)
    have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h3 : Nat.sqrt n + 1 ≤ (m + 1) * (m + 1) := by omega
    have h4 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ ((m + 1) * (m + 1)) * ((m + 1) * (m + 1)) :=
      Nat.mul_le_mul h3 h3
    nlinarith
  have hm14_le_2m4 : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
    have hm2 : 10 * m ≤ m ^ 2 := by nlinarith
    have hm3 : 10 * m ^ 2 ≤ m ^ 3 := by nlinarith
    have hm4 : 10 * m ^ 3 ≤ m ^ 4 := by nlinarith
    nlinarith
  have hn_lt_2m4 : n < 2 * m ^ 4 := lt_of_lt_of_le hn_lt_m14 hm14_le_2m4
  have hn_lt_2m4R : (n : ℝ) < 2 * (m : ℝ) ^ 4 := by exact_mod_cast hn_lt_2m4
  have hm4_le_nR : (m : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hm4_le_n
  set p : ℝ := 1 / (8 * (m : ℝ))
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    dsimp only [p]
    rw [div_le_one (by linarith)]
    linarith
  let w : Finset α → ℝ := ProbR11H2R1H3R1H1.binomW Z p
  have hw_nn : ∀ S : Finset α, 0 ≤ w S := ProbR11H2R1H3R1H1.binomW_nonneg Z hp0 hp1
  let bad₁ := Z.powerset.filter (fun S => ¬ S.card ^ 4 ≤ n ^ 3)
  let bad₂ := Z.powerset.filter (fun S => ¬ Q.card ≤ 2 * (Q.filter (fun F => Disjoint F S)).card)
  let bad₃ := Z.powerset.filter (fun S =>
    ∃ x ∈ Z \ S, ¬ n ≤ (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card ^ 5)
  have hbad₁ : ∑ S ∈ bad₁, w S < 1 / 4 := by
    have hmul : (∑ S ∈ bad₁, w S) * (m : ℝ) ^ 3 < (m : ℝ) ^ 3 / 4 := by
      calc (∑ S ∈ bad₁, w S) * (m : ℝ) ^ 3
          = ∑ S ∈ bad₁, w S * (m : ℝ) ^ 3 := by rw [Finset.sum_mul]
        _ ≤ ∑ S ∈ bad₁, w S * (S.card : ℝ) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hnot : ¬ S.card ^ 4 ≤ n ^ 3 := (Finset.mem_filter.mp hS).2
            have hm3_lt : m ^ 3 < S.card := by
              by_contra hle
              push Not at hle
              have h1 : S.card ^ 4 ≤ (m ^ 3) ^ 4 := Nat.pow_le_pow_left hle 4
              have h2 : (m ^ 3) ^ 4 = (m ^ 4) ^ 3 := by ring
              have h3 : (m ^ 4) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hm4_le_n 3
              exact hnot (h1.trans (h2 ▸ h3))
            have hm3R : (m : ℝ) ^ 3 ≤ (S.card : ℝ) := by exact_mod_cast le_of_lt hm3_lt
            exact mul_le_mul_of_nonneg_left hm3R (hw_nn S)
        _ ≤ ∑ S ∈ Z.powerset, w S * (S.card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun S _ _ => mul_nonneg (hw_nn S) (Nat.cast_nonneg _))
        _ = p * (n : ℝ) := ProbR11H2R1H3R1H1.binomW_sum_card Z p
        _ < (m : ℝ) ^ 3 / 4 := by
            dsimp only [p]
            have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
            have : (1 / (8 * (m : ℝ))) * (2 * (m : ℝ) ^ 4) = (m : ℝ) ^ 3 / 4 := by
              field_simp [hmne]
              ring
            nlinarith [mul_lt_mul_of_pos_left hn_lt_2m4R (by positivity : (0 : ℝ) < 1 / (8 * (m : ℝ)))]
    nlinarith [pow_pos hm_pos 3]
  have hbad₂ : ∑ S ∈ bad₂, w S < 1 / 4 := by
    by_cases hQ0 : Q.card = 0
    · have hempty : bad₂ = ∅ := by
        ext S
        simp [bad₂, hQ0]
      rw [hempty, Finset.sum_empty]
      norm_num
    · have hQpos : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hQ0)
      have hswap : ∑ S ∈ Z.powerset, w S * ((Q.filter (fun F => ¬ Disjoint F S)).card : ℝ) =
          ∑ F ∈ Q, ∑ S ∈ Z.powerset.filter (fun S => ¬ Disjoint F S), w S := by
        calc ∑ S ∈ Z.powerset, w S * ((Q.filter (fun F => ¬ Disjoint F S)).card : ℝ)
            = ∑ S ∈ Z.powerset, ∑ F ∈ Q, (if ¬ Disjoint F S then w S else 0) := by
                refine Finset.sum_congr rfl fun S _ => ?_
                rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun F _ => ?_
                split_ifs <;> simp
          _ = ∑ F ∈ Q, ∑ S ∈ Z.powerset, (if ¬ Disjoint F S then w S else 0) := Finset.sum_comm
          _ = ∑ F ∈ Q, ∑ S ∈ Z.powerset.filter (fun S => ¬ Disjoint F S), w S := by
                refine Finset.sum_congr rfl fun F _ => ?_
                rw [Finset.sum_filter]
      have hterm : ∀ F ∈ Q, ∑ S ∈ Z.powerset.filter (fun S => ¬ Disjoint F S), w S ≤
          1 / (2 * (m : ℝ)) := by
        intro F hF
        rw [ProbR11H2R1H3R1H1.binomW_prob_not_disjoint (hQ4 F hF).1 p, (hQ4 F hF).2]
        have h4p : 1 - (1 - p) ^ 4 ≤ 4 * p := by
          have : 4 * p - (1 - (1 - p) ^ 4) = p ^ 2 * ((p - 2) ^ 2 + 2) := by ring
          nlinarith [sq_nonneg p, sq_nonneg (p - 2)]
        have hp_eq : 4 * p = 1 / (2 * (m : ℝ)) := by
          dsimp only [p]
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
          field_simp [hmne]
          ring
        linarith
      have hE : ∑ S ∈ Z.powerset, w S * ((Q.filter (fun F => ¬ Disjoint F S)).card : ℝ) ≤
          (Q.card : ℝ) * (1 / (2 * (m : ℝ))) := by
        rw [hswap]
        calc ∑ F ∈ Q, ∑ S ∈ Z.powerset.filter (fun S => ¬ Disjoint F S), w S
            ≤ ∑ _F ∈ Q, (1 / (2 * (m : ℝ))) := Finset.sum_le_sum hterm
          _ = (Q.card : ℝ) * (1 / (2 * (m : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hmul : (∑ S ∈ bad₂, w S) * (Q.card : ℝ) ≤ (Q.card : ℝ) / (m : ℝ) := by
        calc (∑ S ∈ bad₂, w S) * (Q.card : ℝ)
            = ∑ S ∈ bad₂, w S * (Q.card : ℝ) := by rw [Finset.sum_mul]
          _ ≤ ∑ S ∈ bad₂, 2 * (w S * ((Q.filter (fun F => ¬ Disjoint F S)).card : ℝ)) := by
              refine Finset.sum_le_sum fun S hS => ?_
              have hnot : ¬ Q.card ≤ 2 * (Q.filter (fun F => Disjoint F S)).card :=
                (Finset.mem_filter.mp hS).2
              have hsplit : (Q.filter (fun F => Disjoint F S)).card +
                  (Q.filter (fun F => ¬ Disjoint F S)).card = Q.card := by
                simpa using Finset.sum_filter_add_sum_filter_not Q (fun F => Disjoint F S)
                  (fun _ => (1 : ℕ))
              have hlt : Q.card < 2 * (Q.filter (fun F => ¬ Disjoint F S)).card := by omega
              have hltR : (Q.card : ℝ) ≤ 2 * ((Q.filter (fun F => ¬ Disjoint F S)).card : ℝ) := by
                exact_mod_cast le_of_lt hlt
              have := mul_le_mul_of_nonneg_left hltR (hw_nn S)
              linarith
          _ = 2 * ∑ S ∈ bad₂, w S * ((Q.filter (fun F => ¬ Disjoint F S)).card : ℝ) := by
              rw [Finset.mul_sum]
          _ ≤ 2 * ∑ S ∈ Z.powerset, w S * ((Q.filter (fun F => ¬ Disjoint F S)).card : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun S _ _ => mul_nonneg (hw_nn S) (Nat.cast_nonneg _))
          _ ≤ 2 * ((Q.card : ℝ) * (1 / (2 * (m : ℝ)))) :=
              mul_le_mul_of_nonneg_left hE (by norm_num)
          _ = (Q.card : ℝ) / (m : ℝ) := by
              have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
              field_simp [hmne]
      have hdiv : ∑ S ∈ bad₂, w S ≤ 1 / (m : ℝ) := by
        have h1 : (∑ S ∈ bad₂, w S) * (Q.card : ℝ) ≤ (1 / (m : ℝ)) * (Q.card : ℝ) := by
          linarith [show (Q.card : ℝ) / (m : ℝ) = (1 / (m : ℝ)) * (Q.card : ℝ) by ring]
        exact le_of_mul_le_mul_right h1 hQpos
      have hm_inv : 1 / (m : ℝ) < 1 / 4 := by
        rw [div_lt_div_iff₀ hm_pos (by norm_num)]
        have hm10R : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
        linarith
      linarith
  have hbad₃ : ∑ S ∈ bad₃, w S < 1 / 4 := by
    let Bx : α → Finset (Finset α) := fun x =>
      Z.powerset.filter (fun S => (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card ^ 5 < n)
    have hsub : bad₃ ⊆ Z.biUnion Bx := by
      intro S hS
      obtain ⟨hSp, x, hx, hnot⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_biUnion.mpr ⟨x, (Finset.mem_sdiff.mp hx).1,
        Finset.mem_filter.mpr ⟨hSp, lt_of_not_ge hnot⟩⟩
    have hper_x : ∀ x ∈ Z, ∑ S ∈ Bx x, w S ≤ Real.exp (-(c * (m : ℝ))) := by
      intro x hxZ
      let Qx := Q.filter (fun F => x ∈ F)
      let Tx := Qx.image (fun F => F.erase x)
      have hTxZ : ∀ A ∈ Tx, A ⊆ Z := by
        intro A hA
        rcases Finset.mem_image.mp hA with ⟨F, hF, rfl⟩
        exact (Finset.erase_subset x F).trans (hQ4 F (Finset.mem_filter.mp hF).1).1
      have hTx3 : ∀ A ∈ Tx, A.card = 3 := by
        intro A hA
        rcases Finset.mem_image.mp hA with ⟨F, hF, rfl⟩
        have hFm := Finset.mem_filter.mp hF
        rw [Finset.card_erase_of_mem hFm.2, (hQ4 F hFm.1).2]
      have hTxdisj : ∀ A ∈ Tx, ∀ B ∈ Tx, A ≠ B → Disjoint A B := by
        intro A hA B hB hAB
        rcases Finset.mem_image.mp hA with ⟨F, hF, rfl⟩
        rcases Finset.mem_image.mp hB with ⟨G, hG, rfl⟩
        have hFm := Finset.mem_filter.mp hF
        have hGm := Finset.mem_filter.mp hG
        rw [Finset.disjoint_left]
        intro y hyF hyG
        have hyx : y ≠ x := Finset.ne_of_mem_erase hyF
        have hFG : F = G := hQpair F hFm.1 G hGm.1 x hFm.2 y (Finset.mem_of_mem_erase hyF)
          (ne_comm.mp hyx) hGm.2 (Finset.mem_of_mem_erase hyG)
        exact hAB (hFG ▸ rfl)
      have hTx_card : Tx.card = Qx.card := by
        refine Finset.card_image_of_injOn fun F₁ hF₁ F₂ hF₂ heq => ?_
        have hx1 : x ∈ F₁ := (Finset.mem_filter.mp hF₁).2
        have hx2 : x ∈ F₂ := (Finset.mem_filter.mp hF₂).2
        rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, heq]
      have hcount_eq : ∀ S : Finset α,
          (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card =
          (Tx.filter (fun A => A ⊆ S)).card := by
        intro S
        refine Finset.card_bij (fun F _ => F.erase x) ?_ ?_ ?_
        · intro F hF
          have hFm := Finset.mem_filter.mp hF
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨hFm.1, hFm.2.1⟩, rfl⟩, hFm.2.2⟩
        · intro F₁ hF₁ F₂ hF₂ heq
          have hx1 : x ∈ F₁ := (Finset.mem_filter.mp hF₁).2.1
          have hx2 : x ∈ F₂ := (Finset.mem_filter.mp hF₂).2.1
          rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, heq]
        · intro A hA
          have hAm := Finset.mem_filter.mp hA
          rcases Finset.mem_image.mp hAm.1 with ⟨F, hF, rfl⟩
          have hFm := Finset.mem_filter.mp hF
          exact ⟨F, Finset.mem_filter.mpr ⟨hFm.1, hFm.2, hAm.2⟩, rfl⟩
      have hmom : ∑ S ∈ Z.powerset,
          w S * (1 / 2 : ℝ) ^ (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card =
          (1 - p ^ 3 / 2) ^ Tx.card := by
        have hcongr : ∑ S ∈ Z.powerset,
            w S * (1 / 2 : ℝ) ^ (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card =
            ∑ S ∈ Z.powerset, w S * (1 / 2 : ℝ) ^ (Tx.filter (fun A => A ⊆ S)).card :=
          Finset.sum_congr rfl fun S _ => by rw [hcount_eq S]
        rw [hcongr, ProbR11H2R1H3R1H1.binomW_sum_pow_disjoint Tx Z hTxZ hTxdisj p (1 / 2)]
        have hprod : ∏ A ∈ Tx, (1 - p ^ A.card + 1 / 2 * p ^ A.card) =
            ∏ _A ∈ Tx, (1 - p ^ 3 / 2) := by
          refine Finset.prod_congr rfl fun A hA => ?_
          rw [hTx3 A hA]
          ring
        rw [hprod, Finset.prod_const]
      have hmom_le : (1 - p ^ 3 / 2) ^ Tx.card ≤ Real.exp (-(2 * c * (m : ℝ))) := by
        have hbase_nn : 0 ≤ 1 - p ^ 3 / 2 := by
          have hp3 : p ^ 3 ≤ 1 := by
            calc p ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hp0 hp1 3
              _ = 1 := one_pow 3
          linarith
        have hbase_le : 1 - p ^ 3 / 2 ≤ Real.exp (-(p ^ 3 / 2)) := by
          have := Real.add_one_le_exp (-(p ^ 3 / 2))
          linarith
        have hpow_le : (1 - p ^ 3 / 2) ^ Tx.card ≤ (Real.exp (-(p ^ 3 / 2))) ^ Tx.card :=
          pow_le_pow_left₀ hbase_nn hbase_le Tx.card
        rw [← Real.exp_nat_mul] at hpow_le
        refine hpow_le.trans (Real.exp_le_exp.mpr ?_)
        have hTx_ge : η * (m : ℝ) ^ 4 ≤ (Tx.card : ℝ) := by
          rw [hTx_card]
          have hdegx := hQdeg x hxZ
          have h1 : η * (m : ℝ) ^ 4 ≤ η * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hm4_le_nR (le_of_lt hη)
          linarith
        have hp3_eq : p ^ 3 / 2 = 1 / (1024 * (m : ℝ) ^ 3) := by
          dsimp only [p]
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
          field_simp [hmne]
          ring
        have hprod_ge : 2 * c * (m : ℝ) ≤ (Tx.card : ℝ) * (p ^ 3 / 2) := by
          rw [hp3_eq]
          have h1 : (η * (m : ℝ) ^ 4) * (1 / (1024 * (m : ℝ) ^ 3)) ≤
              (Tx.card : ℝ) * (1 / (1024 * (m : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_right hTx_ge (by positivity)
          have h2 : (η * (m : ℝ) ^ 4) * (1 / (1024 * (m : ℝ) ^ 3)) = 2 * c * (m : ℝ) := by
            dsimp only [c]
            have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
            field_simp [hmne]
            ring
          linarith
        linarith
      have hhalf_ge : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) h2
      have hmarkov : Real.exp (-(c * (m : ℝ))) * ∑ S ∈ Bx x, w S ≤
          Real.exp (-(2 * c * (m : ℝ))) := by
        calc Real.exp (-(c * (m : ℝ))) * ∑ S ∈ Bx x, w S
            = ∑ S ∈ Bx x, w S * Real.exp (-(c * (m : ℝ))) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun S _ => by ring
          _ ≤ ∑ S ∈ Bx x,
                w S * (1 / 2 : ℝ) ^ (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card := by
                refine Finset.sum_le_sum fun S hS => ?_
                have hX5 : (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card ^ 5 < n :=
                  (Finset.mem_filter.mp hS).2
                have hXle : ((Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card : ℝ) ≤
                    c * (m : ℝ) := by
                  by_contra hgt
                  push Not at hgt
                  have hcm_nn : 0 ≤ c * (m : ℝ) := by positivity
                  have hpow5 : (c * (m : ℝ)) ^ 5 <
                      ((Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card : ℝ) ^ 5 :=
                    pow_lt_pow_left₀ hgt hcm_nn (by norm_num)
                  have hX5R : ((Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card : ℝ) ^ 5 <
                      (n : ℝ) := by exact_mod_cast hX5
                  have hcm5 : (c * (m : ℝ)) ^ 5 = (c ^ 5 * (m : ℝ)) * (m : ℝ) ^ 4 := by ring
                  have hm4pos : (0 : ℝ) < (m : ℝ) ^ 4 := pow_pos hm_pos 4
                  nlinarith
                have hexp1 : Real.exp (-(c * (m : ℝ))) ≤
                    Real.exp (-((Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card : ℝ)) :=
                  Real.exp_le_exp.mpr (by linarith)
                have hexp2 :
                    Real.exp (-((Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card : ℝ)) ≤
                    (1 / 2 : ℝ) ^ (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card := by
                  have hrew :
                      Real.exp (-((Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card : ℝ)) =
                      (Real.exp (-1)) ^ (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card := by
                    rw [← Real.exp_nat_mul]
                    congr 1
                    ring
                  rw [hrew]
                  exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hhalf_ge _
                exact mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (hw_nn S)
          _ ≤ ∑ S ∈ Z.powerset,
                w S * (1 / 2 : ℝ) ^ (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun S _ _ => mul_nonneg (hw_nn S) (by positivity))
          _ = (1 - p ^ 3 / 2) ^ Tx.card := hmom
          _ ≤ Real.exp (-(2 * c * (m : ℝ))) := hmom_le
      have hfactor : Real.exp (-(2 * c * (m : ℝ))) =
          Real.exp (-(c * (m : ℝ))) * Real.exp (-(c * (m : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hfactor] at hmarkov
      exact le_of_mul_le_mul_left hmarkov (Real.exp_pos _)
    have hsum_le : ∑ S ∈ bad₃, w S ≤ (n : ℝ) * Real.exp (-(c * (m : ℝ))) := by
      calc ∑ S ∈ bad₃, w S
          ≤ ∑ S ∈ Z.biUnion Bx, w S :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => hw_nn S)
        _ ≤ ∑ x ∈ Z, ∑ S ∈ Bx x, w S :=
            ProbR11H2R1H3R1H1.sum_biUnion_le_of_nonneg hw_nn
        _ ≤ ∑ _x ∈ Z, Real.exp (-(c * (m : ℝ))) := Finset.sum_le_sum hper_x
        _ = (n : ℝ) * Real.exp (-(c * (m : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hexp_big : 8 * (m : ℝ) ^ 4 < Real.exp (c * (m : ℝ)) := by
      have h1 := ProbR11H2R1H3R1H1.pow_five_div_le_exp (by positivity : 0 ≤ c * (m : ℝ))
      have h2 : (c * (m : ℝ)) ^ 5 / 3125 = (c ^ 5 * (m : ℝ) / 3125) * (m : ℝ) ^ 4 := by ring
      have hm4pos : (0 : ℝ) < (m : ℝ) ^ 4 := pow_pos hm_pos 4
      nlinarith
    have hfinal : (n : ℝ) * Real.exp (-(c * (m : ℝ))) < 1 / 4 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      linarith
    linarith
  let bad := bad₁ ∪ bad₂ ∪ bad₃
  have hbad_sub : bad ⊆ Z.powerset := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact Finset.filter_subset _ _
    · exact Finset.filter_subset _ _
    · exact Finset.filter_subset _ _
  have hbad_sum : ∑ S ∈ bad, w S < 1 := by
    have h12 : ∑ S ∈ bad₁ ∪ bad₂, w S ≤ (∑ S ∈ bad₁, w S) + (∑ S ∈ bad₂, w S) :=
      ProbR11H2R1H3R1H1.sum_union_le_of_nonneg hw_nn
    have h123 : ∑ S ∈ bad, w S ≤ (∑ S ∈ bad₁ ∪ bad₂, w S) + (∑ S ∈ bad₃, w S) :=
      ProbR11H2R1H3R1H1.sum_union_le_of_nonneg hw_nn
    linarith
  have hne : bad ≠ Z.powerset := by
    intro heq
    rw [heq, ProbR11H2R1H3R1H1.binomW_sum_eq_one] at hbad_sum
    linarith
  have hdiff_ne : (Z.powerset \ bad).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsup
    exact hne (Finset.Subset.antisymm hbad_sub hsup)
  obtain ⟨S, hS⟩ := hdiff_ne
  obtain ⟨hSp, hSnot⟩ := Finset.mem_sdiff.mp hS
  have hnot1 : S ∉ bad₁ := fun h =>
    hSnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hnot2 : S ∉ bad₂ := fun h =>
    hSnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hnot3 : S ∉ bad₃ := fun h =>
    hSnot (Finset.mem_union_right _ h)
  have hcond1 : S.card ^ 4 ≤ n ^ 3 := by
    by_contra h
    exact hnot1 (Finset.mem_filter.mpr ⟨hSp, h⟩)
  have hcond2 : Q.card ≤ 2 * (Q.filter (fun F => Disjoint F S)).card := by
    by_contra h
    exact hnot2 (Finset.mem_filter.mpr ⟨hSp, h⟩)
  have hcond3 : ∀ x ∈ Z \ S, n ≤ (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card ^ 5 := by
    intro x hx
    by_contra h
    exact hnot3 (Finset.mem_filter.mpr ⟨hSp, x, hx, h⟩)
  exact ⟨S, Finset.mem_powerset.mp hSp, hcond1, hcond2, hcond3⟩
