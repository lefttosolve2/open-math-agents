import OMAStatements.S_mo_398425

namespace OMA.S_mo_398425

private lemma my_mul_sum {α K : Type*} [Field K] (s : Finset α) (f : α → K) (a : K) :
    a * (∑ x ∈ s, f x) = ∑ x ∈ s, a * f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, mul_add, ih]

private lemma my_sum_mul {α K : Type*} [Field K] (s : Finset α) (f : α → K) (a : K) :
    (∑ x ∈ s, f x) * a = ∑ x ∈ s, f x * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_mul, ih]

private lemma my_sum_div {α K : Type*} [Field K] (s : Finset α) (f : α → K) (a : K) :
    (∑ x ∈ s, f x) / a = ∑ x ∈ s, f x / a := by
  simp only [div_eq_mul_inv]
  exact my_sum_mul s f a⁻¹

private lemma sum_sq_nonneg {α K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (f : α → K) : 0 ≤ ∑ x ∈ X, f x * f x :=
  Finset.sum_nonneg (fun x _ => mul_self_nonneg (f x))

private lemma sum_sq_eq_zero_iff {α K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (f : α → K) : (∑ x ∈ X, f x * f x) = 0 ↔ ∀ x ∈ X, f x = 0 := by
  constructor
  · intro h x hx
    have hle : f x * f x ≤ ∑ y ∈ X, f y * f y :=
      Finset.single_le_sum (fun y _ => mul_self_nonneg (f y)) hx
    rw [h] at hle
    have h0 : f x * f x = 0 := le_antisymm hle (mul_self_nonneg (f x))
    exact mul_self_eq_zero.mp h0
  · intro h
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [h x hx, mul_zero]

private lemma farkas_lemma {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (S : Finset ι) (w : ι → α → K) (b : α → K)
    (hdual : ∀ h : α → K, (∀ γ ∈ S, 0 ≤ ∑ x ∈ X, h x * w γ x) → 0 ≤ ∑ x ∈ X, h x * b x) :
    ∃ c : ι → K, (∀ γ ∈ S, 0 ≤ c γ) ∧ (∀ x ∈ X, b x = ∑ γ ∈ S, c γ * w γ x) := by
  classical
  induction S using Finset.induction_on generalizing b w with
  | empty =>
    refine ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), fun x hx => ?_⟩
    simp only [Finset.sum_empty]
    have hneg : 0 ≤ ∑ y ∈ X, (-b y) * b y :=
      hdual (fun y => -b y) (fun _ h => absurd h (Finset.notMem_empty _))
    have hrew : (∑ y ∈ X, (-b y) * b y) = -(∑ y ∈ X, b y * b y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun y _ => neg_mul (b y) (b y))
    rw [hrew, neg_nonneg] at hneg
    have hzero : (∑ y ∈ X, b y * b y) = 0 := le_antisymm hneg (sum_sq_nonneg X b)
    exact (sum_sq_eq_zero_iff X b).mp hzero x hx
  | insert a s ha ih =>
    by_cases hs : ∀ h : α → K, (∀ γ ∈ s, 0 ≤ ∑ x ∈ X, h x * w γ x) → 0 ≤ ∑ x ∈ X, h x * b x
    · rcases ih w b hs with ⟨c, hc_nn, hc_eq⟩
      refine ⟨fun γ => if γ = a then 0 else c γ, ?_, ?_⟩
      · intro γ hγ
        dsimp only
        rcases Finset.mem_insert.mp hγ with hγa | hγs
        · simp [hγa]
        · have hne : γ ≠ a := fun h => ha (h ▸ hγs)
          simp [hne, hc_nn γ hγs]
      · intro x hx
        rw [Finset.sum_insert ha]
        dsimp only
        rw [if_pos rfl, zero_mul, zero_add, hc_eq x hx]
        refine Finset.sum_congr rfl (fun γ hγs => ?_)
        have hne : γ ≠ a := fun h => ha (h ▸ hγs)
        simp [hne]
    · push Not at hs
      rcases hs with ⟨h₀, hh₀_s, hh₀_b⟩
      have hh₀_a : (∑ x ∈ X, h₀ x * w a x) < 0 := by
        by_contra hge
        push Not at hge
        have hpos := hdual h₀ (fun γ hγ => by
          rcases Finset.mem_insert.mp hγ with hγa | hγs
          · rw [hγa]
            exact hge
          · exact hh₀_s γ hγs)
        exact not_lt_of_ge hpos hh₀_b
      have hh₀_a_ne : (∑ x ∈ X, h₀ x * w a x) ≠ 0 := ne_of_lt hh₀_a
      let dot : (α → K) → (α → K) → K := fun u v => ∑ x ∈ X, u x * v x
      let proj : (α → K) → α → K := fun v x => v x - (dot h₀ v / dot h₀ (w a)) * w a x
      have hdot_proj : ∀ u v : α → K,
          dot u (proj v) = dot (fun x => u x - (dot u (w a) / dot h₀ (w a)) * h₀ x) v := by
        intro u v
        have h1 : dot u (proj v) = dot u v - (dot h₀ v / dot h₀ (w a)) * dot u (w a) := by
          dsimp only [dot, proj]
          simp only [mul_sub, Finset.sum_sub_distrib]
          congr 1
          rw [my_mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [mul_left_comm]
        have h2 : dot (fun x => u x - (dot u (w a) / dot h₀ (w a)) * h₀ x) v =
            dot u v - (dot u (w a) / dot h₀ (w a)) * dot h₀ v := by
          dsimp only [dot]
          simp only [sub_mul, Finset.sum_sub_distrib]
          congr 1
          rw [my_mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [mul_assoc]
        rw [h1, h2]
        congr 1
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (dot h₀ v)]
      have hdual_proj : ∀ h₁ : α → K,
          (∀ γ ∈ s, 0 ≤ ∑ x ∈ X, h₁ x * proj (w γ) x) → 0 ≤ ∑ x ∈ X, h₁ x * proj b x := by
        intro h₁ hh₁
        let h : α → K := fun x => h₁ x - (dot h₁ (w a) / dot h₀ (w a)) * h₀ x
        have heq_b : (∑ x ∈ X, h₁ x * proj b x) = ∑ x ∈ X, h x * b x := hdot_proj h₁ b
        rw [heq_b]
        refine hdual h (fun γ hγ => ?_)
        rcases Finset.mem_insert.mp hγ with hγa | hγs
        · rw [hγa]
          have ha0 : (∑ x ∈ X, h x * w a x) = 0 := by
            have : (∑ x ∈ X, h x * w a x) = dot h₁ (w a) - (dot h₁ (w a) / dot h₀ (w a)) * dot h₀ (w a) := by
              dsimp only [h, dot]
              simp only [sub_mul, Finset.sum_sub_distrib]
              congr 1
              rw [my_mul_sum]
              refine Finset.sum_congr rfl (fun x _ => mul_assoc _ _ _)
            rw [this, div_mul_cancel₀ _ hh₀_a_ne, sub_self]
          rw [ha0]
        · have heq_γ : (∑ x ∈ X, h x * w γ x) = ∑ x ∈ X, h₁ x * proj (w γ) x :=
            (hdot_proj h₁ (w γ)).symm
          rw [heq_γ]
          exact hh₁ γ hγs
      rcases ih (fun γ => proj (w γ)) (proj b) hdual_proj with ⟨c, hc_nn, hc_eq⟩
      let μ : K := (dot h₀ b - ∑ γ ∈ s, c γ * dot h₀ (w γ)) / dot h₀ (w a)
      have hμ_nn : 0 ≤ μ := by
        have hsum_nn : 0 ≤ ∑ γ ∈ s, c γ * dot h₀ (w γ) :=
          Finset.sum_nonneg (fun γ hγ => mul_nonneg (hc_nn γ hγ) (hh₀_s γ hγ))
        have hnum_neg : dot h₀ b - ∑ γ ∈ s, c γ * dot h₀ (w γ) < 0 :=
          sub_neg.mpr (lt_of_lt_of_le hh₀_b hsum_nn)
        exact le_of_lt (div_pos_of_neg_of_neg hnum_neg hh₀_a)
      refine ⟨fun γ => if γ = a then μ else c γ, ?_, ?_⟩
      · intro γ hγ
        dsimp only
        rcases Finset.mem_insert.mp hγ with hγa | hγs
        · simp [hγa, hμ_nn]
        · have hne : γ ≠ a := fun h => ha (h ▸ hγs)
          simp [hne, hc_nn γ hγs]
      · intro x hx
        rw [Finset.sum_insert ha]
        dsimp only
        rw [if_pos rfl]
        have hrest : (∑ γ ∈ s, (if γ = a then μ else c γ) * w γ x) = ∑ γ ∈ s, c γ * w γ x := by
          refine Finset.sum_congr rfl (fun γ hγs => ?_)
          have hne : γ ≠ a := fun h => ha (h ▸ hγs)
          simp [hne]
        rw [hrest]
        have hpx := hc_eq x hx
        dsimp only [proj] at hpx
        have hsum_proj : (∑ γ ∈ s, c γ * (w γ x - dot h₀ (w γ) / dot h₀ (w a) * w a x)) =
            (∑ γ ∈ s, c γ * w γ x) - ((∑ γ ∈ s, c γ * dot h₀ (w γ)) / dot h₀ (w a)) * w a x := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          congr 1
          rw [my_sum_div, my_sum_mul]
          refine Finset.sum_congr rfl (fun γ _ => ?_)
          rw [mul_div_assoc, mul_assoc]
        rw [hsum_proj] at hpx
        have hμ_eq : μ * w a x =
            (dot h₀ b / dot h₀ (w a)) * w a x - ((∑ γ ∈ s, c γ * dot h₀ (w γ)) / dot h₀ (w a)) * w a x := by
          dsimp only [μ]
          rw [sub_div, sub_mul]
        rw [hμ_eq]
        have hbx : b x = (∑ γ ∈ s, c γ * w γ x) -
            ((∑ γ ∈ s, c γ * dot h₀ (w γ)) / dot h₀ (w a)) * w a x +
            (dot h₀ b / dot h₀ (w a)) * w a x := eq_add_of_sub_eq hpx
        rw [hbx]
        rw [sub_add_eq_add_sub, add_comm (∑ γ ∈ s, c γ * w γ x), sub_add_eq_add_sub]

private lemma beurlingDual_iff_conicHull {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K) (ρ : α → K) :
    SatisfiesBeurlingDual X Γ hΓ w ρ ↔ InMinimalConicHull X Γ hΓ w ρ := by
  classical
  constructor
  · intro hdual
    let Γ₀ : Finset ι := Γ.filter (fun γ => curveLen X (w γ) ρ = familyLen X Γ hΓ w ρ)
    have hdual₀ : ∀ h : α → K, (∀ γ ∈ Γ₀, 0 ≤ ∑ x ∈ X, h x * w γ x) → 0 ≤ ∑ x ∈ X, h x * ρ x := by
      intro h hh
      refine hdual h (fun γ hγ hmin => hh γ (Finset.mem_filter.mpr ⟨hγ, hmin⟩))
    rcases farkas_lemma X Γ₀ w ρ hdual₀ with ⟨c, hc_nn, hc_eq⟩
    refine ⟨fun γ => if γ ∈ Γ₀ then c γ else 0, ?_, ?_, ?_⟩
    · intro γ _
      dsimp only
      split_ifs with hγ₀
      · exact hc_nn γ hγ₀
      · exact le_refl 0
    · intro γ hγ hne
      dsimp only
      have hnot : γ ∉ Γ₀ := fun hm => hne (Finset.mem_filter.mp hm).2
      simp [hnot]
    · intro x hx
      rw [hc_eq x hx]
      have hsum : (∑ γ ∈ Γ, (if γ ∈ Γ₀ then c γ else 0) * w γ x) =
          ∑ γ ∈ Γ₀, c γ * w γ x := by
        have hsub : Γ₀ ⊆ Γ := Finset.filter_subset _ _
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl (fun γ hγ₀ => by simp [hγ₀])
        · intro γ _ hnot
          simp [hnot]
      exact hsum.symm
  · rintro ⟨c, hc_nn, hc_supp, hc_eq⟩ h hh
    have hrew : (∑ x ∈ X, h x * ρ x) = ∑ γ ∈ Γ, c γ * curveLen X (w γ) h := by
      calc
        ∑ x ∈ X, h x * ρ x = ∑ x ∈ X, h x * (∑ γ ∈ Γ, c γ * w γ x) :=
          Finset.sum_congr rfl (fun x hx => by rw [hc_eq x hx])
        _ = ∑ x ∈ X, ∑ γ ∈ Γ, c γ * (h x * w γ x) :=
          Finset.sum_congr rfl (fun x _ => by
            rw [my_mul_sum]
            refine Finset.sum_congr rfl (fun γ _ => by rw [mul_left_comm]))
        _ = ∑ γ ∈ Γ, ∑ x ∈ X, c γ * (h x * w γ x) := Finset.sum_comm
        _ = ∑ γ ∈ Γ, c γ * curveLen X (w γ) h :=
          Finset.sum_congr rfl (fun γ _ => by
            rw [← my_mul_sum]
            rfl)
    rw [hrew]
    refine Finset.sum_nonneg (fun γ hγ => ?_)
    by_cases hmin : curveLen X (w γ) ρ = familyLen X Γ hΓ w ρ
    · exact mul_nonneg (hc_nn γ hγ) (hh γ hγ hmin)
    · rw [hc_supp γ hγ hmin, zero_mul]

private lemma curveLen_sub {α K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (w f g : α → K) :
    curveLen X w (fun x => f x - g x) = curveLen X w f - curveLen X w g := by
  dsimp only [curveLen]
  simp only [sub_mul, Finset.sum_sub_distrib]

private lemma curveLen_smul {α K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (w f : α → K) (t : K) :
    curveLen X w (fun x => t * f x) = t * curveLen X w f := by
  dsimp only [curveLen]
  rw [my_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => mul_assoc t (f x) (w x))

private lemma sq_sub_identity {K : Type*} [Field K] (u v : K) :
    (u - v) * (u - v) = u * u - v * v - 2 * ((u - v) * v) := by
  have h1 : (u - v) * (u - v) + 2 * ((u - v) * v) + v * v = u * u := by
    have h2 : ((u - v) + v) * ((u - v) + v) = u * u := by rw [sub_add_cancel]
    rw [← h2, add_mul, mul_add, mul_add, two_mul, mul_comm v (u - v)]
    rw [add_assoc, add_assoc, add_assoc]
  have h3 : (u - v) * (u - v) + 2 * ((u - v) * v) = u * u - v * v :=
    eq_sub_of_add_eq h1
  exact eq_sub_of_add_eq h3

private lemma beurlingDual_imp_extremal_and_eq {α ι K : Type*} [Field K] [LinearOrder K]
    [IsOrderedRing K]
    (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (hw_nn : ∀ γ ∈ Γ, ∀ x ∈ X, 0 ≤ w γ x)
    (ρ : α → K) (hρ_nn : ∀ x ∈ X, 0 ≤ ρ x) (hρ_E : 0 < energy X ρ)
    (hρ_L : 0 < familyLen X Γ hΓ w ρ)
    (hdual : SatisfiesBeurlingDual X Γ hΓ w ρ) :
    IsExtremal X Γ hΓ w ρ ∧
    (∀ σ : α → K, (∀ x ∈ X, 0 ≤ σ x) → 0 < energy X σ → 0 < familyLen X Γ hΓ w σ →
      familyLen X Γ hΓ w σ ^ 2 / energy X σ = familyLen X Γ hΓ w ρ ^ 2 / energy X ρ →
      ∀ x ∈ X, σ x = (familyLen X Γ hΓ w σ / familyLen X Γ hΓ w ρ) * ρ x) := by
  have hmain_step : ∀ σ : α → K, 0 < energy X σ → 0 < familyLen X Γ hΓ w σ →
      0 ≤ (familyLen X Γ hΓ w ρ / familyLen X Γ hΓ w σ) ^ 2 * energy X σ - energy X ρ ∧
      ((familyLen X Γ hΓ w ρ / familyLen X Γ hΓ w σ) ^ 2 * energy X σ - energy X ρ = 0 →
        ∀ x ∈ X, (familyLen X Γ hΓ w ρ / familyLen X Γ hΓ w σ) * σ x - ρ x = 0) := by
    intro σ _ hσ_L
    let t : K := familyLen X Γ hΓ w ρ / familyLen X Γ hΓ w σ
    have ht_pos : 0 < t := div_pos hρ_L hσ_L
    let h : α → K := fun x => t * σ x - ρ x
    have hh_ge : ∀ γ ∈ Γ, curveLen X (w γ) ρ = familyLen X Γ hΓ w ρ → 0 ≤ curveLen X (w γ) h := by
      intro γ hγ hmin
      rw [curveLen_sub, curveLen_smul, hmin]
      have hle : familyLen X Γ hΓ w σ ≤ curveLen X (w γ) σ := Finset.inf'_le _ hγ
      have hmul : t * familyLen X Γ hΓ w σ ≤ t * curveLen X (w γ) σ :=
        mul_le_mul_of_nonneg_left hle (le_of_lt ht_pos)
      have htc : t * familyLen X Γ hΓ w σ = familyLen X Γ hΓ w ρ :=
        div_mul_cancel₀ _ (ne_of_gt hσ_L)
      rw [htc] at hmul
      exact sub_nonneg.mpr hmul
    have hinner : 0 ≤ ∑ x ∈ X, h x * ρ x := hdual h hh_ge
    have hsq_id : (∑ x ∈ X, h x * h x) =
        t ^ 2 * energy X σ - energy X ρ - 2 * (∑ x ∈ X, h x * ρ x) := by
      have hpt : ∀ x ∈ X, h x * h x =
          t ^ 2 * (σ x * σ x) - ρ x * ρ x - 2 * (h x * ρ x) := by
        intro x _
        dsimp only [h]
        rw [sq_sub_identity (t * σ x) (ρ x), sq]
        have h1 : t * σ x * (t * σ x) = t * t * (σ x * σ x) := by
          rw [mul_assoc, mul_left_comm (σ x), ← mul_assoc]
        rw [h1]
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← my_mul_sum, ← my_mul_sum]
      rfl
    have hsq_nn : 0 ≤ ∑ x ∈ X, h x * h x := sum_sq_nonneg X h
    have h2inner : 0 ≤ 2 * (∑ x ∈ X, h x * ρ x) := by
      rw [two_mul]
      exact add_nonneg hinner hinner
    refine ⟨?_, ?_⟩
    · have hsub : 0 ≤ t ^ 2 * energy X σ - energy X ρ - 2 * (∑ x ∈ X, h x * ρ x) :=
        hsq_id ▸ hsq_nn
      exact le_trans h2inner (sub_nonneg.mp hsub)
    · intro hzero
      rw [hzero, zero_sub] at hsq_id
      have hneg : ∑ x ∈ X, h x * h x ≤ 0 := by
        rw [hsq_id]
        exact neg_nonpos.mpr h2inner
      have hsq0 : ∑ x ∈ X, h x * h x = 0 := le_antisymm hneg hsq_nn
      exact (sum_sq_eq_zero_iff X h).mp hsq0
  refine ⟨⟨hρ_nn, hρ_E, fun σ hσ_nn_pt hσ_E => ?_⟩, ?_⟩
  · by_cases hσ_L : familyLen X Γ hΓ w σ ≤ 0
    · have hσ_nn : 0 ≤ familyLen X Γ hΓ w σ := by
        refine (Finset.le_inf'_iff hΓ _).mpr (fun γ hγ => ?_)
        exact Finset.sum_nonneg (fun x hx => mul_nonneg (hσ_nn_pt x hx) (hw_nn γ hγ x hx))
      have h0 : familyLen X Γ hΓ w σ = 0 := le_antisymm hσ_L hσ_nn
      rw [h0, zero_pow (by decide : 2 ≠ 0), zero_div]
      exact div_nonneg (sq_nonneg _) (le_of_lt hρ_E)
    · push Not at hσ_L
      have hge := (hmain_step σ hσ_E hσ_L).1
      have hge' : energy X ρ ≤ (familyLen X Γ hΓ w ρ / familyLen X Γ hΓ w σ) ^ 2 * energy X σ :=
        sub_nonneg.mp hge
      have hσL_sq : 0 < familyLen X Γ hΓ w σ ^ 2 := sq_pos_of_pos hσ_L
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hσL_sq] at hge'
      rw [div_le_div_iff₀ hσ_E hρ_E]
      simpa [mul_comm] using hge'
  · intro σ _ hσ_E hσ_L heq
    have hσL_sq : 0 < familyLen X Γ hΓ w σ ^ 2 := sq_pos_of_pos hσ_L
    have hzero : (familyLen X Γ hΓ w ρ / familyLen X Γ hΓ w σ) ^ 2 * energy X σ - energy X ρ = 0 := by
      have hmul : familyLen X Γ hΓ w σ ^ 2 * energy X ρ = familyLen X Γ hΓ w ρ ^ 2 * energy X σ :=
        (div_eq_div_iff (ne_of_gt hσ_E) (ne_of_gt hρ_E)).mp heq
      rw [div_pow, div_mul_eq_mul_div, ← hmul, mul_comm (familyLen X Γ hΓ w σ ^ 2),
        mul_div_cancel_right₀ _ (ne_of_gt hσL_sq), sub_self]
    have hpt := (hmain_step σ hσ_E hσ_L).2 hzero
    intro x hx
    have h0 := sub_eq_zero.mp (hpt x hx)
    have hinv : (familyLen X Γ hΓ w σ / familyLen X Γ hΓ w ρ) *
        (familyLen X Γ hΓ w ρ / familyLen X Γ hΓ w σ) = 1 := by
      rw [div_mul_div_comm, mul_comm (familyLen X Γ hΓ w σ), div_self (ne_of_gt (mul_pos hρ_L hσ_L))]
    calc
      σ x = 1 * σ x := (one_mul _).symm
      _ = ((familyLen X Γ hΓ w σ / familyLen X Γ hΓ w ρ) *
            (familyLen X Γ hΓ w ρ / familyLen X Γ hΓ w σ)) * σ x := by rw [hinv]
      _ = (familyLen X Γ hΓ w σ / familyLen X Γ hΓ w ρ) *
            ((familyLen X Γ hΓ w ρ / familyLen X Γ hΓ w σ) * σ x) := mul_assoc _ _ _
      _ = (familyLen X Γ hΓ w σ / familyLen X Γ hΓ w ρ) * ρ x := by rw [h0]

private lemma exists_pos_le_all {β K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (s : Finset β) (f : β → K) (hf : ∀ b ∈ s, 0 < f b) :
    ∃ ε : K, 0 < ε ∧ ∀ b ∈ s, ε ≤ f b := by
  by_cases hs : s.Nonempty
  · refine ⟨s.inf' hs f, (Finset.lt_inf'_iff hs).mpr hf, fun b hb => Finset.inf'_le f hb⟩
  · refine ⟨1, zero_lt_one, fun b hb => absurd ⟨b, hb⟩ hs⟩

private lemma extremal_imp_beurlingDual {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (hw_nn : ∀ γ ∈ Γ, ∀ x ∈ X, 0 ≤ w γ x)
    (ρ : α → K) (hρ_L : 0 < familyLen X Γ hΓ w ρ)
    (hext : IsExtremal X Γ hΓ w ρ) :
    SatisfiesBeurlingDual X Γ hΓ w ρ := by
  classical
  rcases hext with ⟨hρ_nn, hρ_E, hmax⟩
  intro h hh
  by_contra hneg
  push Not at hneg
  let h' : α → K := fun x => if ρ x = 0 then max (h x) 0 else h x
  have hh'_ge : ∀ x, h x ≤ h' x := by
    intro x
    dsimp only [h']
    split_ifs
    · exact le_max_left _ _
    · exact le_refl _
  have hh'_inner : (∑ x ∈ X, h' x * ρ x) = ∑ x ∈ X, h x * ρ x := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    dsimp only [h']
    split_ifs with h0
    · rw [h0, mul_zero, mul_zero]
    · rfl
  have hh'_neg : (∑ x ∈ X, h' x * ρ x) < 0 := hh'_inner.symm ▸ hneg
  have hh'_len : ∀ γ ∈ Γ, curveLen X (w γ) ρ = familyLen X Γ hΓ w ρ → 0 ≤ curveLen X (w γ) h' := by
    intro γ hγ hmin
    refine le_trans (hh γ hγ hmin) ?_
    refine Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right (hh'_ge x) (hw_nn γ hγ x hx))
  let X_neg : Finset α := X.filter (fun x => 0 < ρ x ∧ h' x < 0)
  have hX_pos : ∀ x ∈ X_neg, 0 < ρ x / (-h' x) := by
    intro x hx
    have hmem := (Finset.mem_filter.mp hx).2
    exact div_pos hmem.1 (neg_pos.mpr hmem.2)
  rcases exists_pos_le_all X_neg (fun x => ρ x / (-h' x)) hX_pos with ⟨ε₁, hε₁_pos, hε₁_le⟩
  let Γ_pos : Finset ι := Γ.filter (fun γ => familyLen X Γ hΓ w ρ < curveLen X (w γ) ρ ∧
    curveLen X (w γ) h' < 0)
  have hΓ_pos : ∀ γ ∈ Γ_pos, 0 < (curveLen X (w γ) ρ - familyLen X Γ hΓ w ρ) /
      (-curveLen X (w γ) h') := by
    intro γ hγ
    have hmem := (Finset.mem_filter.mp hγ).2
    exact div_pos (sub_pos.mpr hmem.1) (neg_pos.mpr hmem.2)
  rcases exists_pos_le_all Γ_pos
      (fun γ => (curveLen X (w γ) ρ - familyLen X Γ hΓ w ρ) / (-curveLen X (w γ) h')) hΓ_pos with
    ⟨ε₂, hε₂_pos, hε₂_le⟩
  let ε₃ : K := if 0 < energy X h' then (-(∑ x ∈ X, h' x * ρ x)) / energy X h' else 1
  have hε₃_pos : 0 < ε₃ := by
    dsimp only [ε₃]
    split_ifs with hE
    · exact div_pos (neg_pos.mpr hh'_neg) hE
    · exact zero_lt_one
  let ε : K := min ε₁ (min ε₂ ε₃)
  have hε_pos : 0 < ε := lt_min hε₁_pos (lt_min hε₂_pos hε₃_pos)
  have hε_le1 : ε ≤ ε₁ := min_le_left _ _
  have hε_le2 : ε ≤ ε₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le3 : ε ≤ ε₃ := le_trans (min_le_right _ _) (min_le_right _ _)
  let σ : α → K := fun x => ρ x + ε * h' x
  have hσ_nn : ∀ x ∈ X, 0 ≤ σ x := by
    intro x hx
    dsimp only [σ]
    by_cases hρ0 : ρ x = 0
    · have hh'0 : 0 ≤ h' x := by
        dsimp only [h']
        rw [if_pos hρ0]
        exact le_max_right _ _
      rw [hρ0, zero_add]
      exact mul_nonneg (le_of_lt hε_pos) hh'0
    · have hρ_pos : 0 < ρ x := lt_of_le_of_ne (hρ_nn x hx) (Ne.symm hρ0)
      by_cases hh'0 : 0 ≤ h' x
      · exact add_nonneg (le_of_lt hρ_pos) (mul_nonneg (le_of_lt hε_pos) hh'0)
      · push Not at hh'0
        have hxmem : x ∈ X_neg := Finset.mem_filter.mpr ⟨hx, hρ_pos, hh'0⟩
        have hle : ε ≤ ρ x / (-h' x) := le_trans hε_le1 (hε₁_le x hxmem)
        have hmul : ε * (-h' x) ≤ ρ x := (le_div_iff₀ (neg_pos.mpr hh'0)).mp hle
        rw [mul_neg] at hmul
        exact neg_le_iff_add_nonneg.mp hmul
  have hσ_len_ge : familyLen X Γ hΓ w ρ ≤ familyLen X Γ hΓ w σ := by
    refine (Finset.le_inf'_iff hΓ _).mpr (fun γ hγ => ?_)
    have hlin : curveLen X (w γ) σ = curveLen X (w γ) ρ + ε * curveLen X (w γ) h' := by
      dsimp only [curveLen, σ]
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [my_mul_sum]
      refine Finset.sum_congr rfl (fun x _ => mul_assoc ε (h' x) (w γ x))
    rw [hlin]
    have hge_min : familyLen X Γ hΓ w ρ ≤ curveLen X (w γ) ρ := Finset.inf'_le _ hγ
    by_cases hmin : curveLen X (w γ) ρ = familyLen X Γ hΓ w ρ
    · rw [hmin]
      exact le_add_of_nonneg_right (mul_nonneg (le_of_lt hε_pos) (hh'_len γ hγ hmin))
    · have hlt_min : familyLen X Γ hΓ w ρ < curveLen X (w γ) ρ :=
        lt_of_le_of_ne hge_min (Ne.symm hmin)
      by_cases hlen0 : 0 ≤ curveLen X (w γ) h'
      · exact le_add_of_le_of_nonneg (le_of_lt hlt_min) (mul_nonneg (le_of_lt hε_pos) hlen0)
      · push Not at hlen0
        have hγmem : γ ∈ Γ_pos := Finset.mem_filter.mpr ⟨hγ, hlt_min, hlen0⟩
        have hle : ε ≤ (curveLen X (w γ) ρ - familyLen X Γ hΓ w ρ) / (-curveLen X (w γ) h') :=
          le_trans hε_le2 (hε₂_le γ hγmem)
        have hmul : ε * (-curveLen X (w γ) h') ≤ curveLen X (w γ) ρ - familyLen X Γ hΓ w ρ :=
          (le_div_iff₀ (neg_pos.mpr hlen0)).mp hle
        rw [mul_neg] at hmul
        have h1 := neg_le_iff_add_nonneg.mp hmul
        rw [sub_add_eq_add_sub] at h1
        exact sub_nonneg.mp h1
  have hσ_E_pos : 0 < energy X σ := by
    have hnn : 0 ≤ energy X σ := sum_sq_nonneg X σ
    refine lt_of_le_of_ne hnn (fun h0 => ?_)
    have hall0 : ∀ x ∈ X, σ x = 0 := (sum_sq_eq_zero_iff X σ).mp h0.symm
    have ⟨γ₀, hγ₀⟩ := hΓ
    have hlen0 : curveLen X (w γ₀) σ = 0 :=
      Finset.sum_eq_zero (fun x hx => by rw [hall0 x hx, zero_mul])
    have hle0 : familyLen X Γ hΓ w σ ≤ 0 := by
      rw [← hlen0]
      exact Finset.inf'_le _ hγ₀
    exact not_lt_of_ge (le_trans hσ_len_ge hle0) hρ_L
  have hσ_E_lt : energy X σ < energy X ρ := by
    have hexp : energy X σ = energy X ρ + ε * (2 * (∑ x ∈ X, h' x * ρ x) + ε * energy X h') := by
      dsimp only [energy, σ]
      have hpt : ∀ x ∈ X, (ρ x + ε * h' x) * (ρ x + ε * h' x) =
          ρ x * ρ x + (ε * (2 * (h' x * ρ x)) + ε * (ε * (h' x * h' x))) := by
        intro x _
        rw [add_mul, mul_add, mul_add, two_mul, mul_add]
        have h1 : ρ x * (ε * h' x) = ε * (h' x * ρ x) := by
          rw [mul_left_comm, mul_comm (ρ x)]
        have h2 : ε * h' x * ρ x = ε * (h' x * ρ x) := mul_assoc _ _ _
        have h3 : ε * h' x * (ε * h' x) = ε * (ε * (h' x * h' x)) := by
          rw [mul_assoc, mul_left_comm (h' x), ← mul_assoc, mul_assoc]
        rw [h1, h2, h3, add_assoc, add_assoc]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      rw [mul_add, ← my_mul_sum, ← my_mul_sum, ← my_mul_sum, ← my_mul_sum]
    have hbracket : 2 * (∑ x ∈ X, h' x * ρ x) + ε * energy X h' < 0 := by
      by_cases hE : 0 < energy X h'
      · have hle : ε ≤ (-(∑ x ∈ X, h' x * ρ x)) / energy X h' := by
          simpa [ε₃, hE] using hε_le3
        have hmul : ε * energy X h' ≤ -(∑ x ∈ X, h' x * ρ x) := (le_div_iff₀ hE).mp hle
        rw [two_mul]
        calc
          (∑ x ∈ X, h' x * ρ x) + (∑ x ∈ X, h' x * ρ x) + ε * energy X h'
              ≤ (∑ x ∈ X, h' x * ρ x) + (∑ x ∈ X, h' x * ρ x) + (-(∑ x ∈ X, h' x * ρ x)) :=
            add_le_add (le_refl _) hmul
          _ = ∑ x ∈ X, h' x * ρ x := by rw [add_assoc, add_neg_cancel, add_zero]
          _ < 0 := hh'_neg
      · have hE0 : energy X h' = 0 := le_antisymm (not_lt.mp hE) (sum_sq_nonneg X h')
        rw [hE0, mul_zero, add_zero, two_mul]
        exact add_neg hh'_neg hh'_neg
    rw [hexp]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hε_pos hbracket)
  have hbetter : familyLen X Γ hΓ w ρ ^ 2 / energy X ρ < familyLen X Γ hΓ w σ ^ 2 / energy X σ := by
    have hsq_le : familyLen X Γ hΓ w ρ ^ 2 ≤ familyLen X Γ hΓ w σ ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hσ_len_ge hσ_len_ge (le_of_lt hρ_L) (le_trans (le_of_lt hρ_L) hσ_len_ge)
    have hρL_sq : 0 < familyLen X Γ hΓ w ρ ^ 2 := sq_pos_of_pos hρ_L
    calc
      familyLen X Γ hΓ w ρ ^ 2 / energy X ρ
          < familyLen X Γ hΓ w ρ ^ 2 / energy X σ :=
        div_lt_div_of_pos_left hρL_sq hσ_E_pos hσ_E_lt
      _ ≤ familyLen X Γ hΓ w σ ^ 2 / energy X σ :=
        div_le_div_of_nonneg_right hsq_le (le_of_lt hσ_E_pos)
  exact not_lt_of_ge (hmax σ hσ_nn hσ_E_pos) hbetter

private lemma conicHull_measure_rep {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K) (ρ : α → K)
    (hρ_L : 0 < familyLen X Γ hΓ w ρ)
    (hcone : InMinimalConicHull X Γ hΓ w ρ) :
    ∃ c : ι → K,
      (∀ γ ∈ Γ, 0 ≤ c γ) ∧
      (∀ γ ∈ Γ, curveLen X (w γ) ρ ≠ familyLen X Γ hΓ w ρ → c γ = 0) ∧
      (∀ x ∈ X, ρ x * ρ x = ∑ γ ∈ Γ, c γ * (ρ x * w γ x)) ∧
      (∑ γ ∈ Γ, c γ) = energy X ρ / familyLen X Γ hΓ w ρ ∧
      (energy X ρ = familyLen X Γ hΓ w ρ → (∑ γ ∈ Γ, c γ) = 1) := by
  rcases hcone with ⟨c, hc_nn, hc_supp, hc_eq⟩
  have hsq : ∀ x ∈ X, ρ x * ρ x = ∑ γ ∈ Γ, c γ * (ρ x * w γ x) := by
    intro x hx
    rw [hc_eq x hx, my_mul_sum]
    refine Finset.sum_congr rfl (fun γ _ => by rw [mul_left_comm])
  have hmass : (∑ γ ∈ Γ, c γ) * familyLen X Γ hΓ w ρ = energy X ρ := by
    calc
      (∑ γ ∈ Γ, c γ) * familyLen X Γ hΓ w ρ
          = ∑ γ ∈ Γ, c γ * familyLen X Γ hΓ w ρ := my_sum_mul _ _ _
      _ = ∑ γ ∈ Γ, c γ * curveLen X (w γ) ρ := by
          refine Finset.sum_congr rfl (fun γ hγ => ?_)
          by_cases hmin : curveLen X (w γ) ρ = familyLen X Γ hΓ w ρ
          · rw [hmin]
          · rw [hc_supp γ hγ hmin, zero_mul, zero_mul]
      _ = ∑ γ ∈ Γ, ∑ x ∈ X, c γ * (ρ x * w γ x) :=
          Finset.sum_congr rfl (fun γ _ => by
            dsimp only [curveLen]
            rw [my_mul_sum])
      _ = ∑ x ∈ X, ∑ γ ∈ Γ, c γ * (ρ x * w γ x) := Finset.sum_comm
      _ = energy X ρ :=
          Finset.sum_congr rfl (fun x hx => (hsq x hx).symm)
  have hsum_eq : (∑ γ ∈ Γ, c γ) = energy X ρ / familyLen X Γ hΓ w ρ :=
    eq_div_of_mul_eq (ne_of_gt hρ_L) hmass
  refine ⟨c, hc_nn, hc_supp, hsq, hsum_eq, fun heq => ?_⟩
  rw [hsum_eq, heq, div_self (ne_of_gt hρ_L)]

theorem solution :
    ∀ {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
      (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K),
      (∀ γ ∈ Γ, ∀ x ∈ X, 0 ≤ w γ x) →
      (∀ ρ : α → K, (∀ x ∈ X, 0 ≤ ρ x) → 0 < energy X ρ → 0 < familyLen X Γ hΓ w ρ →
        (IsExtremal X Γ hΓ w ρ ↔ SatisfiesBeurlingDual X Γ hΓ w ρ) ∧
        (SatisfiesBeurlingDual X Γ hΓ w ρ ↔ InMinimalConicHull X Γ hΓ w ρ) ∧
        (InMinimalConicHull X Γ hΓ w ρ →
          ∃ c : ι → K,
            (∀ γ ∈ Γ, 0 ≤ c γ) ∧
            (∀ γ ∈ Γ, curveLen X (w γ) ρ ≠ familyLen X Γ hΓ w ρ → c γ = 0) ∧
            (∀ x ∈ X, ρ x * ρ x = ∑ γ ∈ Γ, c γ * (ρ x * w γ x)) ∧
            (∑ γ ∈ Γ, c γ) = energy X ρ / familyLen X Γ hΓ w ρ ∧
            (energy X ρ = familyLen X Γ hΓ w ρ → (∑ γ ∈ Γ, c γ) = 1))) ∧
      (∀ ρ σ : α → K,
        IsExtremal X Γ hΓ w ρ → IsExtremal X Γ hΓ w σ →
        0 < familyLen X Γ hΓ w ρ → 0 < familyLen X Γ hΓ w σ →
        ∀ x ∈ X, σ x = (familyLen X Γ hΓ w σ / familyLen X Γ hΓ w ρ) * ρ x) := by
  intro α ι K _ _ _ X Γ hΓ w hw_nn
  refine ⟨fun ρ hρ_nn hρ_E hρ_L => ?_, fun ρ σ hρ_ext hσ_ext hρ_L hσ_L => ?_⟩
  · refine ⟨⟨extremal_imp_beurlingDual X Γ hΓ w hw_nn ρ hρ_L,
      fun hdual => (beurlingDual_imp_extremal_and_eq X Γ hΓ w hw_nn ρ hρ_nn hρ_E hρ_L hdual).1⟩,
      beurlingDual_iff_conicHull X Γ hΓ w ρ,
      conicHull_measure_rep X Γ hΓ w ρ hρ_L⟩
  · have hdual := extremal_imp_beurlingDual X Γ hΓ w hw_nn ρ hρ_L hρ_ext
    have huniq := (beurlingDual_imp_extremal_and_eq X Γ hΓ w hw_nn ρ hρ_ext.1 hρ_ext.2.1 hρ_L hdual).2
    have hle1 := hρ_ext.2.2 σ hσ_ext.1 hσ_ext.2.1
    have hle2 := hσ_ext.2.2 ρ hρ_ext.1 hρ_ext.2.1
    exact huniq σ hσ_ext.1 hσ_ext.2.1 hσ_L (le_antisymm hle1 hle2)

end OMA.S_mo_398425

theorem OMA.solution : type_of% @OMA.S_mo_398425.main :=
  OMA.S_mo_398425.solution
