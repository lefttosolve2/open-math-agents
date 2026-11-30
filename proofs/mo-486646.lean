import OMAStatements.S_mo_486646

-- Problem: mo-486646 (statement written in this run, statements/mo-486646.lean)
-- Credit: @julianibarz

open Filter OMA.S_mo_486646
open scoped BigOperators Classical Pointwise

namespace OMA.Folner486646

noncomputable def indicator {G : Type} (P : G → Prop) : lp (fun _ : G => ℝ) ⊤ :=
  ⟨fun x => if P x then 1 else 0, memℓp_infty (by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : P x <;> simp [hx])⟩

lemma indicator_apply {G : Type} (P : G → Prop) (x : G) :
    indicator P x = if P x then 1 else 0 := rfl

lemma sum_indicator {ι : Type} (s : Finset ι) (P : ι → Prop)
    (huniq : ∀ a ∈ s, ∀ b ∈ s, P a → P b → a = b) :
    (∑ i ∈ s, if P i then (1 : ℝ) else 0) = if ∃ i ∈ s, P i then 1 else 0 := by
  by_cases h : ∃ i ∈ s, P i
  · obtain ⟨i, hi, hPi⟩ := h
    rw [if_pos (show ∃ j ∈ s, P j from ⟨i, hi, hPi⟩), Finset.sum_eq_single i]
    · simp [hPi]
    · intro j hj hji
      exact if_neg fun hPj => hji (huniq j hj i hi hPj hPi)
    · exact fun hn => (hn hi).elim
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun j hj => if_neg fun hPj => h ⟨j, hj, hPj⟩

lemma no_doubling {G : Type} [Group G]
    (m : lp (fun _ : G => ℝ) ⊤ →ₗ[ℝ] ℝ)
    (hNorm : ∀ f : lp (fun _ : G => ℝ) ⊤, (∀ x : G, f x = 1) → m f = 1)
    (hPos : ∀ f : lp (fun _ : G => ℝ) ⊤, (∀ x : G, 0 ≤ f x) → 0 ≤ m f)
    (hInv : ∀ (g : G) (f₁ f₂ : lp (fun _ : G => ℝ) ⊤),
      (∀ x : G, f₂ x = f₁ (g⁻¹ * x)) → m f₂ = m f₁)
    (D : Finset G) (f : Bool × G → G) (hf : Function.Injective f)
    (hmove : ∀ b x, ∃ k ∈ D, f (b, x) = k * x) : False := by
  -- Partition each source copy by its left multiplier and translate the pieces.
  let C := indicator (fun _ : G => True)
  let A (b : Bool) (k : G) := indicator (fun x => f (b, x) = k * x)
  let B (b : Bool) (k : G) := indicator (fun y => f (b, k⁻¹ * y) = y)
  let R (b : Bool) := indicator (fun y => ∃ x, f (b, x) = y)
  have hC : m C = 1 := hNorm _ (fun _ => if_pos trivial)
  have hA (b : Bool) : (∑ k ∈ D, A b k) = C := by
    apply lp.ext
    funext x
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [A, C, indicator_apply, if_true]
    rw [sum_indicator D _ (fun k _ l _ hk hl => mul_right_cancel (hk.symm.trans hl)),
      if_pos (hmove b x)]
  have hB (b : Bool) : (∑ k ∈ D, B b k) = R b := by
    apply lp.ext
    funext y
    rw [lp.coeFn_sum, Finset.sum_apply]
    change (∑ k ∈ D, if f (b, k⁻¹ * y) = y then (1 : ℝ) else 0) =
      if ∃ x, f (b, x) = y then 1 else 0
    rw [sum_indicator D _]
    · have h : (∃ k ∈ D, f (b, k⁻¹ * y) = y) ↔ ∃ x, f (b, x) = y := by
        constructor
        · rintro ⟨k, _, hk⟩
          exact ⟨k⁻¹ * y, hk⟩
        · rintro ⟨x, hx⟩
          obtain ⟨k, hk, hfx⟩ := hmove b x
          have hxy : k * x = y := hfx.symm.trans hx
          have he : k⁻¹ * y = x := by rw [← hxy]; simp
          exact ⟨k, hk, by simpa only [he] using hx⟩
      simp only [h]
    · intro k _ l _ hk hl
      exact inv_injective (mul_right_cancel (congrArg Prod.snd (hf (hk.trans hl.symm))))
  have hm (b : Bool) : m (R b) = 1 := by
    rw [← hC, ← hB b, ← hA b, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply hInv k
    intro y
    change (if f (b, k⁻¹ * y) = y then (1 : ℝ) else 0) =
      if f (b, k⁻¹ * y) = k * (k⁻¹ * y) then 1 else 0
    simp
  have hz := hPos (C - (R false + R true)) (fun y => by
    rw [lp.coeFn_sub, lp.coeFn_add]
    simp only [Pi.sub_apply, Pi.add_apply, C, R, indicator_apply, if_true]
    by_cases hfalse : ∃ x, f (false, x) = y
    · have htrue : ¬ ∃ x, f (true, x) = y := by
        obtain ⟨x, hx⟩ := hfalse
        rintro ⟨z, hz⟩
        have he := congrArg Prod.fst (hf (hx.trans hz.symm))
        cases he
      simp [hfalse, htrue]
    · by_cases htrue : ∃ x, f (true, x) = y <;> norm_num [hfalse, htrue])
  rw [map_sub, map_add, hC, hm false, hm true] at hz
  norm_num at hz

lemma card_symmDiff_eq {G : Type} [DecidableEq G] (A B : Finset G)
    (h : A.card = B.card) : (symmDiff A B).card = 2 * (B \ A).card := by
  have hparts (S T : Finset G) : (S \ T).card + (S ∩ T).card = S.card := by
    have he : S \ (S ∩ T) = S \ T := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    simpa only [he] using
      (Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : S ∩ T ⊆ S))
  have ha := hparts A B
  have hb := hparts B A
  rw [Finset.inter_comm B A] at hb
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  · omega
  · exact Finset.disjoint_left.mpr fun _ hx hy =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1

lemma doubling_of_failure {G : Type} [Group G] [DecidableEq G]
    (K : Finset G) (ε : ℝ) (hε : 0 < ε)
    (h : ¬ ∃ F : Finset G, F.Nonempty ∧ ∀ g ∈ K,
      ((symmDiff F (F.image (g * ·))).card : ℝ) / F.card < ε) :
    ∃ D : Finset G, ∀ F : Finset G, 2 * F.card ≤ (D * F).card := by
  -- Adjoin the identity so the enlargement contains the original set.
  let S := insert 1 K
  have hstep (F : Finset G) : (1 + ε / 2) * (F.card : ℝ) ≤ ((S * F).card : ℝ) := by
    by_cases hF : F.Nonempty
    · have hbad : ∃ g ∈ K, ε ≤ ((symmDiff F (F.image (g * ·))).card : ℝ) / F.card := by
        by_contra! hn
        exact h ⟨F, hF, hn⟩
      obtain ⟨g, hg, hb⟩ := hbad
      let B := F.image (g * ·)
      change ε ≤ ((symmDiff F B).card : ℝ) / F.card at hb
      have hB : B.card = F.card := F.card_image_of_injective (mul_right_injective g)
      have h₁ : F ⊆ S * F := fun x hx =>
        Finset.mem_mul.mpr ⟨1, Finset.mem_insert_self _ _, x, hx, one_mul x⟩
      have h₂ : B ⊆ S * F := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_mul.mpr ⟨g, Finset.mem_insert_of_mem hg, y, hy, rfl⟩
      have hc : (B \ F).card + F.card ≤ (S * F).card := by
        rw [← Finset.card_sdiff_add_card_eq_card h₁]
        exact Nat.add_le_add_right (Finset.card_le_card fun x hx =>
          Finset.mem_sdiff.mpr ⟨h₂ (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩) _
      have hc' : ((B \ F).card : ℝ) + F.card ≤ ((S * F).card : ℝ) := by exact_mod_cast hc
      have hf' : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
      have hb' := (le_div_iff₀ hf').mp hb
      rw [card_symmDiff_eq F B hB.symm, Nat.cast_mul, Nat.cast_ofNat] at hb'
      linarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp hF]
  have hiter (F : Finset G) (n : ℕ) :
      (1 + ε / 2) ^ n * (F.card : ℝ) ≤ ((S ^ n * F).card : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' S n, mul_assoc S, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hstep _)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 : ℝ) (show 1 < 1 + ε / 2 by linarith)
  refine ⟨S ^ n, fun F => ?_⟩
  have hc : (2 : ℝ) * F.card ≤ ((S ^ n * F).card : ℝ) :=
    (mul_le_mul_of_nonneg_right hn.le (by positivity)).trans (hiter F n)
  exact_mod_cast hc

lemma matching_of_doubling {G : Type} [Group G] [DecidableEq G]
    (D : Finset G) (hD : ∀ F : Finset G, 2 * F.card ≤ (D * F).card) :
    ∃ f : Bool × G → G, Function.Injective f ∧ ∀ b x, ∃ k ∈ D, f (b, x) = k * x := by
  let t (p : Bool × G) := D.image (· * p.2)
  have hall (U : Finset (Bool × G)) : U.card ≤ (U.biUnion t).card := by
    let V := U.image Prod.snd
    have hsub : U ⊆ Finset.univ ×ˢ V := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
    have hcard : U.card ≤ 2 * V.card := by
      simpa using Finset.card_le_card hsub
    have hst : D * V ⊆ U.biUnion t := by
      intro z hz
      obtain ⟨k, hk, x, hx, rfl⟩ := Finset.mem_mul.mp hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hk⟩
    exact hcard.trans ((hD V).trans (Finset.card_le_card hst))
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨f, hf, fun b x => ?_⟩
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (hmem (b, x))
  exact ⟨k, hk, he.symm⟩

lemma net_of_finite_tests {G : Type} [Group G]
    (h : ∀ (K : Finset G) (ε : ℝ), 0 < ε → ∃ F : Finset G,
      F.Nonempty ∧ ∀ g ∈ K, ((symmDiff F (F.image (g * ·))).card : ℝ) / F.card < ε) :
    HasFolnerNet G := by
  classical
  let I := Finset G × OrderDual {ε : ℝ // 0 < ε}
  have hI : Nonempty I := ⟨(∅, ⟨1, zero_lt_one⟩)⟩
  choose F hF hbound using h
  let net (i : I) := F i.1 i.2.1 i.2.2
  have hd : IsDirected I (· ≤ ·) := ⟨fun a b => ⟨a ⊔ b, le_sup_left, le_sup_right⟩⟩
  refine ⟨I, inferInstance, hd, hI, net, fun i => hF _ _ _, ?_⟩
  intro g
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  refine ⟨({g}, ⟨ε, hε⟩), fun j hj => ?_⟩
  have hg : g ∈ j.1 := (Prod.le_def.mp hj).1 (Finset.mem_singleton_self _)
  have he : j.2.1 ≤ ε := (Prod.le_def.mp hj).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (hbound j.1 j.2.1 j.2.2 g hg).trans_le he

end OMA.Folner486646

open OMA.Folner486646

theorem OMA.solution : type_of% @OMA.S_mo_486646.main := by
  classical
  intro G _ hAmenable
  obtain ⟨m, hNorm, hPos, hInv⟩ := hAmenable
  apply net_of_finite_tests
  intro K ε hε
  by_contra h
  obtain ⟨D, hD⟩ := doubling_of_failure K ε hε h
  obtain ⟨f, hf, hmove⟩ := matching_of_doubling D hD
  exact no_doubling m hNorm hPos hInv D f hf hmove
