import OMAStatements.S_mo_64037

open OMA.S_mo_64037

open IsLocalRing in
lemma key_not_regular {B : Type*} [CommRing B] [IsDomain B] [IsRegularLocalRing B] (F : B)
    (hF0 : F ≠ 0) (hF2 : F ∈ maximalIdeal B ^ 2) :
    ¬ IsRegularLocalRing (B ⧸ Ideal.span {F}) := by
  intro hreg
  have hFm : F ∈ maximalIdeal B := Ideal.pow_le_self (two_ne_zero) hF2
  have hnz : F ∈ nonZeroDivisors B := mem_nonZeroDivisors_of_ne_zero hF0
  have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    hnz hFm
  have h1 : (maximalIdeal B).spanFinrank = ringKrullDim B :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have h2 : (maximalIdeal (B ⧸ Ideal.span {F})).spanFinrank = ringKrullDim (B ⧸ Ideal.span {F}) :=
    hreg.spanFinrank_maximalIdeal
  have h3 : (maximalIdeal B).spanFinrank ≤ (maximalIdeal (B ⧸ Ideal.span {F})).spanFinrank := by
    set π := Ideal.Quotient.mk (Ideal.span {F}) with hπ
    have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
    have hfg : (maximalIdeal (B ⧸ Ideal.span {F})).FG := IsNoetherian.noetherian _
    set T := (maximalIdeal (B ⧸ Ideal.span {F})).generators with hT
    have hTfin : T.Finite := Submodule.FG.finite_generators hfg
    have hTn : T.ncard = (maximalIdeal (B ⧸ Ideal.span {F})).spanFinrank :=
      Submodule.FG.generators_ncard hfg
    have hTmem : ∀ t ∈ T, ∃ b ∈ maximalIdeal B, π b = t := by
      intro t ht
      have ht' : t ∈ maximalIdeal (B ⧸ Ideal.span {F}) := Submodule.FG.generators_mem _ ht
      obtain ⟨b, rfl⟩ := hsurj t
      refine ⟨b, ?_, rfl⟩
      by_contra hb
      have : IsUnit b := by
        by_contra hu
        exact hb ((mem_maximalIdeal _).mpr hu)
      exact ((mem_maximalIdeal _).mp ht') (this.map π)
    choose! l hl using hTmem
    set T' := l '' T with hT'
    have hT'fin : T'.Finite := hTfin.image _
    have hT'sub : T' ⊆ maximalIdeal B := by
      rintro _ ⟨t, ht, rfl⟩
      exact (hl t ht).1
    have himg : π '' T' = T := by
      ext t
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        rw [(hl s hs).2]; exact hs
      · intro ht
        exact ⟨l t, ⟨t, ht, rfl⟩, (hl t ht).2⟩
    have hN : Ideal.span T' ≤ maximalIdeal B := (Ideal.span_le).mpr hT'sub
    have hle : maximalIdeal B ≤ Ideal.span T' ⊔ maximalIdeal B • maximalIdeal B := by
      intro z hz
      have hz' : π z ∈ maximalIdeal (B ⧸ Ideal.span {F}) := by
        rw [mem_maximalIdeal]
        intro hu
        obtain ⟨b, hb⟩ := hu.exists_right_inv
        obtain ⟨w, hw⟩ := hsurj b
        have h1' : π (z * w) = 1 := by
          rw [map_mul, hw]; exact hb
        have h2' : z * w - 1 ∈ Ideal.span {F} := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1', map_one, sub_self]
        have h3' : z * w - 1 ∈ maximalIdeal B :=
          (Ideal.span_singleton_le_iff_mem _ |>.mpr hFm) h2'
        have h4' : (1 : B) ∈ maximalIdeal B := by
          have := Ideal.sub_mem _ (Ideal.mul_mem_right w _ hz) h3'
          rwa [sub_sub_cancel] at this
        exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h4')
      have hz'' : π z ∈ Ideal.map π (Ideal.span T') := by
        rw [Ideal.map_span, himg, hT]
        have this := (Submodule.span_generators (maximalIdeal (B ⧸ Ideal.span {F})))
        have h5 : π z ∈ Submodule.span (B ⧸ Ideal.span {F})
            (Submodule.generators (maximalIdeal (B ⧸ Ideal.span {F}))) := by
          rw [this]; exact hz'
        exact h5
      obtain ⟨n, hn, hnz'⟩ := Ideal.mem_image_of_mem_map_of_surjective π hsurj hz''
      have hd : n - z ∈ Ideal.span {F} := Ideal.Quotient.eq.mp hnz'
      have hd2 : n - z ∈ maximalIdeal B • maximalIdeal B := by
        rw [smul_eq_mul, ← pow_two]
        exact (Ideal.span_singleton_le_iff_mem _ |>.mpr hF2) hd
      have : z = n - (n - z) := by ring
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hn) (Submodule.mem_sup_right hd2)
    have hnak := Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal B) bot_ne_top).ge hle
    have hEq : Ideal.span T' = maximalIdeal B := le_antisymm hN hnak
    calc (maximalIdeal B).spanFinrank = (Ideal.span T').spanFinrank := by rw [hEq]
      _ ≤ T'.ncard := Submodule.spanFinrank_span_le_ncard_of_finite hT'fin
      _ ≤ T.ncard := Set.ncard_image_le hTfin
      _ = _ := hTn
  have hd1 : ((maximalIdeal B).spanFinrank : WithBot ℕ∞) =
      (((maximalIdeal (B ⧸ Ideal.span {F})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
    rw [h1, ← hdim, ← h2]; push_cast; rfl
  have := Nat.cast_injective hd1
  omega

open MvPolynomial

/-- the pulled back equation -/
noncomputable def FF (k : Type) [Field k] : Chart k :=
  ∑ i, X (Sum.inl i) * (1 - X (Sum.inr i))

lemma chartMap_eqX (k : Type) [Field k] : chartMap k (eqX k) = FF k := by
  simp only [chartMap, eqX, FF, map_sub, map_sum, aeval_X, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma eval_FF {k : Type} [Field k] (q : Fin 3 ⊕ Fin 3 → k) :
    eval q (FF k) = ∑ i, q (Sum.inl i) * (1 - q (Sum.inr i)) := by
  simp [FF]

lemma FF_ne_zero (k : Type) [Field k] : FF k ≠ 0 := by
  intro h
  have := eval_FF (k := k) (Sum.elim (fun j : Fin 3 => if j = 0 then (1 : k) else 0) (fun _ => 0))
  rw [h] at this
  simp at this

lemma sub_map_mem (k : Type) [Field k] (i : Fin 3) (p : Chart k) :
    p - aeval (fun j => if j = Sum.inl i then (0 : Chart k) else X j) p
      ∈ Ideal.span {(X (Sum.inl i) : Chart k)} := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have := Ideal.add_mem _ hp hq
    convert this using 1
    simp only [map_add]; ring
  | mul_X p j hp =>
    by_cases hj : j = Sum.inl i
    · subst hj
      simp only [map_mul, aeval_X, if_true, mul_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · simp only [map_mul, aeval_X, hj, if_false]
      have := Ideal.mul_mem_right (X j) _ hp
      convert this using 1
      ring

lemma cancel_x (k : Type) [Field k] (i : Fin 3) (g : Chart k)
    (hg : X (Sum.inl i) * g ∈ Ideal.span {FF k}) : g ∈ Ideal.span {FF k} := by
  rw [Ideal.mem_span_singleton'] at hg ⊢
  obtain ⟨h, hh⟩ := hg
  set e : Chart k →ₐ[k] Chart k := aeval (fun j => if j = Sum.inl i then (0 : Chart k) else X j)
    with he
  have heF : e (FF k) ≠ 0 := by
    intro h0
    have hc : (eval (Sum.elim (fun j : Fin 3 => if j = i + 1 then (1 : k) else 0) (fun _ => 0))).comp
        (e : Chart k →+* Chart k) =
        eval (Sum.elim (fun j : Fin 3 => if j = i + 1 then (1 : k) else 0) (fun _ => 0)) := by
      refine MvPolynomial.ringHom_ext (fun r => by simp [he]) (fun j => ?_)
      by_cases hj : j = Sum.inl i
      · subst hj; simp [he]
      · simp [he, hj]
    have h1 := congrArg (eval (Sum.elim (fun j : Fin 3 => if j = i + 1 then (1 : k) else 0)
      (fun _ => 0))) h0
    have h2 := RingHom.congr_fun hc (FF k)
    simp only [RingHom.comp_apply, RingHom.coe_coe] at h2
    rw [h2, eval_FF] at h1
    simp at h1
  have h1 := congrArg e hh
  rw [map_mul, map_mul] at h1
  have hx : e (X (Sum.inl i)) = 0 := by simp [he]
  rw [hx, zero_mul] at h1
  have h2 : e h = 0 := by
    rcases mul_eq_zero.mp h1 with h3 | h3
    · exact h3
    · exact absurd h3 heF
  have h3 := sub_map_mem k i h
  rw [← he, h2, sub_zero, Ideal.mem_span_singleton'] at h3
  obtain ⟨h', hh'⟩ := h3
  refine ⟨h', ?_⟩
  have : X (Sum.inl i) * (h' * FF k) = X (Sum.inl i) * g := by
    rw [← hh, ← hh']; ring
  exact mul_left_cancel₀ (X_ne_zero _) this

lemma cancel_exc1 (k : Type) [Field k] (g : Chart k) (hg : exc k * g ∈ Ideal.span {FF k}) :
    g ∈ Ideal.span {FF k} := by
  simp only [exc, Fin.prod_univ_three] at hg
  have h1 : X (Sum.inl (0 : Fin 3)) * (X (Sum.inl 1) * X (Sum.inl 2) * g) ∈ Ideal.span {FF k} := by
    convert hg using 1; ring
  have h2 := cancel_x k 0 _ h1
  have h3 : X (Sum.inl (1 : Fin 3)) * (X (Sum.inl 2) * g) ∈ Ideal.span {FF k} := by
    convert h2 using 1; ring
  exact cancel_x k 2 _ (cancel_x k 1 _ h3)

lemma cancel_exc (k : Type) [Field k] (n : ℕ) (g : Chart k)
    (hg : exc k ^ n * g ∈ Ideal.span {FF k}) : g ∈ Ideal.span {FF k} := by
  induction n generalizing g with
  | zero => simpa using hg
  | succ n ih =>
    apply cancel_exc1
    apply ih
    convert hg using 1; ring

lemma strictIdeal_eq (k : Type) [Field k] : strictIdeal k = Ideal.span {FF k} := by
  apply le_antisymm
  · intro g hg
    unfold strictIdeal at hg
    rw [chartMap_eqX, Ideal.mem_comap,
      IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (exc k))] at hg
    obtain ⟨⟨⟨a, ha⟩, ⟨m, n, rfl⟩⟩, h⟩ := hg
    have h' : algebraMap (Chart k) (Localization.Away (exc k)) (g * exc k ^ n) =
        algebraMap (Chart k) (Localization.Away (exc k)) a := by
      rw [map_mul]; exact h
    obtain ⟨⟨c, N, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (exc k))
      (Localization.Away (exc k))).mp h'
    apply cancel_exc k (N + n)
    have : exc k ^ (N + n) * g = exc k ^ N * (g * exc k ^ n) := by ring
    rw [this]
    simp only at hc
    rw [hc]
    exact Ideal.mul_mem_left _ _ ha
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    unfold strictIdeal
    rw [chartMap_eqX]
    exact Ideal.mem_comap.mpr (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))

theorem OMA.solution : type_of% @OMA.S_mo_64037.main := by
  intro k _
  have hI := strictIdeal_eq k
  have hFpt : FF k ∈ pt k := by simp [RingHom.mem_ker, eval_FF]
  refine ⟨by rw [hI]; exact (Ideal.span_singleton_le_iff_mem _).mpr hFpt, ?_⟩
  rw [hI]
  have hreg : IsRegularLocalRing (Localization.AtPrime (pt k)) :=
    IsRegularRing.isRegularLocalRing_localization (pt k)
  have hmap : Ideal.map (algebraMap (Chart k) (Localization.AtPrime (pt k))) (Ideal.span {FF k}) =
      Ideal.span {algebraMap (Chart k) (Localization.AtPrime (pt k)) (FF k)} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [hmap]
  apply key_not_regular
  · rw [Ne, map_eq_zero_iff _ (IsLocalization.injective (Localization.AtPrime (pt k))
      (Ideal.primeCompl_le_nonZeroDivisors (pt k)))]
    exact FF_ne_zero k
  · rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    refine Ideal.mem_map_of_mem _ ?_
    rw [pow_two]
    unfold FF
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul ?_ ?_
    · simp [RingHom.mem_ker]
    · simp [RingHom.mem_ker]
