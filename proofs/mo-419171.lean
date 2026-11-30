import OMAStatements.S_mo_419171

open Set Filter
open scoped Topology

private theorem affineContinuous {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : X → ℝ} (hf : ConvexOn ℝ univ f) (A : E →ᵃ[ℝ] X) :
    Continuous (fun x => f (A x)) := by
  apply continuousOn_univ.mp
  apply ConvexOn.continuousOn isOpen_univ
  simpa only [preimage_univ, Function.comp_def] using hf.comp_affineMap A

private theorem strictDual {X : Type} [AddCommGroup X] [Module ℝ X]
    (f : X → ℝ) (n : ℕ) (g : Fin n → X → ℝ) (b : X →ₗ[ℝ] ℝ) (p : ℝ)
    (hf : ConvexOn ℝ univ f) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hstrict : ∃ x, (∀ i, g i x < 0) ∧ b x = 0)
    (hlower : ∀ x, (∀ i, g i x ≤ 0) → b x = 0 → p ≤ f x) :
    ∃ l : Fin n → ℝ, ∃ v : ℝ, (∀ i, 0 ≤ l i) ∧
      ∀ x, p ≤ f x + (∑ i, l i * g i x) + v * b x := by
  classical
  let L := b.rangeRestrict
  let E := (Fin n → ℝ) × ℝ × b.range
  let S : Set E := {q | ∃ x, (∀ i, g i x < q.1 i) ∧ f x < q.2.1 ∧ L x = q.2.2}
  have hSconv : Convex ℝ S := by
    rintro q ⟨x, hxg, hxf, hxL⟩ r ⟨y, hyg, hyf, hyL⟩ s t hs ht hst
    refine ⟨s • x + t • y, ?_, ?_, ?_⟩
    · intro i
      have h := (hg i).2 (mem_univ x) (mem_univ y) hs ht hst
      change g i (s • x + t • y) ≤ s * g i x + t * g i y at h
      change g i (s • x + t • y) < s * q.1 i + t * r.1 i
      rcases hs.eq_or_lt with rfl | hp
      · simp only [zero_add] at hst
        simpa [hst] using hyg i
      · exact h.trans_lt (add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left (hxg i) hp)
          (mul_le_mul_of_nonneg_left (hyg i).le ht))
    · have h := hf.2 (mem_univ x) (mem_univ y) hs ht hst
      change f (s • x + t • y) ≤ s * f x + t * f y at h
      change f (s • x + t • y) < s * q.2.1 + t * r.2.1
      rcases hs.eq_or_lt with rfl | hp
      · simp only [zero_add] at hst
        simpa [hst] using hyf
      · exact h.trans_lt (add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hxf hp)
          (mul_le_mul_of_nonneg_left hyf.le ht))
    · rw [map_add, map_smul, map_smul, hxL, hyL]
      rfl
  have hSopen : IsOpen S := by
    have hs : Function.Surjective L := by
      intro u
      obtain ⟨x, hx⟩ := u.2
      exact ⟨x, Subtype.ext hx⟩
    obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
    have hR' (u : b.range) : L (R u) = u := DFunLike.congr_fun hR u
    apply isOpen_iff_mem_nhds.mpr
    rintro q ⟨x, hxg, hxf, hxL⟩
    let A : b.range →ᵃ[ℝ] X := R.toAffineMap + AffineMap.const ℝ _ (x - R q.2.2)
    have hA (u : b.range) : L (A u) = u := by
      change L (R u + (x - R q.2.2)) = u
      simp [hR', hxL]
    have hAx : A q.2.2 = x := by
      change R q.2.2 + (x - R q.2.2) = x
      abel
    have hcg (i : Fin n) : Continuous fun z : E => g i (A z.2.2) :=
      (affineContinuous (hg i) A).comp continuous_snd.snd
    have hcf : Continuous fun z : E => f (A z.2.2) :=
      (affineContinuous hf A).comp continuous_snd.snd
    have h1 (i : Fin n) : ∀ᶠ r in 𝓝 q, g i (A r.2.2) < r.1 i :=
      hcg i |>.continuousAt.eventually_lt ((continuous_apply i).comp continuous_fst).continuousAt
        (by simpa only [hAx] using hxg i)
    have h2 : ∀ᶠ r in 𝓝 q, f (A r.2.2) < r.2.1 :=
      hcf.continuousAt.eventually_lt continuous_snd.fst.continuousAt (by simpa only [hAx] using hxf)
    filter_upwards [Filter.eventually_all.mpr h1, h2] with r hr1 hr2
    exact ⟨A r.2.2, hr1, hr2, hA r.2.2⟩
  let q₀ : E := (0, p, 0)
  have hq₀ : q₀ ∉ S := by
    rintro ⟨x, hxg, hxf, hxL⟩
    exact (not_lt_of_ge (hlower x (fun i => (hxg i).le) (congrArg Subtype.val hxL))) hxf
  obtain ⟨ell, hell⟩ := geometric_hahn_banach_point_open hSconv hSopen hq₀
  let v (i : Fin n) : E := (Pi.single i 1, 0, 0)
  let e : E := (0, 1, 0)
  let alpha (i : Fin n) := ell (v i)
  let w := ell e
  let eta : b.range →ₗ[ℝ] ℝ :=
    ell.toLinearMap.comp ((LinearMap.inr ℝ (Fin n → ℝ) (ℝ × b.range)).comp
      (LinearMap.inr ℝ ℝ b.range))
  have heval (r : Fin n → ℝ) (s : ℝ) (u : b.range) :
      ell (r, s, u) = (∑ i, alpha i * r i) + w * s + eta u := by
    let j : (Fin n → ℝ) →ₗ[ℝ] E := LinearMap.inl ℝ _ _
    have hsum : (∑ i, r i • v i) = (r, 0, 0) := by
      calc
        _ = j (∑ i, Pi.single i (r i)) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          have hj : v i = j (Pi.single i (1 : ℝ)) := rfl
          rw [hj, ← map_smul]
          congr 1
          funext k
          by_cases hk : k = i <;> simp [hk]
        _ = _ := by rw [Finset.univ_sum_single]; rfl
    have heq : (r, s, u) = (∑ i, r i • v i) + s • e + (0, 0, u) := by
      rw [hsum]
      change (r, s, u) = (r + s • 0 + 0, 0 + s * 1 + 0, 0 + s • 0 + u)
      simp
    nth_rewrite 1 [heq]
    simp [alpha, w, eta, mul_comm]
  have hweak (x : X) : ell q₀ ≤ ell ((fun i => g i x), f x, L x) := by
    let Q (t : ℝ) : E := (fun i => g i x + t, f x + t, L x)
    have hcont : Continuous fun t => ell (Q t) := by
      apply ell.continuous.comp
      exact (continuous_pi fun i => continuous_const.add continuous_id).prodMk
        ((continuous_const.add continuous_id).prodMk continuous_const)
    have hlim : Tendsto (fun t => ell (Q t)) (𝓝[>] (0 : ℝ)) (𝓝 (ell (Q 0))) :=
      hcont.continuousAt.continuousWithinAt
    have hevent : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ell q₀ ≤ ell (Q t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hell (Q t) ⟨x, fun i => lt_add_of_pos_right _ ht, lt_add_of_pos_right _ ht, rfl⟩).le
    simpa [Q] using le_of_tendsto_of_tendsto tendsto_const_nhds hlim hevent
  have hbval : ell q₀ = w * p := by
    change ell (0, p, 0) = _
    rw [heval]
    simp
  obtain ⟨x₀, hxg, hxL⟩ := hstrict
  let q : E := (fun i => g i x₀ + 1, f x₀ + 1, L x₀)
  have hq : q ∈ S :=
    ⟨x₀, fun _ => lt_add_of_pos_right _ zero_lt_one, lt_add_of_pos_right _ zero_lt_one, rfl⟩
  have hray (u : E) (hu : ∀ t : ℝ, 0 ≤ t → q + t • u ∈ S) : 0 ≤ ell u := by
    by_contra! hneg
    let t := (ell q - ell q₀ + 1) / (-ell u)
    have ht : 0 ≤ t := by
      apply div_nonneg _ (neg_pos.mpr hneg).le
      linarith [hell q hq]
    have h := hell _ (hu t ht)
    rw [map_add, map_smul, smul_eq_mul] at h
    have hmul : t * (-ell u) = ell q - ell q₀ + 1 :=
      div_mul_cancel₀ _ (neg_pos.mpr hneg).ne'
    linarith
  have halpha (i : Fin n) : 0 ≤ alpha i := by
    apply hray (v i)
    intro t ht
    refine ⟨x₀, ?_, ?_, ?_⟩
    · intro j
      change g j x₀ < g j x₀ + 1 + t * (v i).1 j
      have hn : 0 ≤ (v i).1 j := by
        change 0 ≤ (Pi.single i 1 : Fin n → ℝ) j
        by_cases hj : j = i <;> simp [hj]
      linarith [mul_nonneg ht hn]
    · change f x₀ < f x₀ + 1 + t * 0
      linarith
    · change L x₀ = L x₀ + t • (0 : b.range)
      simp
  have hw : 0 ≤ w := by
    apply hray e
    intro t ht
    refine ⟨x₀, ?_, ?_, ?_⟩
    · intro i
      change g i x₀ < g i x₀ + 1 + t * 0
      linarith
    · change f x₀ < f x₀ + 1 + t * 1
      linarith
    · change L x₀ = L x₀ + t • (0 : b.range)
      simp
  have hwpos : 0 < w := by
    by_contra! hn
    have hwz := le_antisymm hn hw
    have hzero : L x₀ = 0 := Subtype.ext hxL
    have ht : ((fun i => g i x₀ / 2), f x₀ + 1, (0 : b.range)) ∈ S :=
      ⟨x₀, fun i => by linarith [hxg i], lt_add_of_pos_right _ zero_lt_one, hzero⟩
    have he := hell _ ht
    rw [hbval, heval, hwz, map_zero] at he
    have hsum : (∑ i, alpha i * (g i x₀ / 2)) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (halpha i) (by linarith [hxg i])
    linarith
  obtain ⟨eta', heta'⟩ := eta.exists_extend
  have heta (x : X) : eta (L x) = eta' 1 * b x := by
    have h := DFunLike.congr_fun heta' (L x)
    change eta' (b x) = eta (L x) at h
    calc
      _ = eta' (b x) := h.symm
      _ = eta' (b x • 1) := by simp
      _ = _ := by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun i => alpha i / w, eta' 1 / w, fun i => div_nonneg (halpha i) hw, ?_⟩
  intro x
  have he := hweak x
  rw [hbval, heval, heta] at he
  have hp : p ≤ ((∑ i, alpha i * g i x) + w * f x + eta' 1 * b x) / w :=
    (le_div_iff₀ hwpos).mpr (by simpa [mul_comm p w] using he)
  apply hp.trans_eq
  rw [add_div, add_div, Finset.sum_div, mul_div_cancel_left₀ _ hwpos.ne']
  have hsum : (∑ i, alpha i * g i x / w) = ∑ i, alpha i / w * g i x := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_419171.main := by
  intro X _ _ f g a b c d p hf hg hstrict hlower
  obtain ⟨x₀, hg₀, ha₀, hb₀⟩ := hstrict
  let shift : X →ᵃ[ℝ] X := AffineMap.id ℝ X + AffineMap.const ℝ X x₀
  let f' (x : X) := f (shift x)
  let g' (x : X) := g (shift x)
  let a' (x : X) := a (shift x) + c
  have hshift (x : X) : shift x = x + x₀ := rfl
  have hc (x : X) : b (shift x) + d = b x := by rw [hshift, map_add]; linarith
  have hf' : ConvexOn ℝ univ f' := by simpa [f', Function.comp_def] using hf.comp_affineMap shift
  have hg' : ConvexOn ℝ univ g' := by simpa [g', Function.comp_def] using hg.comp_affineMap shift
  have ha' : ConvexOn ℝ univ a' := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
    simp only [a', hshift, map_add, map_smul, smul_eq_mul]
    have h := congrArg (fun r : ℝ => r * (a x₀ + c)) hst
    nlinarith
  have hcover (x : X) : shift (x - x₀) = x := by rw [hshift, sub_add_cancel]
  by_cases hA : ∃ x, b x = 0 ∧ a' x < 0
  · obtain ⟨y, hyb, hya⟩ := hA
    let line : ℝ →ᵃ[ℝ] X := (LinearMap.id.smulRight y).toAffineMap
    have hgc := affineContinuous hg' line
    have hlg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), g' (line t) < 0 := by
      apply (hgc.continuousAt.eventually_lt continuousAt_const ?_).filter_mono nhdsWithin_le_nhds
      simpa [line, g', hshift, shift] using hg₀
    have ht1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    have ht0' : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht0, ht1', htg⟩ := (ht0'.and (ht1.and hlg)).exists
    have hb' : b (line t) = 0 := by simp [line, hyb]
    have hal : a' (line t) < 0 := by
      change a (shift (t • y)) + c < 0
      rw [hshift, map_add, map_smul, smul_eq_mul]
      have hh : a' y = a y + (a x₀ + c) := by simp [a', hshift, map_add, add_assoc]
      have h1 := mul_neg_of_pos_of_neg ht0 hya
      have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1'.le) ha₀
      rw [hh] at h1
      nlinarith
    let G : Fin 2 → X → ℝ := ![g', a']
    have hG (i : Fin 2) : ConvexOn ℝ univ (G i) := by fin_cases i <;> assumption
    obtain ⟨l, v, hl, hv⟩ := strictDual f' 2 G b p hf' hG
      ⟨line t, fun i => by fin_cases i <;> assumption, hb'⟩
      (fun x hx hbx => hlower (shift x) (hx 0) (hx 1) ((hc x).trans hbx))
    refine ⟨l 0, l 1, v, hl 0, hl 1, fun x => ?_⟩
    have h := hv (x - x₀)
    rw [Fin.sum_univ_two, ← hc] at h
    simpa [f', G, g', a', hcover, add_assoc] using h
  · push Not at hA
    have haeq (x : X) (hx : b x = 0) : a' x ≤ 0 := by
      have h := hA (-x) (by simp [hx])
      dsimp [a'] at h ⊢
      rw [hshift, map_add, map_neg] at h
      rw [hshift, map_add]
      linarith
    let G : Fin 1 → X → ℝ := fun _ => g'
    obtain ⟨l, v, hl, hv⟩ := strictDual f' 1 G b p hf' (fun _ => hg')
      ⟨0, fun _ => by simpa [G, g', hshift] using hg₀, map_zero b⟩
      (fun x hx hbx => hlower (shift x) (hx 0) (haeq x hbx) ((hc x).trans hbx))
    refine ⟨l 0, 0, v, hl 0, le_rfl, fun x => ?_⟩
    have h := hv (x - x₀)
    rw [Fin.sum_univ_one, ← hc] at h
    simpa [f', G, g', hcover] using h
