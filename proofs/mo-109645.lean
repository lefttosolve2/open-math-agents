import OMAStatements.S_mo_109645

namespace OrbifoldTwist

open OMA.S_mo_109645
open scoped Manifold ContDiff Topology

lemma stabilizer_transport {G H : Type} [Group G] [Group H] {πG : G →* Z} {πH : H →* Z}
    (B : SmoothBibundle πG πH) (g : G) (hg : πG g = 1) (hne : g ≠ 1)
    (hcomm : ∀ k : G, g * k = k * g) :
    ∃ h : H, πH h = 1 ∧ h ≠ 1 ∧ ∀ k : H, h * k = k * h := by
  classical
  let _ : TopologicalSpace B.P := B.topology
  let _ : ChartedSpace ℝ B.P := B.charted
  let _ : MulAction (G × H) B.P := B.action
  have haG (p : B.P) : B.a ((g,(1 : H)) • p) = B.a p := by simp [B.a_eq, hg]
  have haH (h : H) (p : B.P) : B.a (((1 : G),h) • p) = B.a p := by simp [B.a_eq]
  have hbG (k : G) (p : B.P) : B.b ((k,(1 : H)) • p) = B.b p := by simp [B.b_eq]
  let u (p : B.P) := (B.right_principal p ((g,(1 : H)) • p) (haG p).symm).exists.choose
  have hu (p : B.P) : ((1 : G),u p) • p = (g,(1 : H)) • p :=
    (B.right_principal p ((g,(1 : H)) • p) (haG p).symm).exists.choose_spec
  have hright (p : B.P) (h₁ h₂ : H) (e : ((1 : G),h₁) • p = ((1 : G),h₂) • p) : h₁ = h₂ :=
    (B.right_principal p (((1 : G),h₂) • p) (haH h₂ p).symm).unique e rfl
  have hleft (p : B.P) (g₁ g₂ : G) (e : (g₁,(1 : H)) • p = (g₂,(1 : H)) • p) : g₁ = g₂ :=
    (B.left_principal p ((g₂,(1 : H)) • p) (hbG g₂ p).symm).unique e rfl
  have hmul (j₁ j₂ : G) (k₁ k₂ : H) (p : B.P) :
      (j₁,k₁) • ((j₂,k₂) • p) = (j₁ * j₂, k₁ * k₂) • p := by
    rw [← mul_smul]
    rfl
  have hG (k : G) (p : B.P) : u ((k,(1 : H)) • p) = u p := by
    apply hright ((k,(1 : H)) • p)
    rw [hu]
    calc
      _ = (k,(1 : H)) • ((g,(1 : H)) • p) := by simp only [hmul, hcomm k]
      _ = (k,(1 : H)) • (((1 : G),u p) • p) := by rw [hu]
      _ = _ := by simp only [hmul, one_mul, mul_one]
  have hH (k : H) (p : B.P) : u (((1 : G),k) • p) * k = k * u p := by
    apply hright p
    calc
      _ = ((1 : G),u (((1 : G),k) • p)) • (((1 : G),k) • p) := by simp only [hmul, one_mul]
      _ = (g,(1 : H)) • (((1 : G),k) • p) := hu _
      _ = ((1 : G),k) • ((g,(1 : H)) • p) := by simp only [hmul, one_mul, mul_one]
      _ = ((1 : G),k) • (((1 : G),u p) • p) := by rw [hu]
      _ = _ := by simp only [hmul, one_mul]
  have huLocal : IsLocallyConstant u := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    obtain ⟨e, he, heq⟩ := B.a_local.isLocalHomeomorph ((g,(1 : H)) • p)
    have h₁ : ∀ᶠ q in 𝓝 p, (g,(1 : H)) • q ∈ e.source :=
      (B.smooth_action (g,(1 : H))).continuous.continuousAt (e.open_source.mem_nhds he)
    have h₂ : ∀ᶠ q in 𝓝 p, ((1 : G),u p) • q ∈ e.source :=
      (B.smooth_action ((1 : G),u p)).continuous.continuousAt
        (e.open_source.mem_nhds (by rwa [hu]))
    filter_upwards [h₁, h₂] with q h₁q h₂q
    apply hright q
    rw [hu]
    apply e.injOn h₁q h₂q
    rw [← heq, haG, haH]
  choose lift hlift using B.b_surjective
  let v (x : ℝ) := u (lift x)
  have hv (p : B.P) : v (B.b p) = u p := by
    obtain ⟨k, hk, _⟩ := B.left_principal (lift (B.b p)) p (hlift (B.b p))
    change u (lift (B.b p)) = u p
    exact (hG k (lift (B.b p))).symm.trans (congrArg u hk)
  have hvLocal : IsLocallyConstant v := by
    intro s
    have h := B.b_local.isLocalHomeomorph.isOpenMap (u ⁻¹' s) (huLocal s)
    have he : B.b '' (u ⁻¹' s) = v ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        simpa only [Set.mem_preimage, hv] using hp
      · intro hx
        exact ⟨lift x, hx, hlift x⟩
    rwa [he] at h
  have huConst (p q : B.P) : u p = u q := by
    rw [← hv p, ← hv q]
    exact hvLocal.apply_eq_of_preconnectedSpace _ _
  let p := lift 0
  refine ⟨u p, ?_, ?_, ?_⟩
  · have h := congrArg B.b (hu p)
    rw [B.b_eq, hbG] at h
    have hd : ((πH (u p)).toAdd : ℝ) = 0 := add_right_injective (B.b p) (by simpa [add_comm] using h)
    have hi : (πH (u p)).toAdd = 0 := by exact_mod_cast hd
    exact hi
  · intro he
    apply hne
    apply hleft p g 1
    rw [← hu, he, Prod.mk_one_one, one_smul]
  · intro k
    simpa only [huConst (((1 : G),k) • p) p] using hH k p

lemma twisted_no_central_kernel (h : Twisted) (hker : twistedQuotient h = 1)
    (hcomm : ∀ k : Twisted, h * k = k * h) : h = 1 := by
  rcases h with ⟨u,j⟩
  change j = 1 at hker
  subst j
  let t : Twisted := ⟨1, Multiplicative.ofAdd 1⟩
  have he := congrArg SemidirectProduct.left (hcomm t)
  have ht : twist (Multiplicative.ofAdd 1) = inversion := by
    change inversion ^ (1 : ℤ) = inversion
    exact zpow_one _
  change u * twist 1 1 = 1 * twist (Multiplicative.ofAdd 1) u at he
  simp only [map_one, mul_one, one_mul, ht] at he
  have hh : u = u⁻¹ := he
  have hu : u = 1 := (show ∀ x : C3, x = x⁻¹ → x = 1 by decide) u hh
  subst u
  rfl

end OrbifoldTwist

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109645.main) := by
  open OMA.S_mo_109645 OrbifoldTwist in
  rintro ⟨B⟩
  let g : Direct := (Multiplicative.ofAdd 1, 1)
  have hg : directQuotient g = 1 := rfl
  have hne : g ≠ 1 := by decide
  obtain ⟨h, hker, hne', hcomm⟩ := stabilizer_transport B g hg hne (fun k => mul_comm g k)
  exact hne' (twisted_no_central_kernel h hker hcomm)
