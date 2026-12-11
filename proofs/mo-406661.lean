import OMAStatements.S_mo_406661
import Mathlib

/-!
Both directions are proved directly.
From a frame: the coefficient families `c x` are unit vectors `u x` of the Hilbert space
`ℓ²(I, ℂ)`, with `f x y = ‖⟪u x, u y⟫‖`, and by the last frame axiom every unit vector `v` has a
point `p v` with `‖⟪u (p v), v⟫‖ = 1`, i.e. (equality case of Cauchy-Schwarz) `v` is a phase
times `u (p v)`.  This `p` represents `f`, and the ray laws follow from Hilbert space geometry.
Conversely, from a representation: take a Hilbert basis `b` of `H`, a section `rep` of `p`,
`basis i = p (b i)` and `c x i = ⟪b i, rep x⟫`; the frame axioms are Parseval's identities.
-/

theorem OMA.solution : type_of% @OMA.S_mo_406661.main := by
  intro X f
  constructor
  · rintro ⟨hL, I, -, c, -, hF2, hF3, hF4⟩
    have hnorm : ∀ g : lp (fun _ : I => ℂ) 2, ‖g‖ ^ 2 = ∑' i, ‖g i‖ ^ 2 := by
      intro g
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) g
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      exact h
    have hone : ∀ g : lp (fun _ : I => ℂ) 2, ∑' i, ‖g i‖ ^ 2 = 1 → ‖g‖ = 1 := by
      intro g hg
      have h := hnorm g
      rw [hg] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg g) two_ne_zero).mp h
    have hinner : ∀ g h : lp (fun _ : I => ℂ) 2, inner ℂ g h = ∑' i, star (g i) * h i := by
      intro g h
      rw [lp.inner_eq_tsum]
      exact tsum_congr fun i => RCLike.inner_apply' (g i) (h i)
    obtain ⟨u, hu⟩ : ∃ u : X → lp (fun _ : I => ℂ) 2, ∀ x i, u x i = c x i :=
      ⟨fun x => ⟨c x, (hF2 x).1⟩, fun _ _ => rfl⟩
    have hu1 : ∀ x, ‖u x‖ = 1 := by
      intro x
      apply hone
      simp only [hu]
      exact (hF2 x).2
    have hfu : ∀ x y, f x y = ‖inner ℂ (u x) (u y)‖ := by
      intro x y
      rw [hF3, hinner]
      simp only [hu]
    have hF4' : ∀ v : lp (fun _ : I => ℂ) 2, ‖v‖ = 1 → ∃ x, ‖inner ℂ (u x) v‖ = 1 := by
      intro v hv
      have hs : ∑' i, ‖v i‖ ^ 2 = 1 := by rw [← hnorm, hv, one_pow]
      obtain ⟨x, hx⟩ := hF4 (fun i => v i) v.2 hs
      refine ⟨x, ?_⟩
      rw [hinner]
      simp only [hu]
      exact hx
    have hCS : ∀ a b : lp (fun _ : I => ℂ) 2, ‖a‖ = 1 → ‖b‖ = 1 → ‖inner ℂ a b‖ = 1 →
        ∃ r : ℂ, ‖r‖ = 1 ∧ b = r • a := by
      intro a b ha hb hab
      have ha0 : a ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at ha
        exact zero_ne_one ha
      have hb0 : b ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hb
        exact zero_ne_one hb
      obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) ha0 hb0).mp
        (by rw [hab, ha, hb, mul_one])
      refine ⟨r, ?_, hr⟩
      have h1 : ‖b‖ = ‖r‖ * ‖a‖ := by rw [hr, norm_smul]
      rw [ha, hb, mul_one] at h1
      exact h1.symm
    choose pf hpf using hF4'
    obtain ⟨p, hp⟩ : ∃ p : OMA.S_mo_406661.UnitVec (lp (fun _ : I => ℂ) 2) → X,
        ∀ v, ‖inner ℂ (u (p v)) v.1‖ = 1 := ⟨fun v => pf v.1 v.2, fun v => hpf v.1 v.2⟩
    have hrep : ∀ v : OMA.S_mo_406661.UnitVec (lp (fun _ : I => ℂ) 2),
        ∃ r : ℂ, ‖r‖ = 1 ∧ v.1 = r • u (p v) :=
      fun v => hCS _ _ (hu1 _) v.2 (hp v)
    have hinn : ∀ v w : OMA.S_mo_406661.UnitVec (lp (fun _ : I => ℂ) 2),
        f (p v) (p w) = ‖inner ℂ v.1 w.1‖ := by
      intro v w
      obtain ⟨r, hr, hv⟩ := hrep v
      obtain ⟨s, hs, hw⟩ := hrep w
      have e : inner ℂ v.1 w.1 = inner ℂ (r • u (p v)) (s • u (p w)) := by rw [← hv, ← hw]
      rw [e, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hr, hs,
        one_mul, one_mul, hfu]
    refine ⟨lp (fun _ : I => ℂ) 2, inferInstance, inferInstance, inferInstance, p,
      ⟨?_, hinn, ?_⟩, ?_, ?_, hL, ?_⟩
    · intro x
      refine ⟨⟨u x, hu1 x⟩, ?_⟩
      have h1 : ‖inner ℂ (u (p ⟨u x, hu1 x⟩)) (u x)‖ = 1 := hp ⟨u x, hu1 x⟩
      rw [← hfu] at h1
      exact (hL _ _).mp h1
    · intro v w
      obtain ⟨r, hr, hv⟩ := hrep v
      obtain ⟨s, hs, hw⟩ := hrep w
      constructor
      · intro hpw
        have hr0 : r ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hr
          exact zero_ne_one hr
        have hs0 : s ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hs
          exact zero_ne_one hs
        refine ⟨s * r⁻¹, mul_ne_zero hs0 (inv_ne_zero hr0), ?_⟩
        calc w.1 = s • u (p w) := hw
          _ = s • u (p v) := by rw [hpw]
          _ = (s * r⁻¹) • (r • u (p v)) := by
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ hr0, mul_one]
          _ = (s * r⁻¹) • v.1 := by rw [← hv]
      · rintro ⟨a, -, ha⟩
        apply (hL _ _).mp
        rw [hinn, ha, inner_smul_right, norm_mul, inner_self_eq_norm_sq_to_K, v.2]
        have h1 : ‖w.1‖ = ‖a‖ * ‖v.1‖ := by rw [ha, norm_smul]
        rw [w.2, v.2, mul_one] at h1
        rw [← h1]
        simp
    · intro x y
      rw [hfu, Set.mem_Icc]
      refine ⟨norm_nonneg _, ?_⟩
      have h1 := norm_inner_le_norm (𝕜 := ℂ) (u x) (u y)
      rw [hu1, hu1, mul_one] at h1
      exact h1
    · intro x y
      rw [hfu, hfu]
      exact norm_inner_symm _ _
    · intro x y hxy a b ha hb hab
      have hxy0 : inner ℂ (u x) (u y) = 0 := by
        rw [hfu] at hxy
        exact norm_eq_zero.mp hxy
      have hyx0 : inner ℂ (u y) (u x) = 0 := inner_eq_zero_symm.mp hxy0
      have hxx : inner ℂ (u x) (u x) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu1]
        simp
      have hyy : inner ℂ (u y) (u y) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu1]
        simp
      obtain ⟨d, hd⟩ : ∃ d : lp (fun _ : I => ℂ) 2, d = (a : ℂ) • u x + (b : ℂ) • u y :=
        ⟨_, rfl⟩
      have hxd : inner ℂ (u x) d = a := by
        rw [hd, inner_add_right, inner_smul_right, inner_smul_right, hxx, hxy0, mul_one, mul_zero,
          add_zero]
      have hyd : inner ℂ (u y) d = b := by
        rw [hd, inner_add_right, inner_smul_right, inner_smul_right, hyx0, hyy, mul_zero, mul_one,
          zero_add]
      have hdd : inner ℂ d d = 1 := by
        have e : inner ℂ d d = inner ℂ ((a : ℂ) • u x + (b : ℂ) • u y) d := by rw [← hd]
        have h2 : (a : ℂ) * a + (b : ℂ) * b = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
          push_cast
          ring
        rw [e, inner_add_left, inner_smul_left, inner_smul_left, hxd, hyd, Complex.conj_ofReal,
          Complex.conj_ofReal, h2, hab, Complex.ofReal_one]
      have hd1 : ‖d‖ = 1 := by
        have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) d
        rw [hdd] at h1
        have h2' : ((‖d‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
          rw [Complex.ofReal_pow, Complex.ofReal_one]
          exact h1.symm
        have h2 : ‖d‖ ^ 2 = 1 := Complex.ofReal_injective h2'
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg d) two_ne_zero).mp h2
      obtain ⟨z, hz⟩ : ∃ z, ‖inner ℂ (u z) d‖ = 1 := ⟨pf d hd1, hpf d hd1⟩
      obtain ⟨r, hr, hdr⟩ := hCS (u z) d (hu1 z) hd1 hz
      refine ⟨z, ?_, ?_⟩
      · have e : inner ℂ (u x) d = r * inner ℂ (u x) (u z) := by rw [hdr, inner_smul_right]
        have h3 : ‖inner ℂ (u x) d‖ = ‖inner ℂ (u x) (u z)‖ := by rw [e, norm_mul, hr, one_mul]
        rw [hfu, ← h3, hxd, Complex.norm_real, Real.norm_of_nonneg ha.1]
      · have e : inner ℂ (u y) d = r * inner ℂ (u y) (u z) := by rw [hdr, inner_smul_right]
        have h3 : ‖inner ℂ (u y) d‖ = ‖inner ℂ (u y) (u z)‖ := by rw [e, norm_mul, hr, one_mul]
        rw [hfu, ← h3, hyd, Complex.norm_real, Real.norm_of_nonneg hb.1]
  · rintro ⟨H, _, _, _, p, ⟨hsurj, hinn, hproj⟩, -, -, hL, -⟩
    obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
    have hnorm : ∀ g : lp (fun _ : w => ℂ) 2, ‖g‖ ^ 2 = ∑' i, ‖g i‖ ^ 2 := by
      intro g
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) g
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      exact h
    have hsurj' : ∀ x, ∃ v, p v = x := hsurj
    choose rep hrep using hsurj'
    have hbn : ∀ i : w, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
    have hfun : ∀ v : H, (fun i : w => inner ℂ (b i) v) = ⇑(b.repr v) :=
      fun v => funext fun i => (b.repr_apply_apply v i).symm
    have hstar : ∀ (v : H) (i : w), star (inner ℂ (b i) v) = inner ℂ v (b i) :=
      fun v i => inner_conj_symm v (b i)
    refine ⟨hL, ↥w, fun i => p ⟨b i, hbn i⟩, fun x i => inner ℂ (b i) (rep x).1, ?_, ?_, ?_, ?_⟩
    · intro x i
      have h1 := hinn ⟨b i, hbn i⟩ (rep x)
      rw [hrep x] at h1
      exact h1.symm
    · intro x
      have h1 : Memℓp (fun i : w => inner ℂ (b i) (rep x).1) 2 := by
        rw [hfun]
        exact (b.repr (rep x).1).2
      have h2 : ∑' i : w, ‖inner ℂ (b i) (rep x).1‖ ^ 2 = 1 := by
        have h := hnorm (b.repr (rep x).1)
        rw [LinearIsometryEquiv.norm_map, (rep x).2, one_pow] at h
        simp only [b.repr_apply_apply] at h
        exact h.symm
      exact ⟨h1, h2⟩
    · intro x y
      have h1 := hinn (rep x) (rep y)
      rw [hrep, hrep] at h1
      rw [h1]
      simp only [hstar]
      rw [b.tsum_inner_mul_inner]
    · intro d hd hsum
      obtain ⟨g, hg⟩ : ∃ g : lp (fun _ : w => ℂ) 2, ∀ i, g i = d i := ⟨⟨d, hd⟩, fun _ => rfl⟩
      have hg1 : ‖g‖ = 1 := by
        have h := hnorm g
        simp only [hg] at h
        rw [hsum] at h
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg g) two_ne_zero).mp h
      obtain ⟨v, hv⟩ : ∃ v : H, b.repr v = g := ⟨b.repr.symm g, b.repr.apply_symm_apply g⟩
      have hv1 : ‖v‖ = 1 := by rw [← b.repr.norm_map, hv, hg1]
      have hdi : ∀ i, d i = inner ℂ (b i) v := by
        intro i
        rw [← hg, ← hv, b.repr_apply_apply]
      obtain ⟨a, -, ha⟩ : ∃ a : ℂ, a ≠ 0 ∧ (rep (p ⟨v, hv1⟩)).1 = a • v :=
        (hproj ⟨v, hv1⟩ (rep (p ⟨v, hv1⟩))).mp (hrep (p ⟨v, hv1⟩)).symm
      have ha1 : ‖a‖ = 1 := by
        have h1 : ‖(rep (p ⟨v, hv1⟩)).1‖ = ‖a‖ * ‖v‖ := by rw [ha, norm_smul]
        rw [(rep (p ⟨v, hv1⟩)).2, hv1, mul_one] at h1
        exact h1.symm
      refine ⟨p ⟨v, hv1⟩, ?_⟩
      simp only [hstar, hdi]
      rw [b.tsum_inner_mul_inner, ha, inner_smul_left, norm_mul, RCLike.norm_conj, ha1,
        inner_self_eq_norm_sq_to_K, hv1]
      simp
