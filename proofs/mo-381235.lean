import OMAStatements.S_mo_381235

open OMA.S_mo_381235
open scoped Cardinal Classical

theorem mk_H_le : Cardinal.mk H ≤ Cardinal.continuum := by
  have h1 : Cardinal.mk H ≤ Cardinal.mk (ℕ → ℂ) :=
    Cardinal.mk_le_of_injective (f := fun x : H => (x : ℕ → ℂ)) (fun x y h => Subtype.ext h)
  have h2 : Cardinal.mk (ℕ → ℂ) = Cardinal.continuum := by
    rw [Cardinal.mk_arrow]
    simp [Cardinal.continuum_power_aleph0]
  exact h2 ▸ h1

theorem geom_mem (t : Set.Ioo (0:ℝ) 1) :
    Memℓp (fun n : ℕ => ((t.1 : ℝ) : ℂ) ^ n) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h0 : 0 ≤ t.1 := t.2.1.le
  have h1 : t.1 < 1 := t.2.2
  have : Summable fun n : ℕ => (t.1 ^ 2) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by nlinarith [t.2.1])
  refine this.congr fun n => ?_
  simp [norm_pow, abs_of_nonneg h0, ← pow_mul, mul_comm]

noncomputable def geom (t : Set.Ioo (0:ℝ) 1) : H :=
  ⟨fun n => ((t.1 : ℝ) : ℂ) ^ n, geom_mem t⟩

noncomputable def coeLin : H →ₗ[ℂ] (Multiplicative ℕ → ℂ) where
  toFun x := fun m => (x : ℕ → ℂ) (Multiplicative.toAdd m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem geom_li : LinearIndependent ℂ geom := by
  have h := linearIndependent_monoidHom (Multiplicative ℕ) ℂ
  have hinj : Function.Injective (fun t : Set.Ioo (0:ℝ) 1 => powersHom ℂ ((t.1 : ℝ) : ℂ)) := by
    intro a b hab
    have := congrArg (fun f : Multiplicative ℕ →* ℂ => f (Multiplicative.ofAdd 1)) hab
    simp at this
    exact Subtype.ext this
  refine LinearIndependent.of_comp coeLin ?_
  have e : (coeLin ∘ geom) = ((fun f : Multiplicative ℕ →* ℂ => (f : Multiplicative ℕ → ℂ)) ∘
      (fun t : Set.Ioo (0:ℝ) 1 => powersHom ℂ ((t.1 : ℝ) : ℂ))) := by
    funext t n
    simp [coeLin, geom]
    rfl
  rw [e]
  exact h.comp _ hinj

theorem continuum_le_rank : Cardinal.continuum ≤ Module.rank ℂ H := by
  have := geom_li.cardinal_le_rank
  rwa [Cardinal.mk_Ioo_real one_pos] at this

theorem rank_H : Module.rank ℂ H = Cardinal.continuum :=
  le_antisymm ((rank_le_card (R := ℂ) (M := H)).trans mk_H_le) continuum_le_rank

theorem mk_dual : Cardinal.mk (H →ₗ[ℂ] ℂ) = 2 ^ Cardinal.continuum := by
  obtain ⟨⟨ι, b⟩⟩ := Module.Free.exists_basis (R := ℂ) (M := H)
  have hι : Cardinal.mk ι = Cardinal.continuum := by
    rw [b.mk_eq_rank'', rank_H]
  rw [← (b.constr ℂ (M' := ℂ)).toEquiv.cardinal_eq]
  simp only [Cardinal.mk_arrow, hι, Cardinal.mk_complex, Cardinal.lift_id]
  exact Cardinal.power_self_eq Cardinal.aleph0_le_continuum

theorem mk_cont_le : Cardinal.mk {f : H →ₗ[ℂ] ℂ // Continuous f} ≤ Cardinal.continuum := by
  have h1 : Cardinal.mk {f : H →ₗ[ℂ] ℂ // Continuous f} ≤ Cardinal.mk (H →L[ℂ] ℂ) :=
    Cardinal.mk_le_of_injective
      (f := fun f => (⟨f.1, f.2⟩ : H →L[ℂ] ℂ))
      (fun a b h => Subtype.ext (congrArg (fun g : H →L[ℂ] ℂ => g.toLinearMap) h))
  have h2 : Cardinal.mk (H →L[ℂ] ℂ) = Cardinal.mk H :=
    (InnerProductSpace.toDual ℂ H).toEquiv.cardinal_eq.symm
  exact h1.trans (h2 ▸ mk_H_le)

theorem unitary_ext (U V : H ≃ₗᵢ[ℂ] H)
    (h : ∀ n : ℕ, U (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)) = V (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ))) : U = V := by
  refine LinearIsometryEquiv.ext fun x => ?_
  have hs := lp.hasSum_single (E := fun _ : ℕ => ℂ) (p := 2) (by simp) x
  have hU := hs.map U U.continuous
  have hV := hs.map V V.continuous
  have e : (U ∘ fun i : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 i (x i)) = (V ∘ fun i : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 i (x i)) := by
    funext i
    have : lp.single (E := fun _ : ℕ => ℂ) 2 i (x i) = x i • lp.single (E := fun _ : ℕ => ℂ) 2 i (1 : ℂ) := by
      rw [← lp.single_smul]; simp
    simp [this, h i]
  rw [e] at hU
  exact hU.unique hV

theorem mk_unitary_le : Cardinal.mk (H ≃ₗᵢ[ℂ] H) ≤ Cardinal.continuum := by
  have h1 : Cardinal.mk (H ≃ₗᵢ[ℂ] H) ≤ Cardinal.mk (ℕ → H) :=
    Cardinal.mk_le_of_injective (f := fun U n => U (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)))
      (fun U V h => unitary_ext U V (fun n => congrFun h n))
  have h2 : Cardinal.mk (ℕ → H) ≤ Cardinal.continuum := by
    rw [Cardinal.mk_arrow]
    simp only [Cardinal.lift_id, Cardinal.mk_nat]
    calc Cardinal.mk H ^ Cardinal.aleph0 ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
          Cardinal.power_le_power_right mk_H_le
      _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
  exact h1.trans h2

theorem eq_smul_of_ker_le {f g : H →ₗ[ℂ] ℂ} {v : H} (hv : f v = 1)
    (h : LinearMap.ker f ≤ LinearMap.ker g) : g = g v • f := by
  ext x
  have hx : x - f x • v ∈ LinearMap.ker f := by simp [hv]
  have := h hx
  rw [LinearMap.mem_ker, map_sub, map_smul] at this
  simp only [LinearMap.smul_apply, smul_eq_mul] at this ⊢
  linear_combination this

theorem exists_one {f : H →ₗ[ℂ] ℂ} (hf : f ≠ 0) : ∃ v, f v = 1 := by
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (LinearMap.ext hcon)
  exact ⟨(f w)⁻¹ • w, by simp [hw]⟩

theorem disc_ne_zero {f : H →ₗ[ℂ] ℂ} (hf : ¬ Continuous f) : f ≠ 0 := by
  rintro rfl
  exact hf continuous_const

theorem disc_dense {f : H →ₗ[ℂ] ℂ} (hf : ¬ Continuous f) : Dense (LinearMap.ker f : Set H) := by
  rcases f.isClosed_or_dense_ker with h | h
  · exact absurd (f.continuous_of_isClosed_ker h) hf
  · exact h

theorem dense_disc {f : H →ₗ[ℂ] ℂ} (hf0 : f ≠ 0) (hd : Dense (LinearMap.ker f : Set H)) :
    ¬ Continuous f := by
  intro hc
  have hcl : IsClosed (LinearMap.ker f : Set H) := by
    have : (LinearMap.ker f : Set H) = f ⁻¹' {0} := by ext; simp
    rw [this]
    exact (isClosed_singleton).preimage hc
  have hu : (LinearMap.ker f : Set H) = Set.univ := by
    rw [← hcl.closure_eq]; exact hd.closure_eq
  apply hf0
  ext x
  have : x ∈ LinearMap.ker f := by
    rw [← SetLike.mem_coe, hu]; trivial
  simpa using this

abbrev DHT := {L : Submodule ℂ H // IsDenseHyperplane L}

theorem disc_isDH {f : H →ₗ[ℂ] ℂ} (hf : ¬ Continuous f) : IsDenseHyperplane (LinearMap.ker f) :=
  ⟨⟨f, disc_ne_zero hf, rfl⟩, disc_dense hf⟩

noncomputable def Phi (f : {f : H →ₗ[ℂ] ℂ // ¬ Continuous f}) : DHT :=
  ⟨LinearMap.ker f.1, disc_isDH f.2⟩

theorem mk_disc : Cardinal.mk {f : H →ₗ[ℂ] ℂ // ¬ Continuous f} = 2 ^ Cardinal.continuum := by
  apply le_antisymm
  · rw [← mk_dual]
    exact Cardinal.mk_subtype_le _
  · by_contra hlt
    push Not at hlt
    have h1 : Cardinal.mk {f : H →ₗ[ℂ] ℂ // Continuous f} < 2 ^ Cardinal.continuum :=
      lt_of_le_of_lt mk_cont_le (Cardinal.cantor _)
    have h2 := Cardinal.add_lt_of_lt
      (Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le) h1 hlt
    have h3 : Cardinal.mk (H →ₗ[ℂ] ℂ) = Cardinal.mk {f : H →ₗ[ℂ] ℂ // Continuous f} +
        Cardinal.mk {f : H →ₗ[ℂ] ℂ // ¬ Continuous f} := by
      have := Cardinal.mk_congr (Equiv.sumCompl (fun f : H →ₗ[ℂ] ℂ => Continuous f))
      rw [Cardinal.mk_sum] at this
      simpa using this.symm
    rw [← h3, mk_dual] at h2
    exact lt_irrefl _ h2

theorem fibre_le (b : DHT) : Cardinal.mk (Phi ⁻¹' {b}) ≤ Cardinal.continuum := by
  by_cases hne : (Phi ⁻¹' {b}).Nonempty
  · obtain ⟨f₀, hf₀⟩ := hne
    obtain ⟨v, hv⟩ := exists_one (disc_ne_zero f₀.2)
    have hk : ∀ f : Phi ⁻¹' {b}, LinearMap.ker f.1.1 = LinearMap.ker f₀.1 := by
      intro f
      have h1 : Phi f.1 = b := f.2
      have h2 : Phi f₀ = b := hf₀
      have := congrArg Subtype.val (h1.trans h2.symm)
      simpa [Phi] using this
    have hinj : Function.Injective (fun f : Phi ⁻¹' {b} => f.1.1 v) := by
      intro f g hfg
      have e1 := eq_smul_of_ker_le hv (le_of_eq (hk f).symm)
      have e2 := eq_smul_of_ker_le hv (le_of_eq (hk g).symm)
      apply Subtype.ext
      apply Subtype.ext
      rw [e1, e2]
      simp only at hfg
      rw [hfg]
    have := Cardinal.mk_le_of_injective hinj
    rwa [Cardinal.mk_complex] at this
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

theorem mk_DH : Cardinal.mk DHT = 2 ^ Cardinal.continuum := by
  apply le_antisymm
  · calc Cardinal.mk DHT ≤ Cardinal.mk (Set H) :=
          Cardinal.mk_le_of_injective (f := fun L : DHT => ((L.1 : Set H)))
            (fun a b h => Subtype.ext (SetLike.coe_injective h))
      _ = 2 ^ Cardinal.mk H := Cardinal.mk_set
      _ ≤ 2 ^ Cardinal.continuum := Cardinal.power_le_power_left two_ne_zero mk_H_le
  · by_contra hlt
    push Not at hlt
    have h1 := Cardinal.mk_le_mk_mul_of_mk_preimage_le Phi fibre_le
    rw [mk_disc] at h1
    have h2 := Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le)
      hlt (Cardinal.cantor _)
    exact absurd h1 (not_le.mpr h2)

theorem mem_orbit_self {L : Submodule ℂ H} (hL : IsDenseHyperplane L) : L ∈ orbit L :=
  ⟨hL, LinearIsometryEquiv.refl ℂ H, by simp⟩

theorem orbit_eq_of {L M : Submodule ℂ H} (U : H ≃ₗᵢ[ℂ] H) (h : U '' (L : Set H) = (M : Set H)) :
    orbit L = orbit M := by
  ext N
  constructor
  · rintro ⟨hN, V, hV⟩
    refine ⟨hN, U.symm.trans V, ?_⟩
    rw [← hV, ← h, Set.image_image]
    simp
  · rintro ⟨hN, V, hV⟩
    refine ⟨hN, U.trans V, ?_⟩
    rw [← hV, ← h, Set.image_image]
    simp

theorem mk_orbit_le (L : Submodule ℂ H) : Cardinal.mk (orbit L) ≤ Cardinal.continuum := by
  have hM : ∀ M : orbit L, ∃ U : H ≃ₗᵢ[ℂ] H, U '' (L : Set H) = (M.1 : Set H) := fun M => M.2.2
  choose g hg using hM
  have : Cardinal.mk (orbit L) ≤ Cardinal.mk (H ≃ₗᵢ[ℂ] H) := by
    refine Cardinal.mk_le_of_injective (f := g) ?_
    intro M M' h
    apply Subtype.ext
    apply SetLike.coe_injective
    rw [← hg M, ← hg M', h]
  exact this.trans mk_unitary_le

noncomputable def Ob (L : DHT) : Set.range (fun L : DHT => orbit L.1) :=
  ⟨orbit L.1, L, rfl⟩

theorem fibre_orbit_le (s : Set.range (fun L : DHT => orbit L.1)) :
    Cardinal.mk (Ob ⁻¹' {s}) ≤ Cardinal.continuum := by
  by_cases hne : (Ob ⁻¹' {s}).Nonempty
  · obtain ⟨L₀, hL₀⟩ := hne
    have hs : ∀ L : Ob ⁻¹' {s}, orbit L.1.1 = orbit L₀.1 := by
      intro L
      have h1 : Ob L.1 = s := L.2
      have h2 : Ob L₀ = s := hL₀
      have := congrArg Subtype.val (h1.trans h2.symm)
      simpa [Ob] using this
    have hinj : Function.Injective
        (fun L : Ob ⁻¹' {s} => (⟨L.1.1, (hs L) ▸ mem_orbit_self L.1.2⟩ : orbit L₀.1)) := by
      intro a b h
      apply Subtype.ext
      apply Subtype.ext
      simpa using congrArg Subtype.val h
    exact (Cardinal.mk_le_of_injective hinj).trans (mk_orbit_le _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

theorem mk_orbits : Cardinal.mk (Set.range fun L : DHT => orbit L.1) = 2 ^ Cardinal.continuum := by
  apply le_antisymm
  · rw [← mk_DH]
    exact Cardinal.mk_range_le
  · by_contra hlt
    push Not at hlt
    have h1 := Cardinal.mk_le_mk_mul_of_mk_preimage_le Ob fibre_orbit_le
    rw [mk_DH] at h1
    have h2 := Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le)
      hlt (Cardinal.cantor _)
    exact absurd h1 (not_le.mpr h2)

theorem OMA.solution : type_of% @OMA.S_mo_381235.main := by
  refine ⟨?_, mk_orbits⟩
  by_contra hcon
  push Not at hcon
  have hsub : Subsingleton (Set.range fun L : DHT => orbit L.1) := by
    refine ⟨?_⟩
    rintro ⟨_, L1, rfl⟩ ⟨_, L2, rfl⟩
    obtain ⟨U, hU⟩ := hcon L1.1 L2.1 L1.2 L2.2
    exact Subtype.ext (orbit_eq_of U hU)
  have h1 : Cardinal.mk (Set.range fun L : DHT => orbit L.1) ≤ 1 :=
    Cardinal.le_one_iff_subsingleton.mpr hsub
  rw [mk_orbits] at h1
  have : (1 : Cardinal) < 2 ^ Cardinal.continuum :=
    (Cardinal.one_lt_aleph0.trans_le Cardinal.aleph0_le_continuum).trans (Cardinal.cantor _)
  exact absurd h1 (not_le.mpr this)
