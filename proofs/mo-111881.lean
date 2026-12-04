import OMAStatements.S_mo_111881

namespace OMA.X_mo_111881
open OMA.S_mo_111881 MvPowerSeries

abbrev A3 := MvPowerSeries (Fin 3) ℚ
abbrev A2 := MvPowerSeries (Fin 2) ℚ

theorem hs3 {τ : Type} (a : Fin 3 → MvPowerSeries τ ℚ) (h : ∀ s, constantCoeff (a s) = 0) :
    HasSubst a := hasSubst_of_constantCoeff_zero h
theorem hs2 {τ : Type} (a : Fin 2 → MvPowerSeries τ ℚ) (h : ∀ s, constantCoeff (a s) = 0) :
    HasSubst a := hasSubst_of_constantCoeff_zero h

theorem hkill (i : Fin 3) : HasSubst (Function.update (X : Fin 3 → A3) i 0) := by
  apply hs3; intro s
  by_cases h : s = i
  · subst h; simp
  · rw [Function.update_of_ne h]; simp

theorem dvd_sub_kill (i : Fin 3) (g : A3) :
    (X i : A3) ∣ g - subst (Function.update (X : Fin 3 → A3) i 0) g := by
  classical
  rw [X_dvd_iff]
  intro m hm
  rw [map_sub, coeff_subst (hkill i) g m]
  have hprod : ∀ d : Fin 3 →₀ ℕ, d i = 0 →
      (d.prod fun s e => (Function.update (X : Fin 3 → A3) i 0 s) ^ e) = monomial d 1 := by
    intro d hd
    rw [monomial_one_eq]
    apply Finsupp.prod_congr
    intro s hs
    have : s ≠ i := fun h => (Finsupp.mem_support_iff.1 hs) (h ▸ hd)
    rw [Function.update_of_ne this]
  rw [finsum_eq_single _ m]
  · rw [hprod m hm, coeff_monomial, if_pos rfl, smul_eq_mul, mul_one, sub_self]
  · intro d hd
    by_cases h0 : d i = 0
    · rw [hprod d h0, coeff_monomial, if_neg (Ne.symm hd), smul_zero]
    · have : (d.prod fun s e => (Function.update (X : Fin 3 → A3) i 0 s) ^ e) = 0 := by
        apply Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.2 h0)
        dsimp only
        rw [Function.update_self, zero_pow h0]
      rw [this, map_zero, smul_zero]


noncomputable def aΦ : Fin 3 → A2 := ![X 1 ^ 2, X 0, X 1]
noncomputable def aΨ : Fin 2 → A3 := ![X 1, X 2]
noncomputable def aσ : Fin 3 → A3 := ![X 2 ^ 2, X 1, X 2]
noncomputable def aτ : Fin 3 → A3 := ![X 0 + X 2 ^ 2, X 1, X 2]
noncomputable def aτ' : Fin 3 → A3 := ![X 0 - X 2 ^ 2, X 1, X 2]

theorem hΦ : HasSubst aΦ := hs3 _ (by intro s; fin_cases s <;> simp [aΦ])
theorem hΨ : HasSubst aΨ := hs2 _ (by intro s; fin_cases s <;> simp [aΨ])
theorem hσ : HasSubst aσ := hs3 _ (by intro s; fin_cases s <;> simp [aσ])
theorem hτ : HasSubst aτ := hs3 _ (by intro s; fin_cases s <;> simp [aτ])
theorem hτ' : HasSubst aτ' := hs3 _ (by intro s; fin_cases s <;> simp [aτ'])

theorem L2 (f : A3) : subst aτ' (subst aτ f) = f := by
  rw [subst_comp_subst_apply hτ hτ']
  have : (fun s => subst aτ' (aτ s)) = (X : Fin 3 → A3) := by
    funext s; fin_cases s <;>
      simp [aτ, subst_add hτ', subst_pow hτ', subst_X hτ'] <;> simp [aτ']
  rw [this, subst_self]; rfl

theorem L3 (f : A3) :
    subst aτ' (subst (Function.update (X : Fin 3 → A3) 0 0) (subst aτ f)) = subst aσ f := by
  rw [subst_comp_subst_apply hτ (hkill 0)]
  have e1 : (fun s => subst (Function.update (X : Fin 3 → A3) 0 0) (aτ s)) = aσ := by
    funext s; fin_cases s <;>
      simp [aτ, aσ, subst_add (hkill 0), subst_pow (hkill 0), subst_X (hkill 0)]
  rw [e1, subst_comp_subst_apply hσ hτ']
  have e2 : (fun s => subst aτ' (aσ s)) = aσ := by
    funext s; fin_cases s <;> simp [aσ, subst_pow hτ', subst_X hτ'] <;> simp [aτ']
  rw [e2]

theorem L4 (f : A3) : subst aΨ (subst aΦ f) = subst aσ f := by
  rw [subst_comp_subst_apply hΦ hΨ]
  congr 1
  funext s; fin_cases s <;> simp [aΦ, aσ, subst_pow hΨ, subst_X hΨ] <;> simp [aΨ]

theorem L5 (g : A2) : subst aΦ (subst aΨ g) = g := by
  rw [subst_comp_subst_apply hΨ hΦ]
  have : (fun s => subst aΦ (aΨ s)) = (X : Fin 2 → A2) := by
    funext s; fin_cases s <;> simp [aΨ, subst_X hΦ] <;> simp [aΦ]
  rw [this, subst_self]; rfl

theorem key_mem (f : A3) : f - subst aσ f ∈ relationIdeal := by
  obtain ⟨q, hq⟩ := dvd_sub_kill 0 (subst aτ f)
  have : f - subst aσ f = subst aτ' (subst aτ f -
      subst (Function.update (X : Fin 3 → A3) 0 0) (subst aτ f)) := by
    rw [subst_sub hτ', L2, L3]
  rw [this, hq, subst_mul hτ', subst_X hτ']
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem Φ_rel : subst aΦ ((X 0 : A3) - X 2 ^ 2) = 0 := by
  simp [subst_sub hΦ, subst_pow hΦ, subst_X hΦ]; simp [aΦ]

noncomputable def Φbar : Ambient →+* A2 :=
  Ideal.Quotient.lift relationIdeal (substAlgHom (R := ℚ) hΦ).toRingHom (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [Φ_rel, mul_zero])

theorem Φbar_mk (f : A3) : Φbar (Ideal.Quotient.mk relationIdeal f) = subst aΦ f := by
  simp [Φbar, coe_substAlgHom]

theorem Φbar_bij : Function.Bijective Φbar := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Φbar_mk] at ha
    have h1 : subst aσ f = 0 := by
      rw [← L4, ha, ← substAlgHom_apply (R := ℚ) hΨ, map_zero]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have := key_mem f
    rwa [h1, sub_zero] at this
  · intro g
    exact ⟨Ideal.Quotient.mk relationIdeal (subst aΨ g), by rw [Φbar_mk, L5]⟩


noncomputable def ab : Fin 2 → A2 := ![X 1 ^ 2, X 0]
theorem hb : HasSubst ab := hs2 _ (by intro s; fin_cases s <;> simp [ab])

theorem Φcoord (a : A2) : Φbar (coordinates a) = subst ab a := by
  simp only [coordinates, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [Φbar_mk, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hΦ]
  congr 1
  funext s; fin_cases s <;> simp [subst_X hΦ] <;> simp [aΦ, ab]

theorem bb (a : A2) : subst ab (subst ab a) = expand 2 two_ne_zero a := by
  rw [subst_comp_subst_apply hb hb, expand, substAlgHom_apply]
  congr 1
  funext s; fin_cases s
  · show subst ab ((X 1 : A2) ^ 2) = X 0 ^ 2
    rw [subst_pow hb, subst_X hb]; rfl
  · show subst ab (X 0 : A2) = X 1 ^ 2
    rw [subst_X hb]; rfl

theorem coord_inj : Function.Injective coordinates := by
  intro a b h
  have h2 : expand 2 two_ne_zero a = expand 2 two_ne_zero b := by
    rw [← bb a, ← bb b, ← Φcoord a, ← Φcoord b, h]
  ext m
  rw [← coeff_expand_smul 2 two_ne_zero a m, ← coeff_expand_smul 2 two_ne_zero b m, h2]


theorem odd_sq (N : ℕ) (v : PowerSeries ℚ) : v ^ 2 ≠ PowerSeries.X ^ (2 * N + 3) := by
  intro h
  have h1 := congrArg PowerSeries.order h
  rw [pow_two, PowerSeries.order_mul, PowerSeries.order_X_pow] at h1
  induction hv : PowerSeries.order v using ENat.recTopCoe with
  | top =>
    rw [hv] at h1; simp only [top_add] at h1
    have h3 : ((2 * N + 3 : ℕ) : ℕ∞) = ⊤ := by exact_mod_cast h1.symm
    exact ENat.coe_ne_top _ h3
  | coe k =>
    rw [hv] at h1
    have h2 : k + k = 2 * N + 3 := by exact_mod_cast h1
    omega

noncomputable def aα (N : ℕ) : Fin 2 → A2 := ![X 0 + X 1 ^ (2 * N + 3), X 1]
noncomputable def aα' (N : ℕ) : Fin 2 → A2 := ![X 0 - X 1 ^ (2 * N + 3), X 1]
theorem hα (N : ℕ) : HasSubst (aα N) := hs2 _ (by intro s; fin_cases s <;> simp [aα])
theorem hα' (N : ℕ) : HasSubst (aα' N) := hs2 _ (by intro s; fin_cases s <;> simp [aα'])

theorem αα' (N : ℕ) (f : A2) : subst (aα' N) (subst (aα N) f) = f := by
  rw [subst_comp_subst_apply (hα N) (hα' N)]
  have : (fun s => subst (aα' N) (aα N s)) = (X : Fin 2 → A2) := by
    funext s; fin_cases s
    · show subst (aα' N) ((X 0 : A2) + X 1 ^ (2 * N + 3)) = X 0
      rw [subst_add (hα' N), subst_pow (hα' N), subst_X (hα' N), subst_X (hα' N)]
      simp [aα']
    · show subst (aα' N) (X 1 : A2) = X 1
      rw [subst_X (hα' N)]; rfl
  rw [this, subst_self]; rfl

theorem α'α (N : ℕ) (f : A2) : subst (aα N) (subst (aα' N) f) = f := by
  rw [subst_comp_subst_apply (hα' N) (hα N)]
  have : (fun s => subst (aα N) (aα' N s)) = (X : Fin 2 → A2) := by
    funext s; fin_cases s
    · show subst (aα N) ((X 0 : A2) - X 1 ^ (2 * N + 3)) = X 0
      rw [subst_sub (hα N), subst_pow (hα N), subst_X (hα N), subst_X (hα N)]
      simp [aα]
    · show subst (aα N) (X 1 : A2) = X 1
      rw [subst_X (hα N)]; rfl
  rw [this, subst_self]; rfl

noncomputable def αe (N : ℕ) : A2 ≃+* A2 where
  toFun := subst (aα N)
  invFun := subst (aα' N)
  left_inv := αα' N
  right_inv := α'α N
  map_mul' := subst_mul (hα N)
  map_add' := subst_add (hα N)


noncomputable def aG : Fin 2 → A3 := ![X 0 + X 2, X 1]
noncomputable def aG0 : Fin 2 → A3 := ![X 0, X 1]
noncomputable def aπ (N : ℕ) : Fin 3 → A2 := ![X 0, X 1, X 1 ^ (2 * N + 3)]
theorem hG : HasSubst aG := hs2 _ (by intro s; fin_cases s <;> simp [aG])
theorem hG0 : HasSubst aG0 := hs2 _ (by intro s; fin_cases s <;> simp [aG0])
theorem hπ (N : ℕ) : HasSubst (aπ N) := hs3 _ (by intro s; fin_cases s <;> simp [aπ])

theorem J1 (N : ℕ) (a : A2) : subst (aπ N) (subst aG a) = subst (aα N) a := by
  rw [subst_comp_subst_apply hG (hπ N)]
  congr 1
  funext s; fin_cases s
  · show subst (aπ N) ((X 0 : A3) + X 2) = X 0 + X 1 ^ (2 * N + 3)
    rw [subst_add (hπ N), subst_X (hπ N), subst_X (hπ N)]; rfl
  · show subst (aπ N) (X 1 : A3) = X 1
    rw [subst_X (hπ N)]; rfl

theorem J2 (a : A2) :
    subst (Function.update (X : Fin 3 → A3) 2 0) (subst aG a) = subst aG0 a := by
  rw [subst_comp_subst_apply hG (hkill 2)]
  congr 1
  funext s; fin_cases s
  · show subst (Function.update (X : Fin 3 → A3) 2 0) ((X 0 : A3) + X 2) = X 0
    rw [subst_add (hkill 2), subst_X (hkill 2), subst_X (hkill 2)]; simp
  · show subst (Function.update (X : Fin 3 → A3) 2 0) (X 1 : A3) = X 1
    rw [subst_X (hkill 2)]; simp

theorem J3 (N : ℕ) (a : A2) : subst (aπ N) (subst aG0 a) = a := by
  rw [subst_comp_subst_apply hG0 (hπ N)]
  have : (fun s => subst (aπ N) (aG0 s)) = (X : Fin 2 → A2) := by
    funext s; fin_cases s
    · show subst (aπ N) (X 0 : A3) = X 0
      rw [subst_X (hπ N)]; rfl
    · show subst (aπ N) (X 1 : A3) = X 1
      rw [subst_X (hπ N)]; rfl
  rw [this, subst_self]; rfl

theorem X1_mem : (X 1 : A2) ∈ IsLocalRing.maximalIdeal A2 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
  simp

theorem jet (N : ℕ) (a : A2) :
    αe N a - a ∈ (IsLocalRing.maximalIdeal A2) ^ (N + 1) := by
  obtain ⟨q, hq⟩ := dvd_sub_kill 2 (subst aG a)
  have h : αe N a - a = X 1 ^ (2 * N + 3) * subst (aπ N) q := by
    show subst (aα N) a - a = _
    calc subst (aα N) a - a = subst (aπ N) (subst aG a) -
          subst (aπ N) (subst (Function.update (X : Fin 3 → A3) 2 0) (subst aG a)) := by
          rw [J1, J2, J3]
      _ = subst (aπ N) (X 2 * q) := by rw [← subst_sub (hπ N), hq]
      _ = X 1 ^ (2 * N + 3) * subst (aπ N) q := by rw [subst_mul (hπ N), subst_X (hπ N)]; rfl
  rw [h]
  apply Ideal.mul_mem_right
  exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow X1_mem _)

noncomputable def aκ : Fin 2 → MvPowerSeries Unit ℚ := ![X (), 0]
theorem hκ : HasSubst aκ := hs2 _ (by intro s; fin_cases s <;> simp [aκ])

theorem obstruction (N : ℕ) : ¬ ∃ β : Ambient ≃+* Ambient, ∀ a : A2,
    β (coordinates a) = coordinates (αe N a) := by
  rintro ⟨β, hβ⟩
  have hz : (Ideal.Quotient.mk relationIdeal (X 2 : A3)) ^ 2 = coordinates (X 0) := by
    rw [← map_pow]
    simp only [coordinates, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, rename_X]
    rw [Ideal.Quotient.eq]
    have e0 : (Fin.castLE (by decide : 2 ≤ 3) (0 : Fin 2)) = 0 := rfl
    rw [e0, ← neg_sub]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mem_span_singleton_self _)
  have hα0 : αe N (X 0) = X 0 + X 1 ^ (2 * N + 3) := by
    show subst (aα N) (X 0) = _
    rw [subst_X (hα N)]; rfl
  have he : (β (Ideal.Quotient.mk relationIdeal (X 2 : A3))) ^ 2 =
      coordinates (X 0) + coordinates (X 1) ^ (2 * N + 3) := by
    rw [← map_pow, hz, hβ, hα0, map_add, map_pow]
  have hψ0 : subst aκ (Φbar (coordinates (X 0))) = 0 := by
    rw [Φcoord]
    show subst aκ (subst ab (X 0)) = 0
    rw [subst_X hb]
    show subst aκ ((X 1 : A2) ^ 2) = 0
    rw [subst_pow hκ, subst_X hκ]; simp [aκ]
  have hψ1 : subst aκ (Φbar (coordinates (X 1))) = X () := by
    rw [Φcoord]
    show subst aκ (subst ab (X 1)) = X ()
    rw [subst_X hb]
    show subst aκ (X 0 : A2) = X ()
    rw [subst_X hκ]; rfl
  apply odd_sq N (subst aκ (Φbar (β (Ideal.Quotient.mk relationIdeal (X 2 : A3)))))
  have h2 := congrArg (fun g => subst aκ (Φbar g)) he
  simp only [map_add, map_pow] at h2
  rw [subst_pow hκ, subst_add hκ, subst_pow hκ, hψ0, hψ1, zero_add] at h2
  exact h2

theorem main' :
    Function.Injective coordinates ∧
      Nonempty (Ambient ≃+* CoordinateSeries) ∧
      ∀ N : ℕ, ∃ α : CoordinateSeries ≃+* CoordinateSeries,
        (∀ a, α a - a ∈ (IsLocalRing.maximalIdeal CoordinateSeries) ^ (N + 1)) ∧
        ¬ ∃ β : Ambient ≃+* Ambient, ∀ a : CoordinateSeries,
          β (coordinates a) = coordinates (α a) :=
  ⟨coord_inj, ⟨RingEquiv.ofBijective Φbar Φbar_bij⟩,
    fun N => ⟨αe N, jet N, obstruction N⟩⟩

end OMA.X_mo_111881

theorem OMA.solution : type_of% @OMA.S_mo_111881.main := by
  exact OMA.X_mo_111881.main'
