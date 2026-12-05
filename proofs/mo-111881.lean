import OMAStatements.S_mo_111881
import Mathlib

namespace OMA.P111881

open MvPowerSeries OMA.S_mo_111881

section generic

variable {σ : Type*} [Finite σ] [DecidableEq σ]

-- the substitution data of a shear `X i ↦ X i + ε X j ^ d`
noncomputable def shearFun (i j : σ) (d : ℕ) (ε : ℚ) : σ → MvPowerSeries σ ℚ :=
  Function.update X i (X i + C ε * X j ^ d)

lemma shearFun_hasSubst (i j : σ) {d : ℕ} (hd : d ≠ 0) (ε : ℚ) :
    HasSubst (shearFun i j d ε) := by
  apply hasSubst_of_constantCoeff_zero
  intro s
  by_cases hs : s = i
  · subst hs
    simp [shearFun, hd]
  · simp [shearFun, hs]

lemma shearFun_self (i j : σ) (d : ℕ) (ε : ℚ) :
    shearFun i j d ε i = X i + C ε * X j ^ d := by
  simp [shearFun]

lemma shearFun_ne (i j : σ) (d : ℕ) (ε : ℚ) {s : σ} (hs : s ≠ i) :
    shearFun i j d ε s = X s := by
  simp [shearFun, hs]

lemma shearFun_comp (i j : σ) (hij : j ≠ i) {d : ℕ} (hd : d ≠ 0) (ε : ℚ) (s : σ) :
    subst (shearFun i j d (-ε)) (shearFun i j d ε s) = X s := by
  have h := shearFun_hasSubst i j hd (-ε)
  by_cases hs : s = i
  · subst hs
    rw [shearFun_self, subst_add h, subst_mul h, subst_pow h, subst_X h, subst_X h, shearFun_self,
      shearFun_ne _ _ _ _ hij, subst_C]
    simp
  · rw [shearFun_ne _ _ _ _ hs, subst_X h, shearFun_ne _ _ _ _ hs]

-- the shear automorphism
noncomputable def shear (i j : σ) (hij : j ≠ i) {d : ℕ} (hd : d ≠ 0) (ε : ℚ) :
    MvPowerSeries σ ℚ ≃+* MvPowerSeries σ ℚ :=
  RingEquiv.ofRingHom
    (substAlgHom (R := ℚ) (shearFun_hasSubst i j hd ε) : MvPowerSeries σ ℚ →+* MvPowerSeries σ ℚ)
    (substAlgHom (R := ℚ) (shearFun_hasSubst i j hd (-ε)) : MvPowerSeries σ ℚ →+* MvPowerSeries σ ℚ)
    (RingHom.ext fun f => by
      have h1 := shearFun_hasSubst i j hd ε
      have h2 := shearFun_hasSubst i j hd (-ε)
      have := shearFun_comp i j hij hd (-ε)
      rw [neg_neg] at this
      simp [subst_comp_subst_apply h2 h1, this, subst_self])
    (RingHom.ext fun f => by
      have h1 := shearFun_hasSubst i j hd ε
      have h2 := shearFun_hasSubst i j hd (-ε)
      have := shearFun_comp i j hij hd ε
      simp [subst_comp_subst_apply h1 h2, this, subst_self])

lemma shear_apply (i j : σ) (hij : j ≠ i) {d : ℕ} (hd : d ≠ 0) (ε : ℚ) (f : MvPowerSeries σ ℚ) :
    shear i j hij hd ε f = subst (shearFun i j d ε) f := by
  simp [shear]

lemma subst_sub_dvd {τ : Type*} {a b : σ → MvPowerSeries τ ℚ} (ha : HasSubst a) (hb : HasSubst b)
    (i : τ) (d : ℕ) (h : ∀ s, (X i : MvPowerSeries τ ℚ) ^ d ∣ a s - b s) (f : MvPowerSeries σ ℚ) :
    (X i : MvPowerSeries τ ℚ) ^ d ∣ subst a f - subst b f := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_subst ha, coeff_subst hb, sub_eq_zero]
  refine finsum_congr fun e => ?_
  congr 1
  have h2 : (X i : MvPowerSeries τ ℚ) ^ d ∣
      (e.prod fun s k => a s ^ k) - (e.prod fun s k => b s ^ k) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    simp only [map_finsuppProd, map_pow]
    refine Finsupp.prod_congr fun s _ => ?_
    congr 1
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact h s
  have h3 := X_pow_dvd_iff.mp h2 m hm
  rwa [map_sub, sub_eq_zero] at h3

lemma shear_sub_dvd (i j : σ) (hij : j ≠ i) {d : ℕ} (hd : d ≠ 0) (ε : ℚ) (f : MvPowerSeries σ ℚ) :
    (X j : MvPowerSeries σ ℚ) ^ d ∣ shear i j hij hd ε f - f := by
  have h := subst_sub_dvd (shearFun_hasSubst i j hd ε) HasSubst.X j d (fun s => ?_) f
  · rwa [subst_self, id, ← shear_apply i j hij hd ε f] at h
  · by_cases hs : s = i
    · subst hs
      simp [shearFun_self]
    · simp [shearFun_ne _ _ _ _ hs]

end generic

section specific

lemma relation_le_ker {S : Type*} [CommRing S] (φ : AmbientSeries →+* S)
    (h : φ (X 0) = φ (X 2) ^ 2) : ∀ a ∈ relationIdeal, φ a = 0 := by
  intro a ha
  rw [relationIdeal, Ideal.mem_span_singleton] at ha
  obtain ⟨g, rfl⟩ := ha
  simp [h]

lemma mk_X0 : Ideal.Quotient.mk relationIdeal (X 0) = (Ideal.Quotient.mk relationIdeal (X 2)) ^ 2 := by
  rw [← map_pow, Ideal.Quotient.eq, relationIdeal]
  exact Ideal.mem_span_singleton_self _

-- the embedding of the one-point type onto the middle variable
def unitEmb : Unit ↪ Fin 3 := ⟨fun _ => 1, fun _ _ _ => rfl⟩

-- kill the outer variables
noncomputable def theta : AmbientSeries →ₐ[ℚ] PowerSeries ℚ := killCompl unitEmb

lemma theta_X0 : theta (X 0) = 0 :=
  killCompl_X_eq_zero (by
    rintro ⟨u, hu⟩
    have h1 : unitEmb u = 1 := rfl
    rw [h1] at hu
    exact absurd hu (by decide))
lemma theta_X2 : theta (X 2) = 0 :=
  killCompl_X_eq_zero (by
    rintro ⟨u, hu⟩
    have h1 : unitEmb u = 1 := rfl
    rw [h1] at hu
    exact absurd hu (by decide))
lemma theta_X1 : theta (X 1) = PowerSeries.X := killCompl_X (e := unitEmb) ()

-- the induced hom on the quotient
noncomputable def thetaBar : Ambient →+* PowerSeries ℚ :=
  Ideal.Quotient.lift relationIdeal (theta : AmbientSeries →+* PowerSeries ℚ)
    (relation_le_ker _ (by simp [theta_X0, theta_X2]))

lemma no_ext (N : ℕ) (β : Ambient →+* Ambient)
    (h : β (Ideal.Quotient.mk relationIdeal (X 0)) = Ideal.Quotient.mk relationIdeal (X 0) +
      (Ideal.Quotient.mk relationIdeal (X 1)) ^ (2 * N + 1)) : False := by
  have hw : (thetaBar (β (Ideal.Quotient.mk relationIdeal (X 2)))) ^ 2
      = PowerSeries.X ^ (2 * N + 1) := by
    rw [← map_pow, ← map_pow, ← mk_X0, h, map_add, map_pow, thetaBar, Ideal.Quotient.lift_mk,
      Ideal.Quotient.lift_mk]
    simp [theta_X0, theta_X1]
  have ho := congrArg PowerSeries.order hw
  rw [PowerSeries.order_pow, PowerSeries.order_X_pow] at ho
  cases hk : (thetaBar (β (Ideal.Quotient.mk relationIdeal (X 2)))).order with
  | top =>
    rw [hk] at ho
    exact ENat.natCast_ne_top _ (ho.symm.trans (by simp))
  | coe k =>
    rw [hk] at ho
    rw [nsmul_eq_mul] at ho
    have : 2 * k = 2 * N + 1 := by exact_mod_cast ho
    omega

lemma X_pow_mem (N : ℕ) : (X 1 : CoordinateSeries) ^ (2 * N + 1) ∈
    IsLocalRing.maximalIdeal CoordinateSeries ^ (N + 1) := by
  have h1 : (X 1 : CoordinateSeries) ∈ IsLocalRing.maximalIdeal CoordinateSeries := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
    simp
  exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow h1 _)

-- substitution data killing the relation and doubling exponents on the coordinates
noncomputable def qFun : Fin 3 → AmbientSeries := ![X 1 ^ 2, X 2 ^ 2, X 1]

lemma qFun_hasSubst : HasSubst qFun :=
  hasSubst_of_constantCoeff_zero (by intro s; fin_cases s <;> simp [qFun])

lemma qFun_rename (a : CoordinateSeries) :
    subst qFun (rename (Fin.castLE (by decide : 2 ≤ 3)) a) =
      rename (Fin.succEmb 2) (expand 2 two_ne_zero a) := by
  rw [rename_eq_subst, rename_eq_subst, expand, substAlgHom_apply,
    subst_comp_subst_apply (HasSubst.X_comp _) qFun_hasSubst,
    subst_comp_subst_apply (HasSubst.X_pow two_ne_zero) (HasSubst.X_comp _)]
  congr 1
  funext s
  simp only [Function.comp_apply]
  rw [subst_X qFun_hasSubst, subst_pow (HasSubst.X_comp _), subst_X (HasSubst.X_comp _)]
  fin_cases s <;> simp [qFun]

lemma coordinates_injective : Function.Injective coordinates := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : rename (Fin.castLE (by decide : 2 ≤ 3)) a ∈ relationIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  have h2 := relation_le_ker (substAlgHom (R := ℚ) qFun_hasSubst : AmbientSeries →+* AmbientSeries)
    (by
      rw [RingHom.coe_coe, substAlgHom_apply, substAlgHom_apply, subst_X qFun_hasSubst,
        subst_X qFun_hasSubst]
      simp [qFun]) _ h1
  have h3 : rename (Fin.succEmb 2) (expand 2 two_ne_zero a) = 0 := by
    rw [← qFun_rename]
    simpa using h2
  have h4 : expand 2 two_ne_zero a = 0 :=
    rename_injective (Fin.succEmb 2) (by rw [h3, map_zero])
  ext m
  have h5 := congrArg (coeff (2 • m)) h4
  simpa using h5

-- the shear straightening the relation
noncomputable def tEquiv : AmbientSeries ≃+* AmbientSeries :=
  shear (0 : Fin 3) 2 (by decide) two_ne_zero 1

lemma tEquiv_rel : tEquiv (X 0 - X 2 ^ 2) = X 0 := by
  have h := shearFun_hasSubst (0 : Fin 3) 2 two_ne_zero 1
  rw [tEquiv, shear_apply, subst_sub h, subst_pow h, subst_X h, subst_X h, shearFun_self,
    shearFun_ne _ _ _ _ (by decide)]
  simp

lemma killCompl_eq_zero_iff (f : AmbientSeries) :
    killCompl (Fin.succEmb 2) f = 0 ↔ X 0 ∣ f := by
  rw [X_dvd_iff]
  constructor
  · intro h m hm
    obtain ⟨x, rfl⟩ : m ∈ Set.range (Finsupp.embDomain (Fin.succEmb 2)) := by
      rw [Finsupp.mem_range_embDomain_iff]
      intro t ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        simp [hm] at ht
      exact ⟨t.pred ht0, by simp⟩
    rw [← coeff_killCompl, h, map_zero]
  · intro h
    ext x
    rw [coeff_killCompl, map_zero]
    apply h
    exact Finsupp.embDomain_of_notMem_range _ _ _ (by simp)

-- the projection whose kernel is the relation ideal
noncomputable def piHom : AmbientSeries →+* CoordinateSeries :=
  ((killCompl (Fin.succEmb 2) : AmbientSeries →ₐ[ℚ] CoordinateSeries) :
    AmbientSeries →+* CoordinateSeries).comp
    (tEquiv : AmbientSeries →+* AmbientSeries)

lemma ker_piHom : relationIdeal = RingHom.ker piHom := by
  ext f
  rw [RingHom.mem_ker, piHom, RingHom.comp_apply]
  change _ ↔ killCompl (Fin.succEmb 2) (tEquiv f) = 0
  rw [killCompl_eq_zero_iff, ← tEquiv_rel, map_dvd_iff, relationIdeal, Ideal.mem_span_singleton]

lemma piHom_surjective : Function.Surjective piHom := by
  intro b
  refine ⟨tEquiv.symm (rename (Fin.succEmb 2) b), ?_⟩
  simpa [piHom] using killCompl_rename_app (e := Fin.succEmb 2) b

-- the isomorphism
noncomputable def ambientEquiv : Ambient ≃+* CoordinateSeries :=
  (Ideal.quotEquivOfEq ker_piHom).trans (RingHom.quotientKerEquivOfSurjective piHom_surjective)

end specific

end OMA.P111881

theorem OMA.solution : type_of% @OMA.S_mo_111881.main := by
  refine ⟨OMA.P111881.coordinates_injective, ⟨OMA.P111881.ambientEquiv⟩, fun N => ?_⟩
  refine ⟨OMA.P111881.shear (0 : Fin 2) 1 (by decide) (Nat.succ_ne_zero (2 * N)) 1,
    fun a => ?_, ?_⟩
  · exact Ideal.mem_of_dvd _ (OMA.P111881.shear_sub_dvd _ _ _ _ _ a) (OMA.P111881.X_pow_mem N)
  · rintro ⟨β, hβ⟩
    apply OMA.P111881.no_ext N (β : OMA.S_mo_111881.Ambient →+* OMA.S_mo_111881.Ambient)
    have h := hβ (MvPowerSeries.X 0)
    have hs := OMA.P111881.shearFun_hasSubst (0 : Fin 2) 1 (Nat.succ_ne_zero (2 * N)) 1
    rw [OMA.P111881.shear_apply, MvPowerSeries.subst_X hs, OMA.P111881.shearFun_self] at h
    simpa [OMA.S_mo_111881.coordinates] using h
