import OMAStatements.S_mo_118091

/-!
Lozio. A criterion for MO 118091 using two independent obstructions.
The ordinary kernel obstruction is separated by Krull intersection.
The image obstruction propagates from a single Artin-Rees level.
-/

open Filter OMA.S_mo_118091

namespace Lozio

universe u

variable {R : Type u} [CommRing R] {M N : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

lemma image_test (d : M →ₗ[R] N) (B : Submodule R M) (hB : B ≤ d.ker) (J : Ideal R) :
    Submodule.comap d (J • ⊤) ≤ B ⊔ J • ⊤ ↔
      d.ker ≤ B ⊔ J • ⊤ ∧ J • ⊤ ⊓ d.range ≤ J • d.range := by
  constructor
  · intro h
    constructor
    · intro v hv
      apply h
      rw [Submodule.mem_comap,LinearMap.mem_ker.mp hv]
      exact zero_mem _
    · intro w hw
      obtain ⟨hw1,v,rfl⟩ := Submodule.mem_inf.mp hw
      obtain ⟨b,hb,z,hz,rfl⟩ := Submodule.mem_sup.mp (h hw1)
      rw [map_add,LinearMap.mem_ker.mp (hB hb),zero_add,← Submodule.map_top d,
        ← Submodule.map_smul'']
      exact Submodule.mem_map_of_mem hz
  · rintro ⟨hk,hr⟩ v hv
    have hh : d v ∈ J • d.range :=
      hr (Submodule.mem_inf.mpr ⟨hv,LinearMap.mem_range_self d v⟩)
    rw [← Submodule.map_top d,← Submodule.map_smul''] at hh
    obtain ⟨z,hz,he⟩ := Submodule.mem_map.mp hh
    have hzv : v - z ∈ d.ker := by rw [LinearMap.mem_ker,map_sub,he,sub_self]
    have hz' : z ∈ B ⊔ J • (⊤ : Submodule R M) := Submodule.mem_sup_right hz
    simpa only [sub_add_cancel] using Submodule.add_mem _ (hk hzv) hz'

lemma separated [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M] (I : Ideal R) (hI : I ≠ ⊤) (K B : Submodule R M)
    (h : ∃ᶠ n : ℕ in atTop, K ≤ B ⊔ I ^ n • ⊤) : K ≤ B := by
  intro v hv
  have hall : B.mkQ v ∈ (⨅ i : ℕ, I ^ i • ⊤ : Submodule R (M ⧸ B)) := by
    refine (Submodule.mem_iInf _).mpr fun i => ?_
    obtain ⟨n,hin,hn⟩ := frequently_atTop.mp h i
    obtain ⟨b,hb,z,hz,he⟩ := Submodule.mem_sup.mp (hn hv)
    have h0 : B.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hb
    rw [← he,map_add,h0,zero_add]
    have hmap := Submodule.mem_map_of_mem (f := B.mkQ) hz
    rw [Submodule.map_smul'',Submodule.map_top] at hmap
    exact Submodule.smul_mono (Ideal.pow_le_pow_right hin) le_top hmap
  rw [I.iInf_pow_smul_eq_bot_of_isLocalRing hI,Submodule.mem_bot] at hall
  exact (Submodule.Quotient.mk_eq_zero B).mp hall

lemma stable_image (I : Ideal R) (D : Submodule R N) (h : saturated I D) :
    ∀ᶠ n : ℕ in atTop, I ^ n • ⊤ ⊓ D ≤ I ^ n • D := by
  obtain ⟨c,hc,q,hq⟩ := h
  refine eventually_atTop.mpr ⟨q+c,fun n hn => ?_⟩
  let r := n - (q+c)
  rw [hc n (by omega),show n-c = r+q by unfold r; omega,pow_add,Submodule.mul_smul]
  have hh : I ^ r • I ^ q • (I ^ c • ⊤ ⊓ D) ≤ I ^ r • I ^ (q+c) • D :=
    Submodule.smul_mono le_rfl hq
  rw [← Submodule.mul_smul (I ^ r) (I ^ (q+c)) D,← pow_add,show r+(q+c)=n by unfold r; omega] at hh
  exact hh

lemma image_saturation [IsNoetherianRing R] [Module.Finite R N] (I : Ideal R) (D : Submodule R N)
    (h : ∃ᶠ n : ℕ in atTop, I ^ n • ⊤ ⊓ D ≤ I ^ n • D) : saturated I D := by
  obtain ⟨c,hc⟩ := I.exists_pow_inf_eq_pow_smul D
  obtain ⟨n,hn,he⟩ := frequently_atTop.mp h c
  refine ⟨c,hc,n-c,?_⟩
  rw [Nat.sub_add_cancel hn,← hc n hn]
  exact he

lemma eventual_test [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M] [Module.Finite R N]
    (I : Ideal R) (hI : I ≠ ⊤)
    (d : M →ₗ[R] N) (B : Submodule R M) (hB : B ≤ d.ker) :
    ∀ᶠ n : ℕ in atTop, (Submodule.comap d (I ^ n • ⊤) ≤ B ⊔ I ^ n • ⊤ ↔
      d.ker ≤ B ∧ saturated I d.range) := by
  by_cases h : d.ker ≤ B ∧ saturated I d.range
  · filter_upwards [stable_image I d.range h.2] with n hn
    rw [image_test d B hB]
    exact iff_of_true ⟨h.1.trans le_sup_left,hn⟩ h
  · have hh : ¬∃ᶠ n : ℕ in atTop, Submodule.comap d (I ^ n • ⊤) ≤ B ⊔ I ^ n • ⊤ := by
      intro hf
      exact h ⟨separated I hI d.ker B (hf.mono fun n hn => ((image_test d B hB _).mp hn).1),
        image_saturation I d.range (hf.mono fun n hn => ((image_test d B hB _).mp hn).2)⟩
    filter_upwards [not_frequently.mp hh] with n hn
    exact iff_of_false hn h

lemma eventual_depth [IsNoetherianRing R] [IsLocalRing R] {m : ℕ} (x : Fin m → R) (I : Ideal R) (hI : I ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop, depthOfQuotient x (I ^ n) = firstFailure m (passes x I) := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Set.Iic m, vanishes x (I ^ n) i ↔ passes x I i := by
    rw [eventually_all_finite (Set.finite_Iic m)]
    intro i _
    apply eventual_test I hI (differential x i) (boundaries x i)
    cases i with
    | zero => exact bot_le
    | succ i => exact inf_le_right
  filter_upwards [h] with n hn
  unfold depthOfQuotient firstFailure
  congr 2
  ext i
  simp only [Set.mem_ofPred_eq]
  by_cases hi : i ≤ m
  · rw [hn i hi]
  · simp [hi]

end Lozio

theorem OMA.solution : type_of% @OMA.S_mo_118091.main := by
  intro R _ _ _ m x _ I
  by_cases hI : I = ⊤
  · subst I
    refine iff_of_true ?_ (Or.inl rfl)
    filter_upwards with n
    rw [Ideal.top_pow]
  rw [or_iff_right hI]
  constructor
  · intro h
    obtain ⟨n,hn,he⟩ := (h.and (Lozio.eventual_depth x I hI)).exists
    exact he.symm.trans hn
  · intro h
    filter_upwards [Lozio.eventual_depth x I hI] with n hn
    exact hn.trans h
