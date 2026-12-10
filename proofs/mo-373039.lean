import OMAStatements.S_mo_373039

open OMA.S_mo_373039

open scoped Pointwise

namespace OMA373039

abbrev R := ℤ√(-5)
instance : IsDomain R :=
  have : NoZeroDivisors R := ⟨fun {x y} h => by
    have h1 : (x * y).norm = 0 := by rw [h]; exact Zsqrtd.norm_zero
    rw [Zsqrtd.norm_mul] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl ((Zsqrtd.norm_eq_zero_iff (by norm_num) x).mp h2)
    · exact Or.inr ((Zsqrtd.norm_eq_zero_iff (by norm_num) y).mp h2)⟩
  NoZeroDivisors.to_isDomain R

abbrev A := FractionRing R

def w : R := ⟨1, 1⟩
def wb : R := ⟨1, -1⟩

lemma w_wb : w * wb = 6 := by
  ext <;> simp [w, wb]

lemma t_inj : Function.Injective (algebraMap R A) := IsFractionRing.injective R A

lemma t2_ne : (algebraMap R A 2) ≠ 0 := by
  intro h
  have := t_inj (h.trans (map_zero _).symm)
  exact absurd this (by decide)

def Ia : Submodule R A := Submodule.span R {algebraMap R A 2, algebraMap R A w}
def Ja : Submodule R A :=
  Submodule.span R {1, algebraMap R A wb * (algebraMap R A 2)⁻¹}

lemma IJ : Ia * Ja = 1 := by
  have h2 := t2_ne
  have hmul : algebraMap R A w * (algebraMap R A wb * (algebraMap R A 2)⁻¹)
      = algebraMap R A 3 := by
    have : algebraMap R A w * algebraMap R A wb = algebraMap R A 3 * algebraMap R A 2 := by
      rw [← map_mul, ← map_mul, w_wb]
      congr 1
    field_simp
    exact this
  have hmul2 : algebraMap R A 2 * (algebraMap R A wb * (algebraMap R A 2)⁻¹)
      = algebraMap R A wb := by
    field_simp
  rw [Ia, Ja, Submodule.span_mul_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [SetLike.mem_coe, Submodule.one_eq_range]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨2, by simp⟩
    · exact ⟨wb, hmul2.symm⟩
    · exact ⟨w, by simp⟩
    · exact ⟨3, hmul.symm⟩
  · intro x hx
    rw [Submodule.one_eq_range] at hx
    obtain ⟨y, rfl⟩ := hx
    have h3 : algebraMap R A 3 ∈ Submodule.span R
        (({algebraMap R A 2, algebraMap R A w} : Set A) * ({1, algebraMap R A wb * (algebraMap R A 2)⁻¹} : Set A)
          : Set A) := by
      rw [← hmul]
      exact Submodule.subset_span ⟨_, by simp, _, by simp, rfl⟩
    have h2' : algebraMap R A 2 ∈ Submodule.span R
        (({algebraMap R A 2, algebraMap R A w} : Set A) * ({1, algebraMap R A wb * (algebraMap R A 2)⁻¹} : Set A)
          : Set A) :=
      Submodule.subset_span ⟨algebraMap R A 2, by simp, 1, by simp, by simp⟩
    have h1 : (1 : A) ∈ Submodule.span R
        (({algebraMap R A 2, algebraMap R A w} : Set A) * ({1, algebraMap R A wb * (algebraMap R A 2)⁻¹} : Set A)
          : Set A) := by
      have : (1 : A) = algebraMap R A 3 - algebraMap R A 2 := by
        rw [← map_sub]
        rw [show (3 : R) - 2 = 1 by decide, map_one]
      have h := Submodule.sub_mem _ h3 h2'
      rw [← this] at h
      exact h
    have := Submodule.smul_mem _ y h1
    simpa [Algebra.algebraMap_eq_smul_one] using this

noncomputable def uI : (Submodule R A)ˣ := Units.mkOfMulEqOne Ia Ja IJ

instance : Module.Invertible R Ia := inferInstanceAs (Module.Invertible R (uI : Submodule R A))

lemma Ia_mem_t {x : A} (hx : x ∈ Ia) : ∃ g : R, algebraMap R A g = x ∧ (g.re + g.im) % 2 = 0 := by
  obtain ⟨c, d, h⟩ := Submodule.mem_span_pair.mp hx
  refine ⟨2 * c + w * d, ?_, ?_⟩
  · rw [← h]
    simp [Algebra.smul_def, w]
    ring
  · simp [w]
    omega

lemma t_mem_Ia (g : R) (c d : R) (h : g = 2 * c + w * d) : algebraMap R A g ∈ Ia := by
  rw [h, map_add, map_mul, map_mul]
  exact Submodule.add_mem _
    (by
      have : algebraMap R A c * algebraMap R A 2 = c • algebraMap R A 2 := by
        rw [Algebra.smul_def, mul_comm]
      rw [mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (by
      rw [mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

lemma not_free : ¬ Nonempty (Ia ≃ₗ[R] R) := by
  rintro ⟨e⟩
  set g : Ia := e.symm 1 with hg
  have hall : ∀ x : Ia, x = e x • g := by
    intro x
    have := e.symm.map_smul (e x) 1
    rw [smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply] at this
    exact this
  obtain ⟨g0, hg0, hpar⟩ := Ia_mem_t g.2
  have h2mem : algebraMap R A 2 ∈ Ia := Submodule.subset_span (by simp)
  have hwmem : algebraMap R A w ∈ Ia := Submodule.subset_span (by simp)
  have key : ∀ (z : R), algebraMap R A z ∈ Ia → ∃ r : R, z = r * g0 := by
    intro z hz
    have := congrArg Subtype.val (hall ⟨_, hz⟩)
    refine ⟨e ⟨_, hz⟩, t_inj ?_⟩
    rw [map_mul, hg0]
    simpa [Algebra.smul_def] using this
  obtain ⟨r2, hr2⟩ := key 2 h2mem
  obtain ⟨rw, hrw⟩ := key w hwmem
  have n2 := congrArg Zsqrtd.norm hr2
  have nw := congrArg Zsqrtd.norm hrw
  rw [Zsqrtd.norm_mul] at n2 nw
  have n2' : (4 : ℤ) = r2.norm * g0.norm := by
    rw [← n2]; simp [Zsqrtd.norm]
  have nw' : (6 : ℤ) = rw.norm * g0.norm := by
    rw [← nw]; simp [Zsqrtd.norm, w]
  have hd : g0.norm ∣ 2 := by
    have h1 : g0.norm ∣ 4 := ⟨r2.norm, by rw [n2']; ring⟩
    have h2 : g0.norm ∣ 6 := ⟨rw.norm, by rw [nw']; ring⟩
    have := dvd_sub h2 h1
    simpa using this
  have hg0ne : g0 ≠ 0 := by
    rintro rfl
    simp at hr2
  have hpos : 0 < g0.norm := by
    rcases lt_or_eq_of_le (Zsqrtd.norm_nonneg (by norm_num : (-5 : ℤ) ≤ 0) g0) with h | h
    · exact h
    · exact absurd ((Zsqrtd.norm_eq_zero_iff (by norm_num) g0).mp h.symm) hg0ne
  have hle : g0.norm ≤ 2 := Int.le_of_dvd (by norm_num) hd
  have hnorm : g0.norm = g0.re * g0.re + 5 * (g0.im * g0.im) := by
    simp [Zsqrtd.norm]; ring
  have him : g0.im = 0 := by nlinarith
  have hre : g0.re * g0.re ≤ 2 := by nlinarith
  have hre' : -1 ≤ g0.re ∧ g0.re ≤ 1 := by constructor <;> nlinarith
  have : g0.re = 0 := by omega
  apply hg0ne
  ext <;> simp [this, him]

def lin0 (m : ℕ) : (Fin (m + 2) → R) →ₗ[R] R where
  toFun x := 2 * x 0 + w * x 1
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma lin0_mem (m : ℕ) (x : Fin (m + 2) → R) : algebraMap R A (lin0 m x) ∈ Ia :=
  t_mem_Ia _ (x 0) (x 1) (by simp [lin0])

noncomputable def psi (m : ℕ) : (Fin (m + 2) → R) →ₗ[R] Ia :=
  LinearMap.codRestrict Ia ((Algebra.linearMap R A) ∘ₗ lin0 m) (lin0_mem m)

lemma psi_surj (m : ℕ) : Function.Surjective (psi m) := by
  rintro ⟨y, hy⟩
  obtain ⟨c, d, h⟩ := Submodule.mem_span_pair.mp hy
  refine ⟨fun i => if i = 0 then c else if i = 1 then d else 0, ?_⟩
  apply Subtype.ext
  simp only [psi, LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
    Algebra.linearMap_apply, lin0, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← h]
  simp [Algebra.smul_def, mul_comm]

noncomputable def eQ (m : ℕ) : ((Fin (m + 2) → R) ⧸ LinearMap.ker (psi m)) ≃ₗ[R] Ia :=
  LinearMap.quotKerEquivOfSurjective (psi m) (psi_surj m)

lemma main_proof : ∀ m : ℕ, ∃ K : Submodule (ℤ√(-5)) (Fin (m + 2) → ℤ√(-5)),
    Module.Invertible (ℤ√(-5)) ((Fin (m + 2) → ℤ√(-5)) ⧸ K) ∧
    ∀ a : Fin (m + 2) → ℤ√(-5), Ideal.span (Set.range a) = ⊤ →
      K ≠ LinearMap.ker (Fintype.linearCombination (ℤ√(-5)) a) := by
  intro m
  refine ⟨LinearMap.ker (psi m), Module.Invertible.congr (eQ m).symm, ?_⟩
  intro a ha hK
  have hsurj : Function.Surjective (Fintype.linearCombination R a) := by
    intro r
    have : r ∈ Ideal.span (Set.range a) := by rw [ha]; trivial
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp this
    exact ⟨c, by simp [Fintype.linearCombination_apply, smul_eq_mul, ← hc, mul_comm]⟩
  let e2 : ((Fin (m + 2) → R) ⧸ LinearMap.ker (psi m)) ≃ₗ[R] R :=
    (Submodule.quotEquivOfEq _ _ hK).trans
      (LinearMap.quotKerEquivOfSurjective (Fintype.linearCombination R a) hsurj)
  exact not_free ⟨(eQ m).symm.trans e2⟩

end OMA373039

theorem OMA.solution : type_of% @OMA.S_mo_373039.main := OMA373039.main_proof
