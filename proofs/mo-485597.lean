import OMAStatements.S_mo_485597

noncomputable section
open scoped BigOperators

namespace D8C4

open OMA.S_mo_485597
def gen (i : ℕ) : G := Multiplicative.ofAdd (i : ZMod 4)

@[simp] theorem gen_eq (i j : ℕ) : gen i = gen j ↔ i % 4 = j % 4 := by
  change (i : ZMod 4) = (j : ZMod 4) ↔ _
  exact ZMod.natCast_eq_natCast_iff' i j 4

@[simp] theorem gen_mul (i j : ℕ) : gen i * gen j = gen ((i + j) % 4) := by
  change Multiplicative.ofAdd ((i : ZMod 4) + (j : ZMod 4)) =
    Multiplicative.ofAdd (((i + j) % 4 : ℕ) : ZMod 4)
  apply congrArg Multiplicative.ofAdd
  rw [← Nat.cast_add, ZMod.natCast_mod]

private def all_four : ∀ x : G,
    x = gen 0 ∨ x = gen 1 ∨ x = gen 2 ∨ x = gen 3 := by decide

theorem primitive_of_corner {A K : Type} [Ring A] [Ring K] [NoZeroDivisors K]
    (e : A) (he : e * e = e) (hne : e ≠ 0) (φ : A →+* K)
    (hk : ∀ a, a * e = a → φ a = 0 → a = 0) : IsPrimitiveIdempotent e := by
  refine ⟨he, hne, ?_⟩
  intro a b ha hb hab hba hs
  change a * a = a at ha
  change b * b = b at hb
  have hae : a * e = a := by rw [← hs, mul_add, ha, hab, add_zero]
  have hbe : b * e = b := by rw [← hs, mul_add, hba, hb, zero_add]
  have hz : φ a * φ b = 0 := by rw [← map_mul, hab, map_zero]
  exact (mul_eq_zero.mp hz).elim (fun h => Or.inl (hk a hae h)) (fun h => Or.inr (hk b hbe h))

def chi : G →* ℂ where
  toFun g := Complex.I ^ (Multiplicative.toAdd g).val
  map_one' := by norm_num
  map_mul' := by
    intro x y
    rcases all_four x with rfl | rfl | rfl | rfl <;>
      rcases all_four y with rfl | rfl | rfl | rfl <;>
      norm_num [gen, ZMod.val_natCast, ZMod.val_ofNat, ZMod.val_one_eq_one_mod, Complex.I_sq, pow_succ]

@[simp] theorem chi_gen (i : ℕ) : chi (gen i) = Complex.I ^ (i % 4) := by
  simp [chi, gen, ZMod.val_natCast]

def phi : MonoidAlgebra ℂ G →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ G chi
def incl : MonoidAlgebra ℝ G →+* MonoidAlgebra ℂ G :=
  MonoidAlgebra.mapRingHom G Complex.ofRealHom
def conjHom : MonoidAlgebra ℂ G →+* MonoidAlgebra ℂ G :=
  MonoidAlgebra.mapRingHom G (starRingEnd ℂ)

def e : MonoidAlgebra ℂ G :=
  MonoidAlgebra.single (gen 0) (1 / 4) +
    MonoidAlgebra.single (gen 1) (-Complex.I / 4) +
    MonoidAlgebra.single (gen 2) (-1 / 4) +
    MonoidAlgebra.single (gen 3) (Complex.I / 4)

def E : MonoidAlgebra ℝ G :=
  MonoidAlgebra.single (gen 0) (1 / 2) + MonoidAlgebra.single (gen 2) (-1 / 2)

set_option maxHeartbeats 1000000 in
theorem single_mul_e (g : G) (a : ℂ) :
    MonoidAlgebra.single g a * e = (a * chi g) • e := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro h
  rcases all_four g with rfl | rfl | rfl | rfl <;>
    rcases all_four h with rfl | rfl | rfl | rfl <;>
    apply Complex.ext <;>
    norm_num [e, chi_gen, gen_mul, gen_eq, Finsupp.single_apply, mul_add, add_mul,
      MonoidAlgebra.single_mul_single, smul_add, MonoidAlgebra.smul_single,
      Complex.mul_re, Complex.mul_im, Complex.I_sq, pow_succ] <;> ring

theorem phi_formula (a : MonoidAlgebra ℂ G) :
    phi a = ∑ g : G, a.coeff g * chi g := by
  rw [phi, MonoidAlgebra.lift_apply']
  simpa using a.coeff.sum_fintype (fun g r => r * chi g) (by intro g; simp)

theorem mul_e (a : MonoidAlgebra ℂ G) : a * e = phi a • e := by
  have ha : a = ∑ g : G, MonoidAlgebra.single g (a.coeff g) := by
    have h := a.coeff.sum_fintype MonoidAlgebra.single (by intro g; simp)
    rw [MonoidAlgebra.sum_coeff_single] at h
    exact h
  calc
    a * e = (∑ g : G, MonoidAlgebra.single g (a.coeff g)) * e := by rw [← ha]
    _ = ∑ g : G, MonoidAlgebra.single g (a.coeff g) * e := by rw [Finset.sum_mul]
    _ = ∑ g : G, (a.coeff g * chi g) • e := by simp_rw [single_mul_e]
    _ = (∑ g : G, a.coeff g * chi g) • e := by rw [Finset.sum_smul]
    _ = phi a • e := by rw [phi_formula]

theorem phi_e : phi e = 1 := by
  norm_num [e, phi, map_add, MonoidAlgebra.lift_single, chi, gen,
    smul_eq_mul, ZMod.val_natCast, ZMod.val_ofNat, ZMod.val_one_eq_one_mod, map_ofNat, map_natCast, Complex.I_sq, pow_succ] <;> ring_nf <;> norm_num [Complex.I_sq]

theorem phi_conj_e : phi (conjHom e) = 0 := by
  norm_num [e, phi, conjHom, map_add, MonoidAlgebra.map_single,
    MonoidAlgebra.lift_single, chi, gen, smul_eq_mul, ZMod.val_natCast, ZMod.val_ofNat, ZMod.val_one_eq_one_mod, map_ofNat, map_natCast, Complex.I_sq, pow_succ] <;> ring_nf <;> norm_num [Complex.I_sq]

theorem real_image : incl E = e + conjHom e := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  rcases all_four g with rfl | rfl | rfl | rfl <;>
    apply Complex.ext <;> norm_num [incl, E, e, conjHom, Finsupp.single_apply, gen_eq, map_ofNat, map_natCast]

theorem incl_injective : Function.Injective incl := by
  intro a b h
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  apply Complex.ofReal_injective
  have he := congrArg (fun x : MonoidAlgebra ℂ G => x.coeff g) h
  simpa [incl] using he

theorem conj_real (a : MonoidAlgebra ℝ G) : conjHom (incl a) = incl a := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  simp [conjHom, incl]

theorem whole : IsPrimitiveIdempotent e ∧
    ¬ IsIdempotentElem ((1 / 2 : ℂ) • (e + conjHom e)) ∧ IsPrimitiveIdempotent E := by
  have he : e * e = e := by rw [mul_e, phi_e, one_smul]
  have hne : e ≠ 0 := by
    intro h
    have := phi_e
    rw [h, map_zero] at this
    norm_num at this
  have horth : conjHom e * e = 0 := by rw [mul_e, phi_conj_e, zero_smul]
  have horth' : e * conjHom e = 0 := by rwa [mul_comm]
  have hbar : conjHom e * conjHom e = conjHom e := by rw [← map_mul, he]
  have hsum : (e + conjHom e) * (e + conjHom e) = e + conjHom e := by
    simp only [add_mul, mul_add, he, horth, horth', hbar, add_zero, zero_add]
  have hE : E * E = E := by
    apply incl_injective
    rw [map_mul, real_image, hsum]
  have hpE : phi (incl E) = 1 := by rw [real_image, map_add, phi_e, phi_conj_e, add_zero]
  have hEn : E ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hpE
    norm_num at hpE
  refine ⟨primitive_of_corner e he hne phi.toRingHom ?_, ?_,
    primitive_of_corner E hE hEn (phi.toRingHom.comp incl) ?_⟩
  · intro a hae ha
    change phi a = 0 at ha
    calc a = a * e := hae.symm
      _ = phi a • e := mul_e a
      _ = 0 := by rw [ha, zero_smul]
  · intro hi
    change ((1 / 2 : ℂ) • (e + conjHom e)) * ((1 / 2 : ℂ) • (e + conjHom e)) =
      (1 / 2 : ℂ) • (e + conjHom e) at hi
    have hhalf : phi ((1 / 2 : ℂ) • (e + conjHom e)) = 1 / 2 := by
      rw [map_smul, map_add, phi_e, phi_conj_e]
      simp
    have hh := congrArg phi hi
    rw [map_mul, hhalf] at hh
    norm_num at hh
  · intro a hae ha
    change phi (incl a) = 0 at ha
    have hz : incl a * e = 0 := by rw [mul_e, ha, zero_smul]
    have hb : incl a * conjHom e = 0 := by
      have h := congrArg conjHom hz
      simpa only [map_mul, conj_real, map_zero] using h
    have hzE : incl (a * E) = 0 := by rw [map_mul, real_image, mul_add, hz, hb, add_zero]
    have hzero : a * E = 0 := incl_injective (hzE.trans (map_zero incl).symm)
    exact hae.symm.trans hzero

end D8C4

theorem OMA.solution : type_of% @OMA.S_mo_485597.main := by
  obtain ⟨he, hh, hE⟩ := D8C4.whole
  exact ⟨D8C4.e, he, hh, D8C4.E, hE, D8C4.real_image⟩
