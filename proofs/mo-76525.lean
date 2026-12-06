import OMAStatements.S_mo_76525
import Mathlib

/-!
# Proof of MathOverflow 76525 (Jacobson radical of a finite group algebra over F_p)

For a finite group `G` and prime `p`, let `regMat p a : Matrix G G (ZMod p)` be the regular
representation matrix `regMat p a g h = a.coeff (g * h⁻¹)`. We show `regMat p 1 = 1`,
`regMat p (a * b) = regMat p a * regMat p b`, and `regMat p` is injective
(`regMat p a g 1 = a.coeff g`). Consequently, `IsUnit z` iff `(regMat p z).det ≠ 0`. Proving
directly that `x ∈ Ring.jacobson R ↔ ∀ y, IsUnit (y * x + 1)` via maximal left ideals of the
finite ring `R = MonoidAlgebra (ZMod p) G` completes the proof.
-/

namespace OMA.P_mo_76525

open OMA.S_mo_76525

private noncomputable def regMat (p : ℕ) {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a : MonoidAlgebra (ZMod p) G) : Matrix G G (ZMod p) :=
  Matrix.of fun g h : G => a.coeff (g * h⁻¹)

private lemma coeff_finset_sum {p : ℕ} {G ι : Type} [Group G] (s : Finset ι)
    (f : ι → MonoidAlgebra (ZMod p) G) (u : G) :
    (∑ i ∈ s, f i).coeff u = ∑ i ∈ s, (f i).coeff u := by
  simp

private lemma monoidAlgebra_eq_sum (p : ℕ) {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a : MonoidAlgebra (ZMod p) G) :
    a = ∑ x : G, MonoidAlgebra.single x (a.coeff x) := by
  ext u
  rw [coeff_finset_sum]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single u]
  · simp
  · intro x _ hx; rw [if_neg hx]
  · intro h; exact absurd (Finset.mem_univ u) h

private lemma regMat_one (p : ℕ) {G : Type} [Group G] [Fintype G] [DecidableEq G] :
    regMat p (1 : MonoidAlgebra (ZMod p) G) = 1 := by
  ext g h
  simp only [regMat, Matrix.of_apply, Matrix.one_apply, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single]
  by_cases hgh : g = h
  · subst hgh; simp
  · have hne : (1 : G) ≠ g * h⁻¹ := fun h1 => hgh (mul_inv_eq_one.mp h1.symm)
    simp [hgh, hne]

private lemma regMat_mul (p : ℕ) {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a b : MonoidAlgebra (ZMod p) G) :
    regMat p (a * b) = regMat p a * regMat p b := by
  ext g k
  simp only [regMat, Matrix.of_apply, Matrix.mul_apply]
  have ha := monoidAlgebra_eq_sum p a
  have hb := monoidAlgebra_eq_sum p b
  have hab : a * b = ∑ x : G, ∑ y : G, MonoidAlgebra.single (x * y) (a.coeff x * b.coeff y) := by
    calc a * b
        = (∑ x : G, MonoidAlgebra.single x (a.coeff x)) *
          (∑ y : G, MonoidAlgebra.single y (b.coeff y)) := by rw [← ha, ← hb]
      _ = ∑ x : G, MonoidAlgebra.single x (a.coeff x) *
          (∑ y : G, MonoidAlgebra.single y (b.coeff y)) := Finset.sum_mul _ _ _
      _ = ∑ x : G, ∑ y : G, MonoidAlgebra.single x (a.coeff x) *
          MonoidAlgebra.single y (b.coeff y) := by simp_rw [Finset.mul_sum]
      _ = ∑ x : G, ∑ y : G, MonoidAlgebra.single (x * y) (a.coeff x * b.coeff y) := by
          simp_rw [MonoidAlgebra.single_mul_single]
  rw [hab, coeff_finset_sum]
  simp_rw [coeff_finset_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hinner : ∀ x : G,
      (∑ y : G, if x * y = g * k⁻¹ then a.coeff x * b.coeff y else 0) =
      a.coeff x * b.coeff (x⁻¹ * (g * k⁻¹)) := by
    intro x
    rw [Finset.sum_eq_single (x⁻¹ * (g * k⁻¹))]
    · simp
    · intro y _ hy
      have hne : x * y ≠ g * k⁻¹ := fun h => hy (by
        have := congrArg (x⁻¹ * ·) h
        simpa [mul_assoc] using this)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  let e : G ≃ G :=
    { toFun := fun h => g * h⁻¹
      invFun := fun x => x⁻¹ * g
      left_inv := fun h => by simp
      right_inv := fun x => by simp }
  refine (Fintype.sum_equiv e _ _ fun h => ?_).symm
  simp only [e, Equiv.coe_fn_mk, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

private lemma regMat_inj (p : ℕ) {G : Type} [Group G] [Fintype G] [DecidableEq G] :
    Function.Injective (regMat p (G := G)) := by
  intro a b hab
  ext g
  have h1 := congrFun (congrFun hab g) 1
  simpa [regMat] using h1

private lemma isUnit_iff_det_ne_zero (p : ℕ) [Fact p.Prime] {G : Type}
    [Group G] [Fintype G] [DecidableEq G] (z : MonoidAlgebra (ZMod p) G) :
    IsUnit z ↔ (regMat p z).det ≠ 0 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have hmul : (regMat p u).det * (regMat p v).det = 1 := by
      rw [← Matrix.det_mul, ← regMat_mul, huv, regMat_one, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hmul
  · intro hdet
    have hunitM : IsUnit (regMat p z) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
    rcases hunitM with ⟨U, hU⟩
    let B : Matrix G G (ZMod p) := ((U⁻¹ : (Matrix G G (ZMod p))ˣ) : Matrix G G (ZMod p))
    have hMB : regMat p z * B = 1 := by rw [← hU]; exact U.mul_inv
    let w : MonoidAlgebra (ZMod p) G := ∑ h : G, MonoidAlgebra.single h (B h 1)
    have hzw : z * w = 1 := by
      ext g
      have hcoeff : ∀ a : MonoidAlgebra (ZMod p) G, a.coeff g = regMat p a g 1 := fun a => by
        simp [regMat]
      rw [hcoeff (z * w), hcoeff 1, regMat_mul, regMat_one]
      have hwk : ∀ h : G, regMat p w h 1 = B h 1 := fun h => by
        simp only [regMat, Matrix.of_apply, mul_one, inv_one, w]
        rw [coeff_finset_sum]
        simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        rw [Finset.sum_eq_single h]
        · simp
        · intro x _ hx; rw [if_neg hx]
        · intro hmem; exact absurd (Finset.mem_univ h) hmem
      calc (regMat p z * regMat p w) g 1
          = ∑ h : G, regMat p z g h * regMat p w h 1 := Matrix.mul_apply
        _ = ∑ h : G, regMat p z g h * B h 1 := by simp_rw [hwk]
        _ = (regMat p z * B) g 1 := Matrix.mul_apply.symm
        _ = (1 : Matrix G G (ZMod p)) g 1 := by rw [hMB]
    have : Finite (MonoidAlgebra (ZMod p) G) := Finite.of_injective _ (regMat_inj p)
    have hsurj : Function.Surjective (fun u : MonoidAlgebra (ZMod p) G => z * u) :=
      fun a => ⟨w * a, by dsimp; rw [← mul_assoc, hzw, one_mul]⟩
    have hinj : Function.Injective (fun u : MonoidAlgebra (ZMod p) G => z * u) :=
      Finite.injective_iff_surjective.mpr hsurj
    have hwz : w * z = 1 := hinj (by dsimp; rw [← mul_assoc, hzw, one_mul, mul_one])
    exact ⟨⟨z, w, hzw, hwz⟩, rfl⟩

private lemma mem_jacobson_iff_isUnit (p : ℕ) [Fact p.Prime] {G : Type}
    [Group G] [Fintype G] [DecidableEq G] (x : MonoidAlgebra (ZMod p) G) :
    x ∈ Ring.jacobson (MonoidAlgebra (ZMod p) G) ↔
      ∀ y : MonoidAlgebra (ZMod p) G, IsUnit (y * x + 1) := by
  let R := MonoidAlgebra (ZMod p) G
  have : Finite R := Finite.of_injective _ (regMat_inj p)
  change x ∈ Module.jacobson R R ↔ ∀ y : R, IsUnit (y * x + 1)
  unfold Module.jacobson
  rw [Submodule.mem_sInf]
  constructor
  · intro hx y
    by_contra hnu
    let a : R := y * x + 1
    let I : Ideal R := Submodule.span R ({a} : Set R)
    have hne_top : I ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
      rw [Submodule.mem_span_singleton] at h1
      rcases h1 with ⟨z, hz⟩
      have hza : z * a = 1 := by simpa [smul_eq_mul] using hz
      have hinj : Function.Injective (fun u : R => a * u) := fun u₁ u₂ hu => by
        have := congrArg (z * ·) hu
        simpa [← mul_assoc, hza] using this
      have hsurj : Function.Surjective (fun u : R => a * u) :=
        Finite.injective_iff_surjective.mp hinj
      rcases hsurj 1 with ⟨w, haw⟩
      dsimp at haw
      have hzw : z = w := by
        calc z = z * (a * w) := by rw [haw, mul_one]
          _ = (z * a) * w := (mul_assoc z a w).symm
          _ = w := by rw [hza, one_mul]
      subst hzw
      exact hnu ⟨⟨a, z, haw, hza⟩, rfl⟩
    obtain ⟨M, hMmax, hIM⟩ := Ideal.exists_le_maximal I hne_top
    have hMcoat : IsCoatom (M : Submodule R R) := hMmax.out
    have hxM : x ∈ M := hx M hMcoat
    have haM : a ∈ M := hIM (Submodule.subset_span (Set.mem_singleton a))
    have hyxM : y * x ∈ M := M.smul_mem y hxM
    have h1M : (1 : R) ∈ M := by
      have hsub := M.sub_mem haM hyxM
      simpa [a] using hsub
    have hMtop : M = ⊤ := top_unique fun b _ => by
      simpa [smul_eq_mul] using M.smul_mem b h1M
    exact hMmax.ne_top hMtop
  · intro hunit M hMcoat
    by_contra hxM
    let S : Submodule R R := M ⊔ Submodule.span R ({x} : Set R)
    have hlt : M < S := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro hEq
      have hxS : x ∈ S := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
      exact hxM (hEq ▸ hxS)
    have hStop : S = ⊤ := hMcoat.2 S hlt
    have h1S : (1 : R) ∈ S := hStop ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp h1S with ⟨m, hmM, s, hs, hms⟩
    rcases Submodule.mem_span_singleton.mp hs with ⟨r, hr⟩
    have hmr : m + r * x = 1 := by simpa [← hr, smul_eq_mul] using hms
    have hmeq : m = (-r) * x + 1 := by
      calc m = m + 0 := (add_zero m).symm
        _ = m + (r + -r) * x := by rw [add_neg_cancel, zero_mul]
        _ = (m + r * x) + (-r) * x := by rw [add_mul, add_assoc]
        _ = 1 + (-r) * x := by rw [hmr]
        _ = (-r) * x + 1 := add_comm _ _
    rcases hunit (-r) with ⟨u, hu⟩
    have huM : (u : R) ∈ M := by simpa [hu, hmeq] using hmM
    have h1M : (1 : R) ∈ M := by
      have hinv := M.smul_mem ((u⁻¹ : Rˣ) : R) huM
      simpa [smul_eq_mul, ← Units.val_mul] using hinv
    have hMtop : M = ⊤ := top_unique fun b _ => by
      simpa [smul_eq_mul] using M.smul_mem b h1M
    exact hMcoat.1 hMtop

theorem proof_main : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Fintype G] [DecidableEq G]
      (x : MonoidAlgebra (ZMod p) G),
    x ∈ Ring.jacobson (MonoidAlgebra (ZMod p) G) ↔
      ∀ y : MonoidAlgebra (ZMod p) G,
        (Matrix.of fun g h : G => (y * x + 1).coeff (g * h⁻¹)).det ≠ 0 := by
  intro p _ G _ _ _ x
  rw [mem_jacobson_iff_isUnit]
  constructor
  · intro hx y
    exact (isUnit_iff_det_ne_zero p (y * x + 1)).mp (hx y)
  · intro hdet y
    exact (isUnit_iff_det_ne_zero p (y * x + 1)).mpr (hdet y)

end OMA.P_mo_76525

theorem OMA.solution : type_of% @OMA.S_mo_76525.main := @OMA.P_mo_76525.proof_main
