import OMAStatements.S_mo_428500
import Mathlib

open OMA.S_mo_428500 Matrix

namespace OMAAux428500

theorem pow_ne_one' {r : ℝ} (h1 : |r| < 1) {m : ℕ} (hm : m ≠ 0) : (r : ℂ) ^ m ≠ 1 := by
  intro h
  have h2 : r ^ m = 1 := by exact_mod_cast h
  have h3 : |r| ^ m = 1 := by rw [← abs_pow, h2, abs_one]
  have h4 : |r| ^ m < 1 := pow_lt_one₀ (abs_nonneg r) h1 hm
  linarith

theorem pow_inj' {r : ℝ} (h0 : 0 < |r|) (h1 : |r| < 1) :
    Function.Injective (fun k : ℕ => (r : ℂ) ^ (2 * k)) := by
  intro j k h
  simp only at h
  have h2 : (r ^ 2) ^ j = (r ^ 2) ^ k := by
    rw [← pow_mul, ← pow_mul]
    exact_mod_cast h
  have hr : r ≠ 0 := abs_pos.mp h0
  have hpos : 0 < r ^ 2 := by positivity
  have hlt : r ^ 2 < 1 := by
    have h5 := pow_lt_one₀ (abs_nonneg r) h1 (two_ne_zero)
    rwa [sq_abs] at h5
  exact pow_right_injective₀ hpos (ne_of_lt hlt) h2

theorem isUnit_a {r : ℝ} (h0 : 0 < |r|) (h1 : |r| < 1) {n : ℕ} (x : Rep (r : ℂ) n) :
    IsUnit x.a := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hav⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hBD : x.b * x.c * x.d = (r : ℂ) ^ 2 • (x.d * (x.b * x.c)) := by
    calc x.b * x.c * x.d = x.b * (x.c * x.d) := mul_assoc _ _ _
      _ = (r : ℂ) • (x.b * x.d * x.c) := by rw [x.cd, mul_smul_comm, mul_assoc]
      _ = (r : ℂ) ^ 2 • (x.d * (x.b * x.c)) := by
          rw [x.bd, smul_mul_assoc, smul_smul, mul_assoc, pow_two]
  have hBv : (x.b * x.c) *ᵥ v = v := by
    have h : (x.d * x.a) *ᵥ v = (1 - x.b * x.c) *ᵥ v := by rw [x.da]
    rw [← Matrix.mulVec_mulVec, hav, Matrix.mulVec_zero, Matrix.sub_mulVec,
      Matrix.one_mulVec] at h
    exact (sub_eq_zero.mp h.symm).symm
  have key : ∀ k : ℕ, (x.d ^ k) *ᵥ v ≠ 0 ∧
      (x.b * x.c) *ᵥ ((x.d ^ k) *ᵥ v) = ((r : ℂ) ^ (2 * k)) • ((x.d ^ k) *ᵥ v) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.one_mulVec, Nat.mul_zero, one_smul]
      exact ⟨hv, hBv⟩
    | succ k ih =>
      have hw : (x.d ^ (k + 1)) *ᵥ v = x.d *ᵥ ((x.d ^ k) *ᵥ v) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hw]
      obtain ⟨hw0, hwe⟩ := ih
      generalize (x.d ^ k) *ᵥ v = w at hw0 hwe
      have heig : (x.b * x.c) *ᵥ (x.d *ᵥ w) = ((r : ℂ) ^ (2 * (k + 1))) • (x.d *ᵥ w) := by
        rw [Matrix.mulVec_mulVec, hBD, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hwe,
          Matrix.mulVec_smul, smul_smul]
        congr 1
        ring
      refine ⟨?_, heig⟩
      intro hzero
      have h : (x.a * x.d) *ᵥ w = (1 - (r : ℂ) ^ 2 • (x.b * x.c)) *ᵥ w := by rw [x.ad]
      rw [← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero, Matrix.sub_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec, hwe, smul_smul] at h
      have h' : (1 - (r : ℂ) ^ (2 * k + 2)) • w = 0 := by
        have e : (r : ℂ) ^ (2 * k + 2) = (r : ℂ) ^ 2 * (r : ℂ) ^ (2 * k) := by ring
        rw [sub_smul, one_smul, e]
        exact h.symm
      rcases smul_eq_zero.mp h' with h'' | h''
      · exact pow_ne_one' h1 (by omega) (sub_eq_zero.mp h'').symm
      · exact hw0 h''
  have hfin := Module.End.finite_hasEigenvalue (Matrix.toLin' (x.b * x.c))
  refine Set.infinite_of_injective_forall_mem (pow_inj' h0 h1) (fun k => ?_) hfin
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact (key k).2),
      (key k).1⟩

section
variable {q : ℂ} {n : ℕ} {A Ai b c : Mat n}

theorem swap_inv (hAAi : A * Ai = 1) (hAiA : Ai * A = 1) (h : A * b = q • (b * A)) :
    b * Ai = q • (Ai * b) := by
  calc b * Ai = Ai * (A * b) * Ai := by rw [← mul_assoc, hAiA, one_mul]
    _ = Ai * (q • (b * A)) * Ai := by rw [h]
    _ = q • (Ai * b * (A * Ai)) := by simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = q • (Ai * b) := by rw [hAAi, mul_one]

theorem rel_bd (hAAi : A * Ai = 1) (hAiA : Ai * A = 1) (hbc : b * c = c * b)
    (hab : A * b = q • (b * A)) :
    b * ((1 - b * c) * Ai) = q • ((1 - b * c) * Ai * b) := by
  have h := swap_inv hAAi hAiA hab
  have hcomm : b * (1 - b * c) = (1 - b * c) * b := by
    rw [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hbc]
  calc b * ((1 - b * c) * Ai) = (1 - b * c) * (b * Ai) := by
        rw [← mul_assoc, hcomm, mul_assoc]
    _ = q • ((1 - b * c) * Ai * b) := by rw [h, mul_smul_comm, mul_assoc]

theorem rel_cd (hAAi : A * Ai = 1) (hAiA : Ai * A = 1) (hbc : b * c = c * b)
    (hac : A * c = q • (c * A)) :
    c * ((1 - b * c) * Ai) = q • ((1 - b * c) * Ai * c) := by
  have h := swap_inv hAAi hAiA hac
  have hcomm : c * (1 - b * c) = (1 - b * c) * c := by
    rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, ← hbc]
  calc c * ((1 - b * c) * Ai) = (1 - b * c) * (c * Ai) := by
        rw [← mul_assoc, hcomm, mul_assoc]
    _ = q • ((1 - b * c) * Ai * c) := by rw [h, mul_smul_comm, mul_assoc]

theorem rel_da (hAiA : Ai * A = 1) : (1 - b * c) * Ai * A = 1 - b * c := by
  rw [mul_assoc, hAiA, mul_one]

theorem rel_ad (hAAi : A * Ai = 1) (hab : A * b = q • (b * A)) (hac : A * c = q • (c * A)) :
    A * ((1 - b * c) * Ai) = 1 - q ^ 2 • (b * c) := by
  have h1 : A * (b * c) = q ^ 2 • (b * c * A) := by
    calc A * (b * c) = q • (b * (A * c)) := by rw [← mul_assoc, hab, smul_mul_assoc, mul_assoc]
      _ = q ^ 2 • (b * c * A) := by rw [hac, mul_smul_comm, smul_smul, mul_assoc, pow_two]
  calc A * ((1 - b * c) * Ai) = (A - A * (b * c)) * Ai := by rw [← mul_assoc, mul_sub, mul_one]
    _ = A * Ai - q ^ 2 • (b * c * (A * Ai)) := by
        rw [h1, sub_mul, smul_mul_assoc, mul_assoc (b * c)]
    _ = 1 - q ^ 2 • (b * c) := by rw [hAAi, mul_one]

end

noncomputable def toData {q : ℂ} {n : ℕ} (x : Rep q n) (h : IsUnit x.a) : Data q n where
  a := h.unit
  b := x.b
  c := x.c
  bc := x.bc
  ab := by rw [IsUnit.unit_spec]; exact x.ab
  ac := by rw [IsUnit.unit_spec]; exact x.ac

def toRep {q : ℂ} {n : ℕ} (y : Data q n) : Rep q n where
  a := y.a
  d := (1 - y.b * y.c) * ((y.a⁻¹ : (Mat n)ˣ) : Mat n)
  b := y.b
  c := y.c
  bc := y.bc
  ab := y.ab
  ac := y.ac
  bd := rel_bd (Units.mul_inv _) (Units.inv_mul _) y.bc y.ab
  cd := rel_cd (Units.mul_inv _) (Units.inv_mul _) y.bc y.ac
  da := rel_da (Units.inv_mul _)
  ad := rel_ad (Units.mul_inv _) y.ab y.ac

theorem Rep_ext {q : ℂ} {n : ℕ} (x y : Rep q n) (ha : x.a = y.a) (hd : x.d = y.d)
    (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  simp only at ha hd hb hc
  subst ha hd hb hc
  rfl

theorem Data_ext {q : ℂ} {n : ℕ} (x y : Data q n) (ha : (x.a : Mat n) = y.a)
    (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  simp only at ha hb hc
  have ha' := Units.ext ha
  subst ha' hb hc
  rfl

noncomputable def equiv {q : ℂ} {n : ℕ} (hu : ∀ x : Rep q n, IsUnit x.a) :
    Rep q n ≃ Data q n where
  toFun x := toData x (hu x)
  invFun y := toRep y
  left_inv x := by
    apply Rep_ext
    · exact IsUnit.unit_spec (hu x)
    · show (1 - x.b * x.c) * (((hu x).unit⁻¹ : (Mat n)ˣ) : Mat n) = x.d
      rw [← x.da, mul_assoc, (hu x).mul_val_inv, mul_one]
    · rfl
    · rfl
  right_inv y := by
    apply Data_ext
    · exact IsUnit.unit_spec (hu (toRep y))
    · rfl
    · rfl

end OMAAux428500

open OMAAux428500

theorem OMA.solution : type_of% @OMA.S_mo_428500.main := by
  intro r h0 h1 n q
  have hu : ∀ x : Rep q n, IsUnit x.a := fun x => isUnit_a h0 h1 x
  refine ⟨equiv hu, ?_, ?_⟩
  · intro x
    exact ⟨IsUnit.unit_spec _, rfl, rfl⟩
  · intro x y
    have ex : ((equiv hu x).a : Mat n) = x.a := IsUnit.unit_spec _
    have ey : ((equiv hu y).a : Mat n) = y.a := IsUnit.unit_spec _
    constructor
    · rintro ⟨s, ha, hd, hb, hc⟩
      exact ⟨s, by rw [ex, ey]; exact ha, hb, hc⟩
    · rintro ⟨s, ha, hb, hc⟩
      rw [ex, ey] at ha
      have hb' : (s : Mat n) * x.b = y.b * s := hb
      have hc' : (s : Mat n) * x.c = y.c * s := hc
      refine ⟨s, ha, ?_, hb', hc'⟩
      have key : (s : Mat n) * x.d * x.a = y.d * s * x.a := by
        calc (s : Mat n) * x.d * x.a = s - (s * x.b) * x.c := by
              rw [mul_assoc, x.da, mul_sub, mul_one, mul_assoc]
          _ = s - y.b * (y.c * s) := by rw [hb', mul_assoc, hc']
          _ = y.d * (y.a * s) := by rw [← mul_assoc y.d, y.da, sub_mul, one_mul, mul_assoc]
          _ = y.d * s * x.a := by rw [← ha, mul_assoc]
      exact (hu x).mul_left_inj.mp key
