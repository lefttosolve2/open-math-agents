import OMAStatements.S_mo_376079
import Mathlib

namespace W376079
open OMA.S_mo_376079

variable {p : ℕ} [Fact p.Prime]

noncomputable def Z (u : ℚ_[p]ˣ) : G p :=
  Units.map (algebraMap ℚ_[p] (Matrix (Fin 2) (Fin 2) ℚ_[p])).toMonoidHom u

lemma Z_zpow (u : ℚ_[p]ˣ) (n : ℤ) : (Z u)^n = Z (u^n) := by
  unfold Z; rw [map_zpow]

lemma Z_central (u : ℚ_[p]ˣ) (g : G p) : Z u * g = g * Z u := by
  apply Units.ext
  simp only [Units.val_mul, Z, Units.coe_map]
  exact Algebra.commutes _ _

lemma Z_mem (u : ℚ_[p]ˣ) (h : Z u ∈ K p) : ‖(u : ℚ_[p])‖ ≤ 1 := by
  obtain ⟨A, hA⟩ := h
  have h1 := congrArg (fun g : G p => (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0) hA
  simp [Z, Matrix.algebraMap_matrix_apply] at h1
  rw [← h1]
  exact (A.1 0 0).2

noncomputable def u0 (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

lemma z_free (n : ℤ) (h : Z ((u0 p)^n) ∈ K p) : n = 0 := by
  have key : ∀ m : ℤ, Z ((u0 p)^m) ∈ K p → 0 ≤ m := by
    intro m hm
    have h1 := Z_mem _ hm
    rw [Units.val_zpow_eq_zpow_val] at h1
    simp only [u0, Units.val_mk0] at h1
    rw [Padic.norm_p_zpow] at h1
    by_contra hneg
    have h2 : (1:ℝ) < (p:ℝ)^(-m) :=
      one_lt_zpow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by omega)
    linarith
  have h1 := key n h
  have h2 := key (-n) (by rw [← Z_zpow, zpow_neg, Z_zpow]; exact inv_mem h)
  omega

lemma smul_fixed (n : ℤ) (y : Cosets p) (h : (Z (u0 p))^n • y = y) : n = 0 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, Z_zpow, Z_central, mul_inv_rev,
    inv_mul_cancel_right] at h
  exact z_free n (inv_mem_iff.1 h)

lemma tr_apply {k : Type*} [Field k] (g : G p) (v : Cosets p →₀ k) (y : Cosets p) :
    OMA.S_mo_376079.translate g v (g • y) = v y := by
  unfold OMA.S_mo_376079.translate
  rw [Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply (MulAction.injective g) v y

lemma tr_apply' {k : Type*} [Field k] (g : G p) (v : Cosets p →₀ k) (y : Cosets p) :
    OMA.S_mo_376079.translate g v y = v (g⁻¹ • y) := by
  have := tr_apply g v (g⁻¹ • y)
  rwa [smul_inv_smul] at this

lemma seq_lemma {k : Type*} [Field k] (a : ℤ → k) (hfin : {j | a j ≠ 0}.Finite)
    (hrec : ∀ j : ℤ, j ≠ 0 → a (j-1) = a j) : a (-1) = 0 ∧ a 0 = 0 := by
  constructor
  · by_contra h
    have h2 : ∀ n : ℕ, a (-(n:ℤ) - 1) = a (-1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := hrec (-(n:ℤ) - 1) (by omega)
        rw [← ih, ← this]; congr 1; push_cast; ring
    exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => -(n:ℤ) - 1)
      (s := {j | a j ≠ 0}) (fun x y hxy => by simpa using hxy)
      (fun n => by show a _ ≠ 0; rw [h2]; exact h) hfin
  · by_contra h
    have h2 : ∀ n : ℕ, a (n:ℤ) = a 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := hrec ((n:ℤ) + 1) (by omega)
        have e : ((n + 1 : ℕ) : ℤ) = (n:ℤ) + 1 := by push_cast; ring
        rw [← ih, e, ← this]; congr 1; ring
    exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n:ℤ))
      (s := {j | a j ≠ 0}) (fun x y hxy => by simpa using hxy)
      (fun n => by show a _ ≠ 0; rw [h2]; exact h) hfin

end W376079

open W376079 OMA.S_mo_376079

theorem OMA.solution : type_of% @OMA.S_mo_376079.main := by
  intro p _ k _ _
  rintro ⟨W, hst, hne, hmin⟩
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
    by_contra h
    exact hv0 (Finsupp.ext (fun y => by
      by_contra hy
      exact h ⟨y, hy⟩))
  have hinjz : ∀ y : Cosets p, Function.Injective (fun j : ℤ => (Z (u0 p))^j • y) := by
    intro y i j hij
    have h1 : (((Z (u0 p))^j)⁻¹ * (Z (u0 p))^i) • y = y := by
      rw [mul_smul]
      have : (Z (u0 p))^i • y = (Z (u0 p))^j • y := hij
      rw [this, inv_smul_smul]
    have h2 : ((Z (u0 p))^j)⁻¹ * (Z (u0 p))^i = (Z (u0 p))^(i - j) := by
      rw [← zpow_neg, ← zpow_add]; congr 1; ring
    rw [h2] at h1
    have := smul_fixed _ y h1
    omega
  have hA : {n : ℤ | v ((Z (u0 p))^n • x) ≠ 0}.Finite := by
    have := Set.Finite.preimage ((hinjz x).injOn) v.support.finite_toSet
    refine this.subset ?_
    intro n hn
    simpa [Finsupp.mem_support_iff] using hn
  obtain ⟨B, hB⟩ := (hA.image Int.natAbs).bddAbove
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = (B:ℤ) + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : G p, c = (Z (u0 p))^N := ⟨_, rfl⟩
  have hcj : ∀ j : ℤ, c^j = (Z (u0 p))^(N*j) := fun j => by rw [hc, ← zpow_mul]
  have hv : ∀ j : ℤ, j ≠ 0 → v (c^j • x) = 0 := by
    intro j hj
    by_contra h
    rw [hcj] at h
    have h6 := hB (Set.mem_image_of_mem Int.natAbs
      (show N*j ∈ {n : ℤ | v ((Z (u0 p))^n • x) ≠ 0} from h))
    have h3 : (N*j).natAbs = N.natAbs * j.natAbs := Int.natAbs_mul N j
    have h4 : 1 ≤ j.natAbs := Int.natAbs_pos.2 hj
    have h5 : N.natAbs = B + 1 := by rw [hN]; omega
    rw [h3, h5] at h6
    nlinarith
  have hcinj : Function.Injective (fun j : ℤ => c^j • x) := by
    intro i j hij
    simp only [hcj] at hij
    have h1 := hinjz x hij
    have hN0 : N ≠ 0 := by rw [hN]; omega
    exact mul_left_cancel₀ hN0 h1
  have hcc : ∀ g : G p, c * g = g * c := by
    intro g
    rw [hc, Z_zpow]
    exact Z_central _ g
  obtain ⟨D, hD⟩ : ∃ D : (Cosets p →₀ k) →ₗ[k] (Cosets p →₀ k),
      ∀ w y, D w y = w (c⁻¹ • y) - w y :=
    ⟨OMA.S_mo_376079.translate c - LinearMap.id, fun w y => by simp [tr_apply']⟩
  have hDU : stable (W.map D) := by
    rintro g _ ⟨w, hw, rfl⟩
    refine ⟨OMA.S_mo_376079.translate g w, hst g w hw, ?_⟩
    ext y
    have e1 : D (OMA.S_mo_376079.translate g w) y = w (g⁻¹ • c⁻¹ • y) - w (g⁻¹ • y) := by
      rw [hD, tr_apply', tr_apply']
    have e2 : OMA.S_mo_376079.translate g (D w) y = w (c⁻¹ • g⁻¹ • y) - w (g⁻¹ • y) := by
      rw [tr_apply', hD]
    rw [e1, e2, ← mul_smul, ← mul_smul, ← mul_inv_rev, ← mul_inv_rev, hcc]
  have hUW : W.map D ≤ W := by
    rintro _ ⟨w, hw, rfl⟩
    have e : D w = OMA.S_mo_376079.translate c w - w := by
      ext y; rw [hD, Finsupp.sub_apply, tr_apply']
    rw [e]
    exact W.sub_mem (hst c w hw) hw
  rcases hmin _ hDU hUW with h | h
  · have hDv : D v = 0 := by
      have h1 : D v ∈ W.map D := Submodule.mem_map_of_mem hvW
      rw [h] at h1
      exact (Submodule.mem_bot k).1 h1
    have h1 := hD v (c • x)
    rw [hDv, inv_smul_smul] at h1
    have h2 := hv 1 one_ne_zero
    rw [zpow_one] at h2
    rw [h2] at h1
    simp at h1
    exact hx h1.symm
  · have hvU : v ∈ W.map D := by rw [h]; exact hvW
    obtain ⟨w, hw, hwv⟩ := hvU
    have hfin : {j : ℤ | w (c^j • x) ≠ 0}.Finite := by
      have := Set.Finite.preimage (hcinj.injOn) w.support.finite_toSet
      refine this.subset ?_
      intro n hn
      simpa [Finsupp.mem_support_iff] using hn
    have hrec : ∀ j : ℤ, j ≠ 0 → w (c^(j-1) • x) = w (c^j • x) := by
      intro j hj
      have h1 := hD w (c^j • x)
      rw [hwv, hv j hj, ← mul_smul, ← zpow_neg_one, ← zpow_add] at h1
      rw [show j - 1 = -1 + j by ring]
      exact (sub_eq_zero.1 h1.symm)
    obtain ⟨hm1, h0⟩ := seq_lemma (fun j : ℤ => w (c^j • x)) hfin hrec
    have h1 := hD w x
    rw [hwv] at h1
    simp only [zpow_neg_one, zpow_zero, one_smul] at hm1 h0
    rw [hm1, h0] at h1
    exact hx (by simpa using h1)
