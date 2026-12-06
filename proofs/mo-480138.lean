import OMAStatements.S_mo_480138
import Mathlib

namespace OMA.P_mo_480138

open MvPolynomial

private abbrev R := MvPolynomial (Fin 2) ℂ

private noncomputable def X0 : R := MvPolynomial.X 0
private noncomputable def X1 : R := MvPolynomial.X 1

private def p0 : Fin 2 → ℂ := fun _ => 0
private def p1 : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0

private noncomputable def ev0 : R →ₐ[ℂ] ℂ := MvPolynomial.aeval p0
private noncomputable def ev1 : R →ₐ[ℂ] ℂ := MvPolynomial.aeval p1

private noncomputable def f : Fin 4 → R
  | ⟨0, _⟩ => X0 ^ 2 - X0
  | ⟨1, _⟩ => X0 ^ 3 - X0 ^ 2
  | ⟨2, _⟩ => X1
  | ⟨3, _⟩ => X0 * X1

private lemma ev0_X0 : ev0 X0 = 0 := by
  simp [ev0, X0, p0]

private lemma ev0_X1 : ev0 X1 = 0 := by
  simp [ev0, X1, p0]

private lemma ev1_X0 : ev1 X0 = 1 := by
  simp [ev1, X0, p1]

private lemma ev1_X1 : ev1 X1 = 0 := by
  simp [ev1, X1, p1]

private lemma ev0_f (k : Fin 4) : ev0 (f k) = 0 := by
  fin_cases k <;> simp [f, ev0_X0, ev0_X1]

private lemma ev1_f (k : Fin 4) : ev1 (f k) = 0 := by
  fin_cases k <;> simp [f, ev1_X0, ev1_X1]

private lemma ev_eq_of_mem_adjoin {S : Set R} (hS : ∀ x ∈ S, ev0 x = ev1 x)
    {P : R} (hP : P ∈ Algebra.adjoin ℂ S) : ev0 P = ev1 P := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hP
  · intro x hx
    exact hS x hx
  · intro r
    simp [ev0, ev1]
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro x y _ _ hx hy
    simp [hx, hy]

private lemma f_mem_adjoin (k : Fin 4) : f k ∈ Algebra.adjoin ℂ (Set.range f) :=
  Algebra.subset_adjoin ⟨k, rfl⟩

private lemma X0_pow_sub_X0_mem :
    ∀ a : ℕ, 1 ≤ a → X0 ^ a - X0 ∈ Algebra.adjoin ℂ (Set.range f) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    match a with
    | 0 => omega
    | 1 =>
      have : X0 ^ 1 - X0 = 0 := by ring
      rw [this]
      exact Subalgebra.zero_mem _
    | 2 =>
      exact f_mem_adjoin 0
    | k + 3 =>
      have h1 : X0 ^ (k + 1) - X0 ∈ Algebra.adjoin ℂ (Set.range f) :=
        ih (k + 1) (by omega) (by omega)
      have h2 : X0 ^ (k + 2) - X0 ∈ Algebra.adjoin ℂ (Set.range f) :=
        ih (k + 2) (by omega) (by omega)
      have hf0 : X0 ^ 2 - X0 ∈ Algebra.adjoin ℂ (Set.range f) := f_mem_adjoin 0
      have hf1 : X0 ^ 3 - X0 ^ 2 ∈ Algebra.adjoin ℂ (Set.range f) := f_mem_adjoin 1
      have hid : X0 ^ (k + 3) - X0 =
          (X0 ^ 2 - X0) * (X0 ^ (k + 1) - X0) + (X0 ^ (k + 2) - X0) + (X0 ^ 3 - X0 ^ 2) := by
        ring
      rw [hid]
      exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ hf0 h1) h2) hf1

private lemma X0_pow_mul_X1_pow_mem (a b : ℕ) (hb : 1 ≤ b) :
    X0 ^ a * X1 ^ b ∈ Algebra.adjoin ℂ (Set.range f) := by
  have hf2 : X1 ∈ Algebra.adjoin ℂ (Set.range f) := f_mem_adjoin 2
  have hf3 : X0 * X1 ∈ Algebra.adjoin ℂ (Set.range f) := f_mem_adjoin 3
  rcases a with _ | a
  · simp only [pow_zero, one_mul]
    exact Subalgebra.pow_mem _ hf2 b
  · have hsub : X0 ^ (a + 1) - X0 ∈ Algebra.adjoin ℂ (Set.range f) :=
      X0_pow_sub_X0_mem (a + 1) (by omega)
    rcases b with _ | b
    · omega
    · have hid : X0 ^ (a + 1) * X1 ^ (b + 1) =
          (X0 ^ (a + 1) - X0) * X1 ^ (b + 1) + (X0 * X1) * X1 ^ b := by
        ring
      rw [hid]
      exact Subalgebra.add_mem _
        (Subalgebra.mul_mem _ hsub (Subalgebra.pow_mem _ hf2 (b + 1)))
        (Subalgebra.mul_mem _ hf3 (Subalgebra.pow_mem _ hf2 b))

private lemma monomial_eq_C_mul (d : Fin 2 →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial d c = MvPolynomial.C c * (X0 ^ d 0 * X1 ^ d 1) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
  · simp [Fin.prod_univ_two, X0, X1]
  · intro i
    simp

private lemma ev0_C (c : ℂ) : ev0 (MvPolynomial.C c) = c := by
  simp [ev0]

private lemma ev1_C (c : ℂ) : ev1 (MvPolynomial.C c) = c := by
  simp [ev1]

private lemma sub_ev_diff_mul_X0_mem (P : R) :
    P - MvPolynomial.C (ev1 P - ev0 P) * X0 ∈ Algebra.adjoin ℂ (Set.range f) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [monomial_eq_C_mul]
    have hC : MvPolynomial.C c ∈ Algebra.adjoin ℂ (Set.range f) :=
      Subalgebra.algebraMap_mem _ c
    rcases Nat.eq_zero_or_pos (d 1) with hb | hb
    · rw [hb, pow_zero, mul_one]
      rcases Nat.eq_zero_or_pos (d 0) with ha | ha
      · rw [ha, pow_zero, mul_one]
        simp [hC]
      · have h0 : ev0 (MvPolynomial.C c * X0 ^ d 0) = 0 := by
          rw [map_mul, map_pow, ev0_C, ev0_X0, zero_pow (Nat.ne_of_gt ha), mul_zero]
        have h1 : ev1 (MvPolynomial.C c * X0 ^ d 0) = c := by
          rw [map_mul, map_pow, ev1_C, ev1_X0, one_pow, mul_one]
        rw [h0, h1, sub_zero]
        have hid : MvPolynomial.C c * X0 ^ d 0 - MvPolynomial.C c * X0 =
            MvPolynomial.C c * (X0 ^ d 0 - X0) := by ring
        rw [hid]
        exact Subalgebra.mul_mem _ hC (X0_pow_sub_X0_mem (d 0) ha)
    · have h0 : ev0 (MvPolynomial.C c * (X0 ^ d 0 * X1 ^ d 1)) = 0 := by
        rw [map_mul, map_mul, map_pow, map_pow, ev0_X1, zero_pow (Nat.ne_of_gt hb), mul_zero, mul_zero]
      have h1 : ev1 (MvPolynomial.C c * (X0 ^ d 0 * X1 ^ d 1)) = 0 := by
        rw [map_mul, map_mul, map_pow, map_pow, ev1_X1, zero_pow (Nat.ne_of_gt hb), mul_zero, mul_zero]
      rw [h0, h1, sub_self, MvPolynomial.C_0, zero_mul, sub_zero]
      exact Subalgebra.mul_mem _ hC (X0_pow_mul_X1_pow_mem (d 0) (d 1) hb)
  | add p q hp hq =>
    have hid : p + q - MvPolynomial.C (ev1 (p + q) - ev0 (p + q)) * X0 =
        (p - MvPolynomial.C (ev1 p - ev0 p) * X0) +
        (q - MvPolynomial.C (ev1 q - ev0 q) * X0) := by
      simp only [map_add, map_sub]
      ring
    rw [hid]
    exact Subalgebra.add_mem _ hp hq

private lemma ev_eq_of_proper_sup {B : Subalgebra ℂ R}
    (hAB : Algebra.adjoin ℂ (Set.range f) ≤ B) (hB : B ≠ ⊤)
    {P : R} (hP : P ∈ B) : ev0 P = ev1 P := by
  by_contra hne
  have hdiff : ev1 P - ev0 P ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hmem : P - MvPolynomial.C (ev1 P - ev0 P) * X0 ∈ B :=
    hAB (sub_ev_diff_mul_X0_mem P)
  have hmul : MvPolynomial.C (ev1 P - ev0 P) * X0 ∈ B := by
    have : MvPolynomial.C (ev1 P - ev0 P) * X0 =
        P - (P - MvPolynomial.C (ev1 P - ev0 P) * X0) := by ring
    rw [this]
    exact Subalgebra.sub_mem _ hP hmem
  have hX0 : X0 ∈ B := by
    have hinv : MvPolynomial.C (ev1 P - ev0 P)⁻¹ ∈ B := Subalgebra.algebraMap_mem _ _
    have hprod := Subalgebra.mul_mem _ hinv hmul
    have hid : MvPolynomial.C (ev1 P - ev0 P)⁻¹ * (MvPolynomial.C (ev1 P - ev0 P) * X0) = X0 := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdiff, map_one, one_mul]
    rwa [hid] at hprod
  have hX1 : X1 ∈ B := hAB (f_mem_adjoin 2)
  apply hB
  rw [eq_top_iff]
  intro Q _
  have hQ : ∀ Q : R, Q ∈ B := by
    intro Q
    induction Q using MvPolynomial.induction_on' with
    | monomial d c =>
      rw [monomial_eq_C_mul]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hX0 _) (Subalgebra.pow_mem _ hX1 _))
    | add p q hp hq =>
      exact Subalgebra.add_mem _ hp hq
  exact hQ Q

private noncomputable def L : R →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun P k :=
    match k with
    | ⟨0, _⟩ => ev0 (MvPolynomial.pderiv 0 P)
    | ⟨1, _⟩ => ev0 (MvPolynomial.pderiv 1 P)
    | ⟨2, _⟩ => ev1 (MvPolynomial.pderiv 0 P)
    | ⟨3, _⟩ => ev1 (MvPolynomial.pderiv 1 P)
  map_add' P Q := by
    ext k
    fin_cases k <;> simp
  map_smul' c P := by
    ext k
    fin_cases k <;> simp

private lemma L_C (c : ℂ) : L (MvPolynomial.C c) = 0 := by
  ext k
  fin_cases k <;> simp [L]

private lemma L_mul {P Q : R} (hP : ev0 P = ev1 P) (hQ : ev0 Q = ev1 Q) :
    L (P * Q) = ev0 P • L Q + ev0 Q • L P := by
  ext k
  fin_cases k <;> simp [L, Derivation.leibniz, hP, hQ]

private lemma L_mem_span_of_mem_adjoin {S : Set R} (hS : ∀ x ∈ S, ev0 x = ev1 x)
    {P : R} (hP : P ∈ Algebra.adjoin ℂ S) :
    L P ∈ Submodule.span ℂ (L '' S) := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hP
  · intro x hx
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  · intro r
    change L (MvPolynomial.C r) ∈ _
    rw [L_C]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro x y hxS hyS hx hy
    rw [L_mul (ev_eq_of_mem_adjoin hS hxS) (ev_eq_of_mem_adjoin hS hyS)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)

private lemma L_f0 : L (f 0) = ![-1, 0, 1, 0] := by
  ext k
  fin_cases k <;> simp [L, f, X0, ev0, ev1, p0, p1]
  norm_num

private lemma L_f1 : L (f 1) = ![0, 0, 1, 0] := by
  ext k
  fin_cases k <;> simp [L, f, X0, ev0, ev1, p0, p1]
  norm_num

private lemma L_f2 : L (f 2) = ![0, 1, 0, 1] := by
  ext k
  fin_cases k <;> simp [L, f, X1, ev0, ev1]

private lemma L_f3 : L (f 3) = ![0, 0, 0, 1] := by
  ext k
  fin_cases k <;> simp [L, f, X0, X1, ev0, ev1, p0, p1]

private lemma f_not_mem_others (j : Fin 4) :
    f j ∉ Algebra.adjoin ℂ (f '' {k | k ≠ j}) := by
  intro hmem
  have hS : ∀ x ∈ f '' {k | k ≠ j}, ev0 x = ev1 x := by
    rintro x ⟨k, _, rfl⟩
    rw [ev0_f, ev1_f]
  have hL : L (f j) ∈ Submodule.span ℂ (L '' (f '' {k | k ≠ j})) :=
    L_mem_span_of_mem_adjoin hS hmem
  have hker (φ : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
      (h0 : ∀ k : Fin 4, k ≠ j → φ (L (f k)) = 0) : φ (L (f j)) = 0 := by
    have hle : Submodule.span ℂ (L '' (f '' {k | k ≠ j})) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro v ⟨x, ⟨k, hk, rfl⟩, rfl⟩
      exact h0 k hk
    exact hle hL
  fin_cases j
  · let φ : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => -v 0
        map_add' := fun u v => by simp; ring
        map_smul' := fun c v => by simp }
    have hval := hker φ (by
      intro k hk
      fin_cases k
      · exact absurd rfl hk
      · simp [φ, L_f1]
      · simp [φ, L_f2]
      · simp [φ, L_f3])
    simp [φ, L_f0] at hval
  · let φ : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => v 0 + v 2
        map_add' := fun u v => by simp; ring
        map_smul' := fun c v => by simp; ring }
    have hval := hker φ (by
      intro k hk
      fin_cases k
      · simp [φ, L_f0]
      · exact absurd rfl hk
      · simp [φ, L_f2]
      · simp [φ, L_f3])
    simp [φ, L_f1] at hval
  · let φ : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => v 1
        map_add' := fun u v => by simp
        map_smul' := fun c v => by simp }
    have hval := hker φ (by
      intro k hk
      fin_cases k
      · simp [φ, L_f0]
      · simp [φ, L_f1]
      · exact absurd rfl hk
      · simp [φ, L_f3])
    simp [φ, L_f2] at hval
  · let φ : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => v 3 - v 1
        map_add' := fun u v => by simp; ring
        map_smul' := fun c v => by simp; ring }
    have hval := hker φ (by
      intro k hk
      fin_cases k
      · simp [φ, L_f0]
      · simp [φ, L_f1]
      · simp [φ, L_f2]
      · exact absurd rfl hk)
    simp [φ, L_f3] at hval

private lemma span_L_f_eq_top : Submodule.span ℂ (Set.range (L ∘ f)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have h0 : L (f 0) ∈ Submodule.span ℂ (Set.range (L ∘ f)) := Submodule.subset_span ⟨0, rfl⟩
  have h1 : L (f 1) ∈ Submodule.span ℂ (Set.range (L ∘ f)) := Submodule.subset_span ⟨1, rfl⟩
  have h2 : L (f 2) ∈ Submodule.span ℂ (Set.range (L ∘ f)) := Submodule.subset_span ⟨2, rfl⟩
  have h3 : L (f 3) ∈ Submodule.span ℂ (Set.range (L ∘ f)) := Submodule.subset_span ⟨3, rfl⟩
  have hv : v = (-v 0) • L (f 0) + (v 0 + v 2) • L (f 1) +
      (v 1) • L (f 2) + (v 3 - v 1) • L (f 3) := by
    ext k
    fin_cases k <;> simp [L_f0, L_f1, L_f2, L_f3]
  rw [hv]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
    (Submodule.smul_mem _ _ h2)) (Submodule.smul_mem _ _ h3)

private lemma adjoin_f_ne_top : Algebra.adjoin ℂ (Set.range f) ≠ ⊤ := by
  intro htop
  have hX0 : X0 ∈ Algebra.adjoin ℂ (Set.range f) := by
    rw [htop]
    trivial
  have hS : ∀ x ∈ Set.range f, ev0 x = ev1 x := by
    rintro x ⟨k, rfl⟩
    rw [ev0_f, ev1_f]
  have heq := ev_eq_of_mem_adjoin hS hX0
  rw [ev0_X0, ev1_X0] at heq
  exact zero_ne_one heq

end OMA.P_mo_480138

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480138.main) := by
  intro hmain
  obtain ⟨g, hle, hne⟩ :=
    hmain 2 (le_refl 2) OMA.P_mo_480138.f
      OMA.P_mo_480138.f_not_mem_others OMA.P_mo_480138.adjoin_f_ne_top
  have hS : ∀ x ∈ Set.range g, OMA.P_mo_480138.ev0 x = OMA.P_mo_480138.ev1 x := by
    rintro x ⟨i, rfl⟩
    exact OMA.P_mo_480138.ev_eq_of_proper_sup hle hne (Algebra.subset_adjoin ⟨i, rfl⟩)
  have htop : Submodule.span ℂ (Set.range (OMA.P_mo_480138.L ∘ g)) = ⊤ := by
    rw [eq_top_iff, ← OMA.P_mo_480138.span_L_f_eq_top, Submodule.span_le]
    rintro v ⟨k, rfl⟩
    have hmem : OMA.P_mo_480138.f k ∈ Algebra.adjoin ℂ (Set.range g) :=
      hle (OMA.P_mo_480138.f_mem_adjoin k)
    have hL := OMA.P_mo_480138.L_mem_span_of_mem_adjoin hS hmem
    rwa [← Set.range_comp] at hL
  have hrank_top : Module.finrank ℂ (Submodule.span ℂ (Set.range (OMA.P_mo_480138.L ∘ g))) = 4 := by
    rw [htop, finrank_top, Module.finrank_fin_fun]
  have hrank_le : Module.finrank ℂ (Submodule.span ℂ (Set.range (OMA.P_mo_480138.L ∘ g))) ≤ 3 := by
    calc
      Module.finrank ℂ (Submodule.span ℂ (Set.range (OMA.P_mo_480138.L ∘ g)))
          ≤ (Set.range (OMA.P_mo_480138.L ∘ g)).toFinset.card := finrank_span_le_card _
      _ = (Finset.univ.image (OMA.P_mo_480138.L ∘ g)).card := by rw [Set.toFinset_range]
      _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
      _ = 3 := by simp
  omega
