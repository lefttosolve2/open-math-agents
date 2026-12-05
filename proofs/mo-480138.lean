import OMAStatements.S_mo_480138
import Mathlib

namespace OMA.Aux480138

open MvPolynomial

abbrev P := MvPolynomial (Fin 2) ℂ

noncomputable def f : Fin 4 → P :=
  ![X 1, X 0 * X 1, X 0 ^ 2 - X 0, X 0 ^ 3 - X 0 ^ 2]

def a : Fin 2 → ℂ := ![0, 0]
def b : Fin 2 → ℂ := ![1, 0]

noncomputable def phi (p : P) : Fin 4 → ℂ :=
  ![eval a (pderiv 0 p), eval a (pderiv 1 p), eval b (pderiv 0 p), eval b (pderiv 1 p)]

lemma a0 : a 0 = 0 := rfl
lemma a1 : a 1 = 0 := rfl
lemma b0 : b 0 = 1 := rfl
lemma b1 : b 1 = 0 := rfl
lemma f0 : f 0 = X 1 := rfl
lemma f1 : f 1 = X 0 * X 1 := rfl
lemma f2 : f 2 = X 0 ^ 2 - X 0 := rfl
lemma f3 : f 3 = X 0 ^ 3 - X 0 ^ 2 := rfl

lemma C_mem (B : Subalgebra ℂ P) (c : ℂ) : (C c : P) ∈ B := by
  rw [← MvPolynomial.algebraMap_eq]
  exact B.algebraMap_mem c

lemma stepA (B : Subalgebra ℂ P) (hf : ∀ j, f j ∈ B) (p : P) : ∀ j, p * f j ∈ B := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro j
    exact B.mul_mem (C_mem B c) (hf j)
  | add p q hp hq =>
    intro j
    rw [add_mul]
    exact B.add_mem (hp j) (hq j)
  | mul_X p i hp =>
    intro j
    fin_cases i
    · fin_cases j
      · have h : p * X 0 * f 0 = p * f 1 := by rw [f0, f1]; ring
        show p * X 0 * f 0 ∈ B
        rw [h]; exact hp 1
      · have h : p * X 0 * f 1 = (p * f 2) * f 0 + p * f 1 := by rw [f0, f1, f2]; ring
        show p * X 0 * f 1 ∈ B
        rw [h]; exact B.add_mem (B.mul_mem (hp 2) (hf 0)) (hp 1)
      · have h : p * X 0 * f 2 = p * f 3 := by rw [f2, f3]; ring
        show p * X 0 * f 2 ∈ B
        rw [h]; exact hp 3
      · have h : p * X 0 * f 3 = (p * f 2) * f 2 + p * f 3 := by rw [f2, f3]; ring
        show p * X 0 * f 3 ∈ B
        rw [h]; exact B.add_mem (B.mul_mem (hp 2) (hf 2)) (hp 3)
    · have h : p * X 1 * f j = (p * f j) * f 0 := by rw [f0]; ring
      show p * X 1 * f j ∈ B
      rw [h]; exact B.mul_mem (hp j) (hf 0)

lemma stepB (B : Subalgebra ℂ P) (hf : ∀ j, f j ∈ B) (p : P) :
    ∃ c0 c1 : ℂ, ∃ q : P, p = C c0 + C c1 * X 0 + q ∧ (∀ r, r * q ∈ B) ∧
      eval a q = 0 ∧ eval b q = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c, 0, 0, by simp, fun r => ?_, by simp, by simp⟩
    rw [mul_zero]; exact B.zero_mem
  | add p q hp hq =>
    obtain ⟨c0, c1, q1, h1, h2, h3, h4⟩ := hp
    obtain ⟨d0, d1, q2, k1, k2, k3, k4⟩ := hq
    refine ⟨c0 + d0, c1 + d1, q1 + q2, ?_, ?_, ?_, ?_⟩
    · rw [h1, k1, C_add, C_add]; ring
    · intro r; rw [mul_add]; exact B.add_mem (h2 r) (k2 r)
    · simp [h3, k3]
    · simp [h4, k4]
  | mul_X p i hp =>
    obtain ⟨c0, c1, q, h1, h2, h3, h4⟩ := hp
    fin_cases i
    · refine ⟨0, c0 + c1, C c1 * f 2 + q * X 0, ?_, ?_, ?_, ?_⟩
      · show p * X 0 = _
        rw [h1, f2, C_add, C_0]; ring
      · intro r
        have h : r * (C c1 * f 2 + q * X 0) = (r * C c1) * f 2 + (r * X 0) * q := by ring
        rw [h]; exact B.add_mem (stepA B hf _ 2) (h2 _)
      · simp [f2, a0, h3]
      · simp [f2, b0, h4]
    · refine ⟨0, 0, C c0 * f 0 + C c1 * f 1 + q * X 1, ?_, ?_, ?_, ?_⟩
      · show p * X 1 = _
        rw [h1, f0, f1, C_0]; ring
      · intro r
        have h : r * (C c0 * f 0 + C c1 * f 1 + q * X 1)
            = (r * C c0) * f 0 + (r * C c1) * f 1 + (r * X 1) * q := by ring
        rw [h]
        exact B.add_mem (B.add_mem (stepA B hf _ 0) (stepA B hf _ 1)) (h2 _)
      · simp [f0, f1, a1, h3]
      · simp [f0, f1, b1, h4]

lemma X0_not_mem (B : Subalgebra ℂ P) (hf : ∀ j, f j ∈ B) (hB : B ≠ ⊤) : (X 0 : P) ∉ B := by
  intro hX
  apply hB
  rw [eq_top_iff]
  intro p _
  obtain ⟨c0, c1, q, h1, h2, -, -⟩ := stepB B hf p
  rw [h1]
  have hq : q ∈ B := by simpa using h2 1
  exact B.add_mem (B.add_mem (C_mem B c0) (B.mul_mem (C_mem B c1) hX)) hq

lemma eval_eq (B : Subalgebra ℂ P) (hf : ∀ j, f j ∈ B) (hB : B ≠ ⊤) (p : P) (hp : p ∈ B) :
    eval a p = eval b p := by
  obtain ⟨c0, c1, q, h1, h2, h3, h4⟩ := stepB B hf p
  have hq : q ∈ B := by simpa using h2 1
  have hc : c1 = 0 := by
    by_contra hne
    apply X0_not_mem B hf hB
    have h5 : C c1 * X 0 ∈ B := by
      have h : C c1 * X 0 = p - C c0 - q := by rw [h1]; ring
      rw [h]
      exact B.sub_mem (B.sub_mem hp (C_mem B c0)) hq
    have h6 : (X 0 : P) = C c1⁻¹ * (C c1 * X 0) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul]
    rw [h6]
    exact B.mul_mem (C_mem B _) h5
  rw [h1, hc]
  simp [h3, h4]

lemma phi_C (c : ℂ) : phi (C c) = 0 := by
  funext k; fin_cases k <;> simp [phi]

lemma phi_add (p q : P) : phi (p + q) = phi p + phi q := by
  funext k; fin_cases k <;> simp [phi]

lemma phi_mul (p q : P) (hp : eval a p = eval b p) (hq : eval a q = eval b q) :
    phi (p * q) = eval a p • phi q + eval a q • phi p := by
  funext k; fin_cases k <;> simp [phi, hp, hq] <;> ring

lemma phi_f0 : phi (f 0) = ![0, 1, 0, 1] := by
  funext k; fin_cases k <;> simp [phi, f0, pderiv_X]

lemma phi_f1 : phi (f 1) = ![0, 0, 0, 1] := by
  funext k; fin_cases k <;> simp [phi, f1, a, b, pderiv_X]

lemma phi_f2 : phi (f 2) = ![-1, 0, 1, 0] := by
  funext k; fin_cases k <;> simp [phi, f2, a, b, pderiv_X] <;> norm_num

lemma phi_f3 : phi (f 3) = ![0, 0, 1, 0] := by
  funext k; fin_cases k <;> simp [phi, f3, a, b, pderiv_X] <;> norm_num

lemma phi_mem (g : Fin 3 → P) (hf : ∀ j, f j ∈ Algebra.adjoin ℂ (Set.range g))
    (hB : Algebra.adjoin ℂ (Set.range g) ≠ ⊤) (p : P)
    (hp : p ∈ Algebra.adjoin ℂ (Set.range g)) :
    phi p ∈ Submodule.span ℂ (Set.range (phi ∘ g)) := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | algebraMap r =>
    rw [MvPolynomial.algebraMap_eq, phi_C]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [phi_add]; exact Submodule.add_mem _ ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [phi_mul x y (eval_eq _ hf hB x hx) (eval_eq _ hf hB y hy)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ihy) (Submodule.smul_mem _ _ ihx)

lemma core (g : Fin 3 → P) (hf : ∀ j, f j ∈ Algebra.adjoin ℂ (Set.range g))
    (hB : Algebra.adjoin ℂ (Set.range g) ≠ ⊤) : False := by
  have hW : Submodule.span ℂ (Set.range (phi ∘ g)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have h0 := phi_mem g hf hB (f 0) (hf 0)
    have h1 := phi_mem g hf hB (f 1) (hf 1)
    have h2 := phi_mem g hf hB (f 2) (hf 2)
    have h3 := phi_mem g hf hB (f 3) (hf 3)
    have hv : v = v 1 • phi (f 0) + (v 3 - v 1) • phi (f 1) + (-v 0) • phi (f 2)
        + (v 2 + v 0) • phi (f 3) := by
      rw [phi_f0, phi_f1, phi_f2, phi_f3]
      funext k
      fin_cases k <;> simp
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)) (Submodule.smul_mem _ _ h2))
      (Submodule.smul_mem _ _ h3)
  have hfr : Module.finrank ℂ (Submodule.span ℂ (Set.range (phi ∘ g))) ≤ Fintype.card (Fin 3) :=
    finrank_range_le_card (R := ℂ) (phi ∘ g)
  rw [hW, finrank_top] at hfr
  simp at hfr

lemma range_ne : Algebra.adjoin ℂ (Set.range f) ≠ ⊤ := by
  intro h
  have hle : Algebra.adjoin ℂ (Set.range f) ≤
      AlgHom.equalizer (aeval a : P →ₐ[ℂ] ℂ) (aeval b) := by
    apply Algebra.adjoin_le
    rintro _ ⟨j, rfl⟩
    show aeval a (f j) = aeval b (f j)
    fin_cases j <;> simp [f, a, b]
  have hX : (X 0 : P) ∈ AlgHom.equalizer (aeval a : P →ₐ[ℂ] ℂ) (aeval b) := by
    apply hle; rw [h]; exact Algebra.mem_top
  have h2 : aeval a (X 0 : P) = aeval b (X 0 : P) := hX
  simp [a, b] at h2

lemma irred (j : Fin 4) : f j ∉ Algebra.adjoin ℂ (f '' {k | k ≠ j}) := by
  intro hj
  have hr : Set.range (f ∘ j.succAbove) = f '' {k | k ≠ j} := by
    rw [Set.range_comp, Fin.range_succAbove]
    rfl
  apply core (f ∘ j.succAbove)
  · intro k
    rw [hr]
    by_cases hk : k = j
    · rw [hk]; exact hj
    · exact Algebra.subset_adjoin ⟨k, hk, rfl⟩
  · rw [hr]
    intro htop
    apply range_ne
    rw [eq_top_iff, ← htop]
    exact Algebra.adjoin_mono (Set.image_subset_range _ _)

end OMA.Aux480138

open OMA.Aux480138 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480138.main) := by
  intro h
  obtain ⟨g, hg1, hg2⟩ := h 2 le_rfl f irred range_ne
  exact core g (fun j => hg1 (Algebra.subset_adjoin ⟨j, rfl⟩)) hg2
