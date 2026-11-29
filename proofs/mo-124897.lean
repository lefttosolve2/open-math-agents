import OMAStatements.S_mo_124897
import Mathlib

open OMA.S_mo_124897 Polynomial

namespace OMA.P_mo_124897

abbrev R := Polynomial (Polynomial ℂ)

noncomputable def Dy : Derivation ℂ R R where
  toFun := derivative
  map_add' p q := derivative_add
  map_smul' c p := derivative_smul c p
  map_one_eq_zero' := derivative_one
  leibniz' p q := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, derivative_mul, smul_eq_mul]
    ring

lemma coe_Dy : (⇑Dy : R → R) = ⇑(derivative : R →ₗ[Polynomial ℂ] R) := rfl

noncomputable def K (n : ℕ) : Submodule ℂ R := LinearMap.ker ((Dy : R →ₗ[ℂ] R) ^ n)

lemma mem_K {n : ℕ} {f : R} : f ∈ K n ↔ (⇑(derivative : R →ₗ[Polynomial ℂ] R))^[n] f = 0 := by
  rw [K, LinearMap.mem_ker, Module.End.pow_apply]
  rfl

lemma filt_eq (i : ℕ) : filt Dy i = K (i + 1) := rfl

lemma filtPrev_eq (i : ℕ) : filtPrev Dy i = K i := by
  cases i with
  | zero => ext f; simp [filtPrev, mem_K]
  | succ i => rfl

lemma K_mono {m n : ℕ} (h : m ≤ n) {f : R} (hf : f ∈ K m) : f ∈ K n := by
  rw [mem_K] at hf ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply, hf]
  simp

lemma K_mul {p q : ℕ} {f g : R} (hf : f ∈ K p) (hg : g ∈ K q) : f * g ∈ K (p + q - 1) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [mem_K] at hf; simp at hf; simp [hf]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [mem_K] at hg; simp at hg; simp [hg]
  rw [mem_K, iterate_derivative_mul]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_range] at hk
  by_cases hkq : q ≤ k
  · rw [mem_K.1 (K_mono hkq hg), mul_zero, smul_zero]
  · rw [mem_K.1 (K_mono (show p ≤ p + q - 1 - k by omega) hf), zero_mul, smul_zero]

noncomputable def xy : R := C X * X

lemma xy_pow_mem (i : ℕ) : xy ^ i ∈ K (i + 1) := by
  rw [mem_K]
  apply iterate_derivative_eq_zero
  rw [xy, mul_pow, ← C_pow]
  exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ _) (Nat.lt_succ_self i)

noncomputable def S (i : ℕ) : Submodule ℂ R := filtPrev Dy i ⊔ Submodule.span ℂ {xy ^ i}

lemma locNil : IsLocallyNilpotentDer Dy := by
  intro f
  refine ⟨f.natDegree + 1, ?_⟩
  rw [coe_Dy]
  exact iterate_derivative_eq_zero (Nat.lt_succ_self _)

lemma hS : IsGradedSubalgebra Dy S := by
  refine ⟨fun i => ⟨le_sup_left, ?_⟩, ?_, ?_⟩
  · refine sup_le ?_ ?_
    · intro f hf
      rw [filtPrev_eq] at hf
      rw [filt_eq]
      exact K_mono (Nat.le_succ i) hf
    · rw [Submodule.span_le, Set.singleton_subset_iff, filt_eq]
      exact xy_pow_mem i
  · exact Submodule.mem_sup_right (by simpa using Submodule.mem_span_singleton_self (xy ^ 0))
  · intro i j a b ha hb
    obtain ⟨a', ha', z, hz, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨b', hb', w, hw, rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 hz
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [filtPrev_eq] at ha' hb'
    have h1 : a' * b' ∈ K (i + j) := K_mono (by omega) (K_mul ha' hb')
    have h2 : a' * (β • xy ^ j) ∈ K (i + j) := by
      have := K_mul ha' ((K (j + 1)).smul_mem β (xy_pow_mem j))
      simpa [show i + (j + 1) - 1 = i + j by omega] using this
    have h3 : (α • xy ^ i) * b' ∈ K (i + j) := by
      have := K_mul ((K (i + 1)).smul_mem α (xy_pow_mem i)) hb'
      simpa [show i + 1 + j - 1 = i + j by omega] using this
    have h4 : (α • xy ^ i) * (β • xy ^ j) = (α * β) • xy ^ (i + j) := by
      rw [smul_mul_smul_comm, pow_add]
    have e : (a' + α • xy ^ i) * (b' + β • xy ^ j)
        = (a' * b' + a' * (β • xy ^ j) + (α • xy ^ i) * b') + (α • xy ^ i) * (β • xy ^ j) := by
      ring
    rw [e, h4]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    rw [filtPrev_eq]
    exact add_mem (add_mem h1 h2) h3

end OMA.P_mo_124897

open OMA.P_mo_124897

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124897.main) := by
  intro H
  obtain ⟨B, hinv, hgr⟩ := H R Dy locNil S hS
  have hxy : xy ^ 1 ∈ S 1 :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  rw [← hgr 1, grOf] at hxy
  obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 hxy
  rw [filtPrev_eq] at hc
  obtain ⟨hbB, hbK⟩ := Submodule.mem_inf.1 hb
  rw [filt_eq] at hbK
  have hDbB : Dy b ∈ B := hinv b hbB
  have hDbK : Dy b ∈ filt Dy 0 := by
    rw [filt_eq, mem_K]
    have := mem_K.1 hbK
    rw [coe_Dy]
    simpa using this
  have hD0 : Dy b ∈ S 0 := by
    rw [← hgr 0, grOf]
    exact Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hDbB, hDbK⟩)
  have hDb : Dy b = C X := by
    have hc' : derivative c = 0 := by simpa using mem_K.1 hc
    have : derivative (b + c) = derivative (xy ^ 1) := by rw [hbc]
    rw [derivative_add, hc', add_zero, pow_one, xy, derivative_mul] at this
    rw [coe_Dy]
    simpa using this
  rw [hDb, S, filtPrev_eq] at hD0
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hD0
  obtain ⟨γ, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have hy0 : y = 0 := by simpa [mem_K] using hy
  rw [hy0, zero_add, pow_zero] at hyz
  have := congrArg (fun p : R => (p.coeff 0).coeff 1) hyz
  simp [coeff_one] at this
