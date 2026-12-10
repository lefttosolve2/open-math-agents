import OMAStatements.S_mo_352357
import Mathlib

open OMA.S_mo_352357

theorem mem_annihilator' {S : Type*} [Ring S] (a x : S) : x ∈ annihilator a ↔ x * a = 0 := by
  simp [annihilator, LinearMap.smulRight_apply, smul_eq_mul]

theorem rickart_aux {S : Type*} [Ring S]
    (hns : ∀ a : S, essentialIn (annihilator a) ⊤ → a = 0)
    (hext : ∀ I : Ideal S, ∃ K L : Ideal S, IsCompl K L ∧ essentialIn I K) (a : S) :
    ∃ e : S, e * e = e ∧ ∀ x : S, x * a = 0 ↔ ∃ y : S, x = y * e := by
  obtain ⟨K, L, hKL, hIK, hess⟩ := hext (annihilator a)
  -- every element of K annihilates a
  have hKI : ∀ k ∈ K, k * a = 0 := by
    intro k hk
    have hmul : k * a = 0 := by
      apply hns
      refine ⟨le_top, ?_⟩
      intro J _ hJ
      let φ : S →ₗ[S] S := (LinearMap.id : S →ₗ[S] S).smulRight k
      have hφ : ∀ r, φ r = r * k := fun r => by simp [φ, LinearMap.smulRight_apply, smul_eq_mul]
      by_cases hJk : (Submodule.map φ J : Ideal S) = ⊥
      · obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
        have : φ x = 0 := by
          have : φ x ∈ (Submodule.map φ J : Ideal S) := Submodule.mem_map_of_mem hxJ
          rw [hJk] at this
          simpa using this
        refine ⟨x, hxJ, ?_, hx0⟩
        rw [mem_annihilator', ← mul_assoc, ← hφ, this, zero_mul]
      · have hle : (Submodule.map φ J : Ideal S) ≤ K := by
          rintro _ ⟨r, _, rfl⟩
          rw [hφ]
          exact K.smul_mem r hk
        obtain ⟨y, hyJ, hyI, hy0⟩ := hess ((Submodule.map φ J : Ideal S)) hle hJk
        obtain ⟨x, hxJ, rfl⟩ := hyJ
        refine ⟨x, hxJ, ?_, ?_⟩
        · rw [mem_annihilator'] at hyI ⊢
          rw [← mul_assoc, ← hφ, hyI]
        · rintro rfl
          exact hy0 (by simp)
    exact hmul
  have hKeqI : ∀ x, x ∈ K ↔ x * a = 0 := by
    intro x
    constructor
    · exact hKI x
    · intro hx
      exact hIK ((mem_annihilator' a x).2 hx)
  have h1 : (1 : S) ∈ K ⊔ L := by
    rw [codisjoint_iff.mp hKL.codisjoint]; exact Submodule.mem_top
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.1 h1
  have hdis := Submodule.disjoint_def.1 hKL.disjoint
  have hke : ∀ k ∈ K, k = k * e := by
    intro k hk
    have hkf : k * f ∈ L := L.smul_mem k hf
    have hkf' : k * f ∈ K := by
      have hf' : f = 1 - e := by rw [← hef]; abel
      have : k * f = k - k * e := by rw [hf', mul_sub, mul_one]
      rw [this]
      exact K.sub_mem hk (K.smul_mem k he)
    have h0 : k * f = 0 := hdis _ hkf' hkf
    calc k = k * (e + f) := by rw [hef, mul_one]
      _ = k * e := by rw [mul_add, h0, add_zero]
  refine ⟨e, (hke e he).symm, fun x => ⟨fun hx => ⟨x, hke x ((hKeqI x).2 hx)⟩, ?_⟩⟩
  rintro ⟨y, rfl⟩
  exact (hKeqI _).1 (K.smul_mem y he)

theorem OMA.solution : type_of% @OMA.S_mo_352357.main := by
  intro R _ hns hext a
  exact rickart_aux hns hext a
