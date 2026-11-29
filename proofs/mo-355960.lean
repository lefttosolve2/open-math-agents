import OMAStatements.S_mo_355960
import Mathlib

open OMA.S_mo_355960

theorem OMA.solution : type_of% @OMA.S_mo_355960.main := by
  intro m n A b
  constructor
  · intro hinf
    let e := hinf.natEmbedding
    let f : ℕ → (Fin n → ℤ) := fun k => (e k).1
    have hf : ∀ k, Feasible m n A b (f k) := fun k => (e k).2
    have hinj : Function.Injective f := fun a c h => e.injective (Subtype.ext h)
    let g : ℕ → (Fin m → ℕ) := fun k i => (b i - A.mulVec (f k) i).toNat
    obtain ⟨k1, k2, hlt, hle⟩ := (wellQuasiOrdered_le (α := Fin m → ℕ)) g
    refine ⟨f k1, hf k1, f k2 - f k1, ?_, ?_⟩
    · intro h
      exact hlt.ne (hinj (sub_eq_zero.1 h).symm)
    · intro i
      have h1 : (b i - A.mulVec (f k1) i).toNat ≤ (b i - A.mulVec (f k2) i).toNat := hle i
      have h2 := hf k1 i
      have h3 := hf k2 i
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      omega
  · rintro ⟨x, hx, v, hv, hAv⟩
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => x + (k : ℤ) • v)
    · intro k1 k2 h
      have h' : (k1 : ℤ) • v = (k2 : ℤ) • v := by simpa using h
      exact_mod_cast smul_left_injective ℤ hv h'
    · intro k i
      show A.mulVec (x + (k : ℤ) • v) i ≤ b i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hx i
      have h2 := hAv i
      have h3 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
      nlinarith
