import OMAStatements.S_mo_227785
import Mathlib

namespace OMA.Proof_mo_227785

open OMA.S_mo_227785

private def finSuppIdeal : Ideal (ℕ → ZMod 2) where
  carrier := { u | Set.Finite { n : ℕ | u n ≠ 0 } }
  add_mem' {u v} hu hv := by
    refine (hu.union hv).subset ?_
    intro n hn
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hn (by simp [h.1, h.2])
  zero_mem' := by simp
  smul_mem' c {u} hu := by
    refine hu.subset ?_
    intro n hn h0
    exact hn (by simp [h0])

private abbrev Q : Type := (ℕ → ZMod 2) ⧸ finSuppIdeal

private lemma one_ne_zero_Q : (1 : Q) ≠ 0 := by
  intro h
  have hmem : (1 : ℕ → ZMod 2) ∈ finSuppIdeal := (Ideal.Quotient.eq_zero_iff_mem).mp h
  have hfin : Set.Finite (Set.univ : Set ℕ) := by
    refine hmem.subset ?_
    intro n _
    simp
  exact Set.infinite_univ hfin

private lemma no_primitive_idempotent (e : Q) : ¬ IsPrimitiveIdempotent e := by
  rintro ⟨_, he_ne, hprim⟩
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective e
  have hS_inf : Set.Infinite { n : ℕ | u n ≠ 0 } := by
    intro hfin
    exact he_ne ((Ideal.Quotient.eq_zero_iff_mem).mpr hfin)
  let S : Set ℕ := { n : ℕ | u n ≠ 0 }
  let enum : ℕ → ℕ := Nat.nth (· ∈ S)
  have henum_mem : ∀ k, enum k ∈ S := fun k => Nat.nth_mem_of_infinite hS_inf k
  have henum_inj : Function.Injective enum := Nat.nth_injective hS_inf
  let S₁ : Set ℕ := { n | ∃ k, enum (2 * k) = n }
  let S₂ : Set ℕ := S \ S₁
  have hS₁_inf : S₁.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k => enum (2 * k)) ?_ ?_
    · intro a b hab
      have := henum_inj hab
      omega
    · intro k
      exact ⟨k, rfl⟩
  have hS₂_inf : S₂.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k => enum (2 * k + 1)) ?_ ?_
    · intro a b hab
      have := henum_inj hab
      omega
    · intro k
      refine ⟨henum_mem (2 * k + 1), ?_⟩
      rintro ⟨m, hm⟩
      have := henum_inj hm
      omega
  classical
  let u₁ : ℕ → ZMod 2 := fun n => if n ∈ S₁ then 1 else 0
  let u₂ : ℕ → ZMod 2 := fun n => if n ∈ S₂ then 1 else 0
  have hu₁_idem : u₁ * u₁ = u₁ := by
    funext n
    simp only [Pi.mul_apply, u₁]
    split_ifs <;> simp
  have hu₂_idem : u₂ * u₂ = u₂ := by
    funext n
    simp only [Pi.mul_apply, u₂]
    split_ifs <;> simp
  have hu₁₂_zero : u₁ * u₂ = 0 := by
    funext n
    simp only [Pi.mul_apply, Pi.zero_apply, u₁, u₂]
    split_ifs with h1 h2
    · exact absurd h1 h2.2
    · simp
    · simp
    · simp
  have hu_sum : u = u₁ + u₂ := by
    have hz2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by
      intro x hx
      fin_cases x
      · exact absurd rfl hx
      · rfl
    funext n
    simp only [Pi.add_apply, u₁, u₂]
    by_cases h1 : n ∈ S₁
    · have h2 : n ∉ S₂ := fun h => h.2 h1
      have hS : n ∈ S := by
        rcases h1 with ⟨k, rfl⟩
        exact henum_mem (2 * k)
      have hun : u n = 1 := hz2 (u n) hS
      simp [h1, h2, hun]
    · by_cases hS : n ∈ S
      · have h2 : n ∈ S₂ := ⟨hS, h1⟩
        have hun : u n = 1 := hz2 (u n) hS
        simp [h1, h2, hun]
      · have h2 : n ∉ S₂ := fun h => hS h.1
        have hun : u n = 0 := by
          by_contra hne
          exact hS hne
        simp [h1, h2, hun]
  let f : Q := Ideal.Quotient.mk finSuppIdeal u₁
  let g : Q := Ideal.Quotient.mk finSuppIdeal u₂
  have hf_idem : IsIdempotentElem f := by
    show f * f = f
    rw [← map_mul, hu₁_idem]
  have hg_idem : IsIdempotentElem g := by
    show g * g = g
    rw [← map_mul, hu₂_idem]
  have hfg : f * g = 0 := by
    rw [← map_mul, hu₁₂_zero, map_zero]
  have hgf : g * f = 0 := by
    rw [mul_comm, hfg]
  have hefg : Ideal.Quotient.mk finSuppIdeal u = f + g := by
    rw [← map_add, hu_sum]
  have hf_ne : f ≠ 0 := by
    intro h0
    have hfin : Set.Finite { n : ℕ | u₁ n ≠ 0 } := (Ideal.Quotient.eq_zero_iff_mem).mp h0
    have heq : { n : ℕ | u₁ n ≠ 0 } = S₁ := by
      ext n
      simp [u₁]
    rw [heq] at hfin
    exact hS₁_inf hfin
  have hg_ne : g ≠ 0 := by
    intro h0
    have hfin : Set.Finite { n : ℕ | u₂ n ≠ 0 } := (Ideal.Quotient.eq_zero_iff_mem).mp h0
    have heq : { n : ℕ | u₂ n ≠ 0 } = S₂ := by
      ext n
      simp [u₂]
    rw [heq] at hfin
    exact hS₂_inf hfin
  rcases hprim f g hf_idem hg_idem hfg hgf hefg with hf0 | hg0
  · exact hf_ne hf0
  · exact hg_ne hg0

private lemma main_proof : ¬ ∀ (R : Type) [CommRing R] (a : R),
    (∀ e : R, IsPrimitiveIdempotent e → e * a = 0) → a = 0 := by
  intro h
  have h1 : (1 : Q) = 0 := h Q 1 (fun e he => absurd he (no_primitive_idempotent e))
  exact one_ne_zero_Q h1

end OMA.Proof_mo_227785

theorem OMA.solution : type_of% @OMA.S_mo_227785.main :=
  OMA.Proof_mo_227785.main_proof
