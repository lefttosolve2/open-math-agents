import OMAStatements.S_arxiv_1806_11024
import Mathlib


namespace OMA.P_arxiv_1806_11024
open TensorProduct

theorem leib {k R : Type} [CommRing k] [CommRing R] [Algebra k R] (σ : R →ₐ[k] R)
    (f g : R) (n : ℕ) :
    (fun h => σ h - h)^[n] (f * g) = ∑ i ∈ Finset.range (n + 1),
      n.choose i • ((fun h => σ h - h)^[i] f * (⇑σ)^[i] ((fun h => σ h - h)^[n - i] g)) := by
  set D : R → R := fun h => σ h - h with hD
  let Δ : Module.End k R := σ.toLinearMap - 1
  have hΔ : ∀ x, Δ x = D x := fun x => rfl
  let A : Module.End k (R ⊗[k] R) := TensorProduct.map Δ σ.toLinearMap
  let B : Module.End k (R ⊗[k] R) := TensorProduct.map 1 Δ
  let M : R ⊗[k] R →ₗ[k] R := LinearMap.mul' k R
  have key : ∀ u, D (M u) = M (A u + B u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp [hD]
    | tmul x y =>
      simp only [M, A, B, LinearMap.mul'_apply, map_tmul, hΔ, hD, map_mul]
      simp
      ring
    | add u v hu hv =>
      simp only [map_add] at *
      rw [show D (M u + M v) = D (M u) + D (M v) by simp only [hD, map_add]; abel, hu, hv]
      abel
  have hit : ∀ n u, D^[n] (M u) = M (((A + B) ^ n) u) := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      rw [Function.iterate_succ_apply', ih, key, pow_succ', Module.End.mul_apply]
      rfl
  have hA : ∀ i x y, (A ^ i) (x ⊗ₜ y) = D^[i] x ⊗ₜ (⇑σ)^[i] y := by
    intro i
    induction i with
    | zero => intro x y; simp
    | succ i ih =>
      intro x y
      rw [pow_succ', Module.End.mul_apply, ih]
      simp only [A, map_tmul, hΔ, Function.iterate_succ_apply']
      rfl
  have hB : ∀ i x y, (B ^ i) (x ⊗ₜ y) = x ⊗ₜ D^[i] y := by
    intro i
    induction i with
    | zero => intro x y; simp
    | succ i ih =>
      intro x y
      rw [pow_succ', Module.End.mul_apply, ih]
      simp only [B, map_tmul, hΔ, Function.iterate_succ_apply']
      rfl
  have hc : Commute A B := by
    show A * B = B * A
    apply TensorProduct.ext'
    intro x y
    simp only [Module.End.mul_apply, A, B, map_tmul, hΔ, hD]
    simp
  have := hit n (f ⊗ₜ g)
  rw [hc.add_pow n] at this
  rw [show f * g = M (f ⊗ₜ g) from rfl, this]
  simp only [LinearMap.sum_apply, map_sum, Module.End.mul_apply,
    Module.End.natCast_apply, map_nsmul, hB, hA]
  rfl


theorem high {R : Type} [AddGroup R] (D : R → R) (hD0 : D 0 = 0) (f : R) (d : ℕ)
    (hd : D^[d] f = 0) (i : ℕ) (hi : d ≤ i) : D^[i] f = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm, Function.iterate_add_apply, hd, Function.iterate_fixed hD0]

end OMA.P_arxiv_1806_11024

open OMA.P_arxiv_1806_11024 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_11024.main := by
  intro p _ k _ _ m σ f g d e hf hg hd he hp
  set D : MvPolynomial (Fin m) k → MvPolynomial (Fin m) k := fun h => σ h - h with hDdef
  have L : ∀ n, D^[n] (f * g) = ∑ i ∈ Finset.range (n + 1),
      n.choose i • (D^[i] f * (⇑σ)^[i] (D^[n - i] g)) := fun n => leib σ.toAlgHom f g n
  have hD0 : D 0 = 0 := by simp [hDdef]
  have hS0 : ∀ j, (⇑σ)^[j] 0 = 0 := fun j => Function.iterate_fixed (map_zero σ) j
  have hf1 := high D hD0 f d hd.1.2
  have hg1 := high D hD0 g e he.1.2
  have d0 := hd.1.1
  have e0 := he.1.1
  have lowf : D^[d - 1] f ≠ 0 := by
    intro h
    by_cases h0 : d - 1 = 0
    · rw [h0] at h; exact hf h
    · have := hd.2 ⟨Nat.pos_of_ne_zero h0, h⟩; omega
  have lowg : D^[e - 1] g ≠ 0 := by
    intro h
    by_cases h0 : e - 1 = 0
    · rw [h0] at h; exact hg h
    · have := he.2 ⟨Nat.pos_of_ne_zero h0, h⟩; omega
  constructor
  · refine ⟨by omega, ?_⟩
    rw [L]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hi' : d ≤ i
    · rw [hf1 i hi', zero_mul, smul_zero]
    · rw [Finset.mem_range] at hi
      rw [hg1 (d + e - 1 - i) (by omega), hS0, mul_zero, smul_zero]
  · rintro j ⟨hj0, hj⟩
    by_contra hlt
    push Not at hlt
    have hz : D^[d + e - 2] (f * g) = 0 := by
      have : d + e - 2 = (d + e - 2 - j) + j := by omega
      rw [this, Function.iterate_add_apply, hj, Function.iterate_fixed hD0]
    rw [L, Finset.sum_eq_single (d - 1)] at hz
    · have hc : ((d + e - 2).choose (d - 1) : k) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff k p]
        intro hdvd
        have h1 : (d + e - 2).choose (d - 1) ∣ (d + e - 2).factorial :=
          Dvd.intro ((d - 1).factorial * (d + e - 2 - (d - 1)).factorial)
            (by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega)])
        have h2 := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).1 (dvd_trans hdvd h1)
        omega
      rw [← Nat.cast_smul_eq_nsmul k] at hz
      have e1 : d + e - 2 - (d - 1) = e - 1 := by omega
      rw [e1] at hz
      refine smul_ne_zero hc (mul_ne_zero lowf ?_) hz
      intro h
      apply lowg
      exact (σ.injective.iterate (d - 1)) (h.trans (hS0 _).symm)
    · intro i hi hne
      rw [Finset.mem_range] at hi
      by_cases hi' : d ≤ i
      · rw [hf1 i hi', zero_mul, smul_zero]
      · rw [hg1 (d + e - 2 - i) (by omega), hS0, mul_zero, smul_zero]
    · intro h; rw [Finset.mem_range] at h; omega
