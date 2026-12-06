import OMAStatements.S_mo_262877
import Mathlib

/-!
# Proof for mo-262877: Self-adjoint symmetrization of Kasparov modules

Given an element `T` satisfying the algebraic Kasparov conditions relative to a `*`-closed
two-sided ideal `K` and `*`-closed set `𝒜`, set `S = (1 / 2 : ℂ) • (T + star T)` and
`D = (1 / 2 : ℂ) • (T - star T)`. Then `S = T - D`, `star S = S`, `D * a ∈ K`, and
`a * D ∈ K` (since `star a ∈ 𝒜` and `K` is `star`-closed). Expanding
`S * a - ε a • (a * S)` and `(S * S - 1) * a` in terms of `T` and `D` shows every term lies in `K`,
and `γ * star T * γ = star (γ * T * γ) = -star T` gives oddness `γ * S * γ = -S`.
-/

namespace OMA.P_mo_262877

open OMA.S_mo_262877

private lemma smul_mem_twoSided {R : Type} [Ring R] [Algebra ℂ R] (K : TwoSidedIdeal R)
    (c : ℂ) {x : R} (hx : x ∈ K) : c • x ∈ K := by
  rw [Algebra.smul_def]
  exact K.mul_mem_left (algebraMap ℂ R c) x hx

private lemma twoSided_sub_mem {R : Type} [Ring R] (K : TwoSidedIdeal R)
    {x y : R} (hx : x ∈ K) (hy : y ∈ K) : x - y ∈ K := by
  rw [sub_eq_add_neg]
  exact K.add_mem hx (K.neg_mem hy)

end OMA.P_mo_262877

/-- Complete proof of `OMA.S_mo_262877.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hKstar 𝒜 h𝒜star ε T hT
  open OMA.P_mo_262877 OMA.S_mo_262877 in
  let S : R := (1 / 2 : ℂ) • (T + star T)
  let D : R := (1 / 2 : ℂ) • (T - star T)
  have hSD : S = T - D := by
    refine eq_sub_of_add_eq ?_
    dsimp [S, D]
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ T, smul_smul]
    norm_num
  have hS_star : star S = S := by
    dsimp [S]
    rw [star_smul, star_add, star_star, add_comm]
    have hc : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hc]
  have hDa : ∀ a ∈ 𝒜, D * a ∈ K := by
    intro a ha
    have hmem : (T - star T) * a ∈ K := (hT a ha).2.2
    simpa [D, smul_mul_assoc] using smul_mem_twoSided K (1 / 2 : ℂ) hmem
  have haD : ∀ a ∈ 𝒜, a * D ∈ K := by
    intro a ha
    have hmem : (T - star T) * star a ∈ K := (hT (star a) (h𝒜star a ha)).2.2
    have hstar : star ((T - star T) * star a) ∈ K := hKstar _ hmem
    have heq : star ((T - star T) * star a) = -(a * (T - star T)) := by
      simp only [star_mul, star_sub, star_star]
      noncomm_ring
    rw [heq] at hstar
    have haT : a * (T - star T) ∈ K := by
      simpa using K.neg_mem hstar
    simpa [D, mul_smul_comm] using smul_mem_twoSided K (1 / 2 : ℂ) haT
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have h1 := (hT a ha).1
    have h2 := (hT a ha).2.1
    refine ⟨?_, ?_, ?_⟩
    · have hid : S * a - ε a • (a * S) =
          (T * a - ε a • (a * T)) - (D * a - ε a • (a * D)) := by
        rw [hSD]
        simp only [sub_mul, mul_sub, smul_sub]
        noncomm_ring
      rw [hid]
      exact twoSided_sub_mem K h1 (twoSided_sub_mem K (hDa a ha) (smul_mem_twoSided K (ε a) (haD a ha)))
    · have hid : (S * S - 1) * a =
          ((T * T - 1) * a - T * (D * a) - D * (T * a - ε a • (a * T))) -
            ε a • ((D * a) * T) + D * (D * a) := by
        rw [hSD]
        simp only [sub_mul, mul_sub, mul_smul_comm]
        noncomm_ring
      rw [hid]
      refine K.add_mem (twoSided_sub_mem K (twoSided_sub_mem K (twoSided_sub_mem K h2
        (K.mul_mem_left T _ (hDa a ha))) (K.mul_mem_left D _ h1))
        (smul_mem_twoSided K (ε a) (K.mul_mem_right _ T (hDa a ha))))
        (K.mul_mem_left D _ (hDa a ha))
    · rw [hS_star, sub_self, zero_mul]
      exact K.zero_mem
  · intro a ha
    have hTS : T - S = D := by rw [hSD]; abel
    rw [hTS]
    exact hDa a ha
  · intro γ _hγγ hγstar hodd
    have hodd_star : γ * star T * γ = -star T := by
      have h1 : star (γ * T * γ) = γ * star T * γ := by
        simp only [star_mul, hγstar, mul_assoc]
      rw [← h1, hodd, star_neg]
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hodd, hodd_star]
    rw [← neg_add, smul_neg]
