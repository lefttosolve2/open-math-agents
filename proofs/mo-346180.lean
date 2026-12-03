import OMAStatements.S_mo_346180
import Mathlib

namespace OMA.X_mo_346180
open Set MvPolynomial

theorem part1 {R : Type*} [CommRing R] (I : Ideal R) (Q : Finset (Ideal R)) (f : R)
    (hQ : Q.inf id = I) (hprim : ∀ J ∈ Q, J.IsPrimary) (g : R) :
    (∃ n : ℕ, f ^ n * g ∈ I) ↔ ∀ J ∈ Q, f ∉ J.radical → g ∈ J := by
  classical
  constructor
  · rintro ⟨n, hn⟩ J hJ hfJ
    have hIJ : I ≤ J := by rw [← hQ]; exact Finset.inf_le hJ
    rcases (Ideal.isPrimary_iff.mp (hprim J hJ)).2 (x := g) (y := f ^ n)
      (by rw [mul_comm]; exact hIJ hn) with h | h
    · exact h
    · exact absurd (Ideal.mem_radical_of_pow_mem h) hfJ
  · intro h
    let m : Ideal R → ℕ := fun J => if hf : f ∈ J.radical then Classical.choose hf else 0
    refine ⟨∑ J ∈ Q, m J, ?_⟩
    rw [← hQ, Submodule.mem_finsetInf]
    intro J hJ
    by_cases hf : f ∈ J.radical
    · have hm : f ^ m J ∈ J := by
        simp only [m, dif_pos hf]; exact Classical.choose_spec hf
      have hle : m J ≤ ∑ J ∈ Q, m J := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hJ
      rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
      exact Ideal.mul_mem_right _ _ hm
    · exact Ideal.mul_mem_left _ _ (h J hJ hf)

theorem part2 {k σ : Type*} [Field k] [IsAlgClosed k] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) :
    zeroLocus k (vanishingIdeal k (zeroLocus k I \ {x | aeval x f = 0})) =
      {x : σ → k | ∀ g : MvPolynomial σ k, (∃ n : ℕ, f ^ n * g ∈ I) → aeval x g = 0} := by
  ext x
  rw [mem_zeroLocus_iff, Set.mem_ofPred_eq]
  constructor
  · rintro hx g ⟨n, hn⟩
    apply hx
    rw [mem_vanishingIdeal_iff]
    rintro y ⟨hyI, hyf⟩
    have h1 := (mem_zeroLocus_iff.mp hyI) _ hn
    rw [map_mul, map_pow] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hyf)
  · intro hx h hh
    rw [mem_vanishingIdeal_iff] at hh
    have hmem : h * f ∈ vanishingIdeal k (zeroLocus k I) := by
      rw [mem_vanishingIdeal_iff]
      intro y hy
      rw [map_mul]
      by_cases hf : aeval y f = 0
      · rw [hf, mul_zero]
      · rw [hh y ⟨hy, hf⟩, zero_mul]
    rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
    obtain ⟨m, hm⟩ := hmem
    have h2 := hx (h ^ m) ⟨m, by rw [← mul_pow, mul_comm]; exact hm⟩
    rw [map_pow] at h2
    exact eq_zero_of_pow_eq_zero h2

end OMA.X_mo_346180

theorem OMA.solution : type_of% @OMA.S_mo_346180.main :=
  ⟨fun I Q f hQ hprim g => OMA.X_mo_346180.part1 I Q f hQ hprim g,
   fun I f => OMA.X_mo_346180.part2 I f⟩
