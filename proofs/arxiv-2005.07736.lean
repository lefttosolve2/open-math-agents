import OMAStatements.S_arxiv_2005_07736
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07736.main := by
  have hN0 : (OMA.S_arxiv_2005_07736.M0 - 1) ^ 4 = 0 := by decide +kernel
  have hN1 : (OMA.S_arxiv_2005_07736.M1 - 1) ^ 2 = 0 := by decide +kernel
  have gen : ∀ (p : ℕ) (hp : p.Prime) (M : Matrix (Fin 4) (Fin 4) ℤ) (k : ℕ),
      (M - 1) ^ k = 0 → k ≤ p → (M ^ p).map (Int.cast : ℤ → ZMod p) = 1 := by
    intro p hp M k hk hkp
    have := Fact.mk hp
    let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
    have e : (M ^ p).map (Int.cast : ℤ → ZMod p) = (f.mapMatrix M) ^ p := by
      rw [← map_pow]; rfl
    rw [e]
    have hM : f.mapMatrix M = 1 + f.mapMatrix (M - 1) := by rw [map_sub, map_one]; abel
    rw [hM, add_pow_char_of_commute p (Commute.one_left _), one_pow, ← map_pow]
    have : (M - 1) ^ p = 0 := by
      rw [← Nat.sub_add_cancel hkp, pow_add, hk, mul_zero]
    rw [this, map_zero, add_zero]
  refine ⟨fun p hp h2 h3 => gen p hp _ 4 hN0 ?_, by decide +kernel, by decide +kernel,
    fun p hp => gen p hp _ 2 hN1 hp.two_le⟩
  have := hp.two_le
  omega
