import OMAStatements.S_arxiv_2005_07736
import Mathlib

open OMA.S_arxiv_2005_07736

private lemma aux (A : Matrix (Fin 4) (Fin 4) ℤ) (p k : ℕ) (hp : p.Prime)
    (hk : k ≤ p) (hn : (A-1)^k = 0) : (A^p).map (Int.cast : ℤ → ZMod p) = 1 := by
  let f := (Int.castRingHom (ZMod p)).mapMatrix (m := Fin 4)
  change f (A^p) = 1
  let B := f (A-1)
  have hb : B^p = 0 := by
    change (f (A-1))^p = 0
    rw [← map_pow, pow_eq_zero_of_le hk hn, map_zero]
  have he : f A = B + 1 := by simp [B, map_sub]
  rw [map_pow, he, (Commute.one_right B).add_pow]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hne
    have hl := Finset.mem_range.mp hi
    by_cases hip : i = p
    · simp [hip, hb]
    · obtain ⟨c,hc⟩ := hp.dvd_choose (by omega : i < p) (by omega : p-i < p) (le_refl p)
      have hz : (p : Matrix (Fin 4) (Fin 4) (ZMod p)) = 0 := by
        ext a b
        simp [Matrix.natCast_apply, Matrix.one_apply]
      simp [hc, Nat.cast_mul, hz]
  · simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07736.main := by
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_⟩
  · intro p hp h2 h3
    have := hp.two_le
    exact aux M0 p 4 hp (by omega) (by decide +kernel)
  · intro p hp
    exact aux M1 p 2 hp hp.two_le (by decide +kernel)
