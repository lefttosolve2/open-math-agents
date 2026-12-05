import OMAStatements.S_mo_157690
import Mathlib

/-!
Direct computation with the derivations: the derivatives of the quadric are `2 * x i` and `2`,
which gives the commutator of the Laplacian with multiplication by the quadric, and the commutator
of the Laplacian with the Euler operator. At the critical weight `2 - n / 2` the Euler equation
for `g` (obtained by cancelling the regular quadric) makes the commutator term vanish.
-/

open OMA.S_mo_157690 in
theorem OMA.solution : type_of% @OMA.S_mo_157690.main := by
  intro n A _ _ x D hD hcomm hreg
  have hDq : ∀ i, D i (quadric x) = 2 * x i := by
    intro i
    simp only [quadric, map_sum, Derivation.leibniz, smul_eq_mul, hD, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Fintype.sum_ite_eq]
    ring
  have hDDq : ∀ i, D i (D i (quadric x)) = 2 := by
    intro i
    rw [hDq, two_mul, map_add, hD, if_pos rfl, one_add_one_eq_two]
  have hkey : ∀ (g : A) (i : Fin n),
      D i (D i (quadric x * g)) = 2 * g + 4 * (x i * D i g) + quadric x * D i (D i g) := by
    intro g i
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.leibniz,
      Derivation.leibniz, hDDq, hDq]
    simp only [smul_eq_mul]
    ring
  have hP1 : ∀ g, laplacian D (quadric x * g) - quadric x * laplacian D g =
      2 * (n : A) * g + 4 * euler x D g := by
    intro g
    simp only [laplacian, euler, hkey, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hLsmul : ∀ (w : ℂ) (f : A), laplacian D (w • f) = w • laplacian D f := by
    intro w f
    simp only [laplacian, Derivation.map_smul, Finset.smul_sum]
  have hLsub : ∀ f h : A, laplacian D (f - h) = laplacian D f - laplacian D h := by
    intro f h
    simp only [laplacian, map_sub, Finset.sum_sub_distrib]
  have hterm : ∀ (f : A) (i j : Fin n), D i (D i (x j * D j f)) =
      x j * D j (D i (D i f)) + (if i = j then 2 * D i (D i f) else 0) := by
    intro f i j
    rw [hcomm j i (D i f), hcomm j i f]
    by_cases hij : i = j
    · subst hij
      simp [Derivation.leibniz, hD]
      ring
    · simp [Derivation.leibniz, hD, hij]
  have hcommLE : ∀ f, laplacian D (euler x D f) = euler x D (laplacian D f) + 2 * laplacian D f := by
    intro f
    simp only [laplacian, euler, map_sum, hterm, Finset.sum_add_distrib, Finset.mul_sum,
      Fintype.sum_ite_eq]
    rw [Finset.sum_comm]
  have hEq : ∀ g, euler x D (quadric x * g) = 2 * quadric x * g + quadric x * euler x D g := by
    intro g
    have h2 : ∑ i, x i * (g * (2 * x i)) = 2 * quadric x * g := by
      simp only [quadric, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : euler x D (quadric x * g) =
        ∑ i, (quadric x * (x i * D i g) + x i * (g * (2 * x i))) := by
      simp only [euler, Derivation.leibniz, smul_eq_mul, hDq]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3, Finset.sum_add_distrib, h2, euler, Finset.mul_sum]
    exact add_comm _ _
  have hEsub : ∀ f h : A, euler x D (f - h) = euler x D f - euler x D h := by
    intro f h
    simp only [euler, map_sub, mul_sub, Finset.sum_sub_distrib]
  refine ⟨hP1, ?_, ?_⟩
  · intro w f hf
    have h1 := hcommLE f
    rw [hf, hLsmul] at h1
    rw [sub_smul, h1, two_smul, two_mul]
    abel
  · intro f h hf hh hfh
    obtain ⟨g, hg⟩ := hfh
    have h1 : euler x D (quadric x * g) = (2 - (n : ℂ) / 2) • (quadric x * g) := by
      rw [← hg, hEsub, hf, hh, smul_sub]
    rw [hEq, ← mul_smul_comm] at h1
    have hEg : euler x D g = (2 - (n : ℂ) / 2) • g - 2 * g := by
      have h4 : quadric x * (euler x D g - ((2 - (n : ℂ) / 2) • g - 2 * g)) = 0 := by
        rw [mul_sub, mul_sub, ← h1]
        ring
      exact sub_eq_zero.mp (hreg _ h4)
    have hw : (4 : A) * ((2 - (n : ℂ) / 2) • g) = 8 * g - 2 * (n : A) * g := by
      rw [show (4 : A) * ((2 - (n : ℂ) / 2) • g) = ((4 : ℂ) * (2 - (n : ℂ) / 2)) • g by
        rw [mul_smul, Algebra.smul_def (4 : ℂ), map_ofNat]]
      have h6 : (4 : ℂ) * (2 - (n : ℂ) / 2) = 8 - 2 * (n : ℂ) := by ring
      rw [h6, Algebra.smul_def, map_sub, map_mul, map_ofNat, map_ofNat, map_natCast]
      ring
    refine ⟨laplacian D g, ?_⟩
    have h5 := hP1 g
    rw [hEg, mul_sub, hw] at h5
    rw [← hLsub, hg]
    linear_combination h5
