import OMAReductions.R_arxiv_2111_10976_R1
import Mathlib

/-!
Projective dimension theorem: over an algebraically closed field, `k` homogeneous polynomials of
positive degree in `m > k` variables have a common nonzero zero.

Proof: let `I = span (range f)` and `M = ker (eval 0)`.  Then `I ≤ M`, so there is a minimal prime
`P` of `I` below `M`; Krull's height theorem gives `ht P ≤ k`.  If the only common zero were `0`,
the Nullstellensatz would give `M ≤ √I ≤ P`, hence `P = M`.  But `ht M ≥ m` via the explicit chain
of primes `ker (X i ↦ if i < j then 0 else X i)`, `j = 0, …, m`.
-/

namespace OMA.Sol_arxiv_2111_10976_R1_H2

open MvPolynomial

variable {F : Type} [Field F] {m : ℕ}

/-- Kill the first `j` variables. -/
noncomputable def φ (F : Type) [Field F] (m j : ℕ) :
    MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F :=
  aeval (fun i : Fin m => if (i : ℕ) < j then 0 else X i)

lemma eval_zero_φ (j : ℕ) (p : MvPolynomial (Fin m) F) :
    eval (0 : Fin m → F) (φ F m j p) = eval 0 p := by
  have h : ((aeval (0 : Fin m → F) : MvPolynomial (Fin m) F →ₐ[F] F).comp (φ F m j)) =
      aeval (0 : Fin m → F) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [φ, AlgHom.comp_apply, aeval_X]
    split_ifs <;> simp
  have := congrArg (fun g => g p) h
  simpa [aeval_eq_eval] using this

lemma φ_succ_φ (j : ℕ) (p : MvPolynomial (Fin m) F) :
    φ F m (j + 1) (φ F m j p) = φ F m (j + 1) p := by
  have h : ((φ F m (j + 1)).comp (φ F m j)) = φ F m (j + 1) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [φ, AlgHom.comp_apply, aeval_X]
    by_cases h1 : (i : ℕ) < j
    · have h2 : (i : ℕ) < j + 1 := by omega
      simp [h1, h2]
    · simp [h1]
  exact congrArg (fun g => g p) h

instance ker_isPrime (j : ℕ) : (RingHom.ker (φ F m j).toRingHom).IsPrime :=
  RingHom.ker_isPrime _

lemma ker_lt (j : ℕ) (hj : j < m) :
    RingHom.ker (φ F m j).toRingHom < RingHom.ker (φ F m (j + 1)).toRingHom := by
  refine lt_of_le_of_ne ?_ ?_
  · intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    have hp' : φ F m j p = 0 := hp
    show φ F m (j + 1) p = 0
    rw [← φ_succ_φ, hp', map_zero]
  · intro h
    have h1 : (X ⟨j, hj⟩ : MvPolynomial (Fin m) F) ∈ RingHom.ker (φ F m (j + 1)).toRingHom := by
      rw [RingHom.mem_ker]
      show φ F m (j + 1) (X ⟨j, hj⟩) = 0
      simp [φ]
    rw [← h, RingHom.mem_ker] at h1
    have h2 : φ F m j (X ⟨j, hj⟩) = 0 := h1
    simp [φ] at h2

lemma le_height_ker (j : ℕ) (hj : j ≤ m) :
    (j : ℕ∞) ≤ (RingHom.ker (φ F m j).toRingHom).height := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := Ideal.height_add_one_le_of_lt_of_isPrime (ker_lt (F := F) (m := m) j (by omega))
    refine le_trans ?_ this
    push_cast
    gcongr
    exact ih (by omega)

lemma le_height_origin :
    (m : ℕ∞) ≤ (RingHom.ker (eval (0 : Fin m → F))).height := by
  refine (le_height_ker (F := F) m le_rfl).trans (Ideal.height_mono ?_)
  intro p hp
  rw [RingHom.mem_ker] at hp ⊢
  have hp' : φ F m m p = 0 := hp
  rw [← eval_zero_φ m p, hp', map_zero]

end OMA.Sol_arxiv_2111_10976_R1_H2

open OMA.Sol_arxiv_2111_10976_R1_H2 MvPolynomial in
theorem OMA.solution : OMA.R_arxiv_2111_10976_R1.H2 := by
  intro F _ hF m k f e he hf hkm
  have : IsAlgClosed F := hF
  by_contra hcon
  push Not at hcon
  classical
  set M : Ideal (MvPolynomial (Fin m) F) := RingHom.ker (eval (0 : Fin m → F)) with hM
  have hMp : M.IsPrime := RingHom.ker_isPrime _
  set s : Finset (MvPolynomial (Fin m) F) := Finset.univ.image f with hs
  set I : Ideal (MvPolynomial (Fin m) F) := Ideal.span (s : Set (MvPolynomial (Fin m) F)) with hI
  have hfI : ∀ i, f i ∈ I := fun i =>
    Ideal.subset_span (by simp [hs])
  have hIM : I ≤ M := by
    rw [hI, Ideal.span_le]
    intro p hp
    simp only [hs, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp
    obtain ⟨i, rfl⟩ := hp
    show f i ∈ RingHom.ker (eval (0 : Fin m → F))
    rw [RingHom.mem_ker, eval_zero, constantCoeff_eq]
    apply (hf i).coeff_eq_zero
    simp
    exact (he i).ne
  obtain ⟨P, hPmin, hPM⟩ := Ideal.exists_minimalPrimes_le hIM
  have hPp : P.IsPrime := hPmin.1.1
  have hIP : I ≤ P := hPmin.1.2
  have hPk : P.height ≤ k := by
    refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hPmin).trans ?_
    have : s.card ≤ k := by
      simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := f))
    exact_mod_cast this
  have hMP : M ≤ P := by
    have hrad : M ≤ I.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := F)]
      intro p hp
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [mem_zeroLocus_iff] at hx
      have hx0 : x = 0 := by
        by_contra hne
        obtain ⟨i, hi⟩ := hcon x hne
        exact hi (by simpa [aeval_eq_eval] using hx (f i) (hfI i))
      subst hx0
      have : eval (0 : Fin m → F) p = 0 := hp
      simpa [aeval_eq_eval] using this
    exact hrad.trans (hPp.radical_le_iff.mpr hIP)
  have hEq : P = M := le_antisymm hPM hMP
  have h1 : (m : ℕ∞) ≤ M.height := le_height_origin
  rw [← hEq] at h1
  have h2 : (m : ℕ∞) ≤ k := h1.trans hPk
  have h3 : m ≤ k := by exact_mod_cast h2
  omega
