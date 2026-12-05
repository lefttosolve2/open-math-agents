import OMAReductions.R_arxiv_2111_10976_R1
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nullstellensatz

open MvPolynomial

namespace A2111

noncomputable def φ (F : Type) [Field F] (m j : ℕ) :
    MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F :=
  aeval (fun i => if i.val < j then 0 else X i)

lemma φ_comp (F : Type) [Field F] (m j : ℕ) :
    (φ F m (j + 1)).comp (φ F m j) = φ F m (j + 1) := by
  refine algHom_ext (fun i => ?_)
  rw [AlgHom.comp_apply]
  unfold φ
  rw [aeval_X]
  by_cases h : i.val < j
  · rw [if_pos h, map_zero, aeval_X, if_pos (by omega : i.val < j + 1)]
  · rw [if_neg h]

noncomputable def P (F : Type) [Field F] (m j : ℕ) : Ideal (MvPolynomial (Fin m) F) :=
  RingHom.ker (φ F m j)

instance P_prime (F : Type) [Field F] (m j : ℕ) : (P F m j).IsPrime := by
  unfold P
  exact RingHom.ker_isPrime _

lemma P_lt (F : Type) [Field F] (m j : ℕ) (hj : j < m) : P F m j < P F m (j + 1) := by
  refine lt_of_le_of_ne ?_ ?_
  · intro p hp
    unfold P at hp ⊢
    rw [RingHom.mem_ker] at hp ⊢
    rw [← φ_comp, AlgHom.comp_apply, hp, map_zero]
  · intro h
    have h1 : (X ⟨j, hj⟩ : MvPolynomial (Fin m) F) ∈ P F m (j + 1) := by
      unfold P φ
      rw [RingHom.mem_ker, aeval_X, if_pos]
      exact Nat.lt_succ_self j
    rw [← h] at h1
    unfold P φ at h1
    rw [RingHom.mem_ker, aeval_X, if_neg (lt_irrefl j)] at h1
    exact X_ne_zero _ h1

lemma le_height (F : Type) [Field F] (m : ℕ) : ∀ j, j ≤ m → (j : ℕ∞) ≤ (P F m j).height := by
  intro j
  induction j with
  | zero => intro _; exact zero_le
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (P_lt F m j (by omega))
    push_cast
    exact le_trans (by gcongr) h2

end A2111

theorem OMA.solution : OMA.R_arxiv_2111_10976_R1.H2 := by
  classical
  intro F _ hF m k f e he hh hkm
  by_contra hc
  set I : Ideal (MvPolynomial (Fin m) F) := Ideal.span (Set.range f) with hI
  have hf0 : ∀ i, eval (0 : Fin m → F) (f i) = 0 := by
    intro i
    rw [eval_zero, constantCoeff_eq]
    refine (hh i).coeff_eq_zero ?_
    rw [map_zero]
    exact (he i).ne
  have hZ : zeroLocus F I = {0} := by
    ext x
    rw [mem_zeroLocus_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hx0
      refine hc ⟨x, hx0, fun i => ?_⟩
      have := hx (f i) (Ideal.subset_span ⟨i, rfl⟩)
      rwa [aeval_eq_eval] at this
    · rintro rfl p hp
      rw [aeval_eq_eval]
      have : I ≤ RingHom.ker (eval (0 : Fin m → F)) := by
        rw [hI, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hf0 i
      exact this hp
  set M : Ideal (MvPolynomial (Fin m) F) := vanishingIdeal F {(0 : Fin m → F)} with hM
  have hMmax : M.IsMaximal := by
    rw [hM]
    infer_instance
  have hrad : I.radical = M := by
    rw [hM, ← hZ, vanishingIdeal_zeroLocus_eq_radical]
  have hmin : M ∈ I.minimalPrimes := by
    refine ⟨⟨hMmax.isPrime, hrad ▸ Ideal.le_radical⟩, ?_⟩
    rintro J ⟨hJ, hIJ⟩ _
    rw [← hrad]
    exact hJ.radical_le_iff.mpr hIJ
  have hmin' : M ∈ (Ideal.span ((Finset.univ.image f : Finset _) : Set _)).minimalPrimes := by
    rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hht := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin'
  have hcard : (Finset.univ.image f).card ≤ k :=
    Finset.card_image_le.trans (by simp)
  have hPM : A2111.P F m m ≤ M := by
    intro p hp
    rw [hM, mem_vanishingIdeal_singleton_iff]
    unfold A2111.P A2111.φ at hp
    rw [RingHom.mem_ker] at hp
    have e0 : (aeval (R := F) (fun i : Fin m => if i.val < m then (0 : MvPolynomial (Fin m) F) else X i))
        = aeval (R := F) (fun _ : Fin m => (0 : MvPolynomial (Fin m) F)) := by
      congr 1
      funext i
      rw [if_pos i.isLt]
    rw [e0] at hp
    have := congrArg (eval (0 : Fin m → F)) hp
    rw [map_zero] at this
    rw [aeval_eq_eval]
    have e1 : ∀ q : MvPolynomial (Fin m) F,
        eval (0 : Fin m → F) (aeval (R := F) (fun _ : Fin m => (0 : MvPolynomial (Fin m) F)) q)
          = eval (0 : Fin m → F) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp
    rw [← e1]
    exact this

  have h1 := A2111.le_height F m m le_rfl
  have h2 := h1.trans ((Ideal.height_mono hPM).trans hht)
  have h3 : m ≤ (Finset.univ.image f).card := by exact_mod_cast h2
  omega
