import OMAStatements.S_mo_191450
import Mathlib

open Polynomial

namespace OMA.P191450

theorem exL (n d : ℕ) (ω η : Fin n → ℂ) : ∃ L : degreeLT ℂ (d + 1) →ₗ[ℂ] (Fin n → ℂ),
    ∀ p i, L p i = (derivative (p : ℂ[X])).eval (ω i) - η i * (p : ℂ[X]).eval (ω i) :=
  ⟨{ toFun := fun p i => (derivative (p : ℂ[X])).eval (ω i) - η i * (p : ℂ[X]).eval (ω i)
     map_add' := fun p q => by
       ext i
       simp only [Submodule.coe_add, derivative_add, eval_add, Pi.add_apply]
       ring
     map_smul' := fun c p => by
       ext i
       simp only [Submodule.coe_smul, derivative_smul, eval_smul, smul_eq_mul, Pi.smul_apply,
         RingHom.id_apply]
       ring }, fun p i => rfl⟩

theorem Z_eq (n d : ℕ) (ω η : Fin n → ℂ) (L : degreeLT ℂ (d + 1) →ₗ[ℂ] (Fin n → ℂ))
    (L_apply : ∀ p i, L p i = (derivative (p : ℂ[X])).eval (ω i) - η i * (p : ℂ[X]).eval (ω i)) :
    OMA.S_mo_191450.Z n d ω η = (LinearMap.ker L).map (degreeLT ℂ (d + 1)).subtype := by
  ext p
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply]
  constructor
  · rintro ⟨hp, hp'⟩
    have hmem : p ∈ degreeLT ℂ (d + 1) := by
      rw [mem_degreeLT]
      by_cases h0 : p = 0
      · rw [h0, degree_zero]
        exact WithBot.bot_lt_coe _
      · exact (natDegree_lt_iff_degree_lt h0).mp (by omega)
    refine ⟨⟨p, hmem⟩, ?_, rfl⟩
    ext i
    rw [L_apply, Pi.zero_apply]
    show eval (ω i) (derivative p) - η i * eval (ω i) p = 0
    rw [hp' i]
    ring
  · rintro ⟨⟨q, hq⟩, hk, rfl⟩
    have hdeg : q.natDegree ≤ d := by
      rw [mem_degreeLT] at hq
      by_cases h0 : q = 0
      · rw [h0, natDegree_zero]
        exact Nat.zero_le _
      · have := (natDegree_lt_iff_degree_lt h0).mpr hq
        omega
    refine ⟨hdeg, fun i => ?_⟩
    have := congrFun hk i
    rw [L_apply, Pi.zero_apply] at this
    exact sub_eq_zero.mp this

theorem dsq (a : ℂ) (R : ℂ[X]) :
    eval a ((X - C a) ^ 2 * R) = 0 ∧ eval a (derivative ((X - C a) ^ 2 * R)) = 0 := by
  constructor
  · simp
  · simp [derivative_mul, derivative_pow]

theorem surj (n d : ℕ) (ω η : Fin n → ℂ) (hω : Function.Injective ω) (hd : 2 * n - 1 ≤ d)
    (L : degreeLT ℂ (d + 1) →ₗ[ℂ] (Fin n → ℂ))
    (L_apply : ∀ p i, L p i = (derivative (p : ℂ[X])).eval (ω i) - η i * (p : ℂ[X]).eval (ω i)) :
    Function.Surjective L := by
  classical
  let P : Fin n → ℂ[X] := fun j => ∏ i ∈ Finset.univ.erase j, (X - C (ω i)) ^ 2
  let q : Fin n → ℂ[X] := fun j => (X - C (ω j)) * P j
  have hPdeg : ∀ j, (P j).natDegree ≤ 2 * (n - 1) := by
    intro j
    refine (natDegree_prod_le _ _).trans ?_
    have h1 : ∀ i ∈ Finset.univ.erase j, ((X - C (ω i)) ^ 2 : ℂ[X]).natDegree ≤ 2 := by
      intro i _
      refine natDegree_pow_le.trans ?_
      rw [natDegree_X_sub_C]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  have hqdeg : ∀ j, q j ∈ degreeLT ℂ (d + 1) := by
    intro j
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact Fin.elim0 j)
    have : (q j).natDegree ≤ d := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_sub_C]
      have := hPdeg j
      omega
    rw [mem_degreeLT]
    by_cases h0 : q j = 0
    · rw [h0, degree_zero]
      exact WithBot.bot_lt_coe _
    · exact (natDegree_lt_iff_degree_lt h0).mp (by omega)
  have hqeval : ∀ i j, eval (ω i) (q j) = 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [q]
    · have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      simp only [q, P, eval_mul, eval_prod]
      rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
  have hqder : ∀ i j, i ≠ j → eval (ω i) (derivative (q j)) = 0 := by
    intro i j hij
    have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have e : q j = (X - C (ω i)) ^ 2 *
        ((X - C (ω j)) * ∏ l ∈ (Finset.univ.erase j).erase i, (X - C (ω l)) ^ 2) := by
      simp only [q, P]
      rw [← Finset.mul_prod_erase _ (fun l => (X - C (ω l)) ^ 2) hmem]
      ring
    rw [e]
    exact (dsq (ω i) _).2
  have hqdiag : ∀ j, eval (ω j) (derivative (q j)) = eval (ω j) (P j) := by
    intro j
    simp [q, derivative_mul]
  have hPne : ∀ j, eval (ω j) (P j) ≠ 0 := by
    intro j
    simp only [P, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    apply pow_ne_zero
    rw [sub_ne_zero]
    intro h
    exact (Finset.mem_erase.mp hi).1 (hω h).symm
  have hL : ∀ j, L ⟨q j, hqdeg j⟩ = Pi.single j (eval (ω j) (P j)) := by
    intro j
    ext i
    rw [L_apply]
    show eval (ω i) (derivative (q j)) - η i * eval (ω i) (q j) = _
    rw [hqeval i j, mul_zero, sub_zero]
    by_cases hij : i = j
    · subst hij
      rw [hqdiag, Pi.single_eq_same]
    · rw [hqder i j hij, Pi.single_eq_of_ne hij]
  intro y
  refine ⟨∑ j, (y j / eval (ω j) (P j)) • (⟨q j, hqdeg j⟩ : degreeLT ℂ (d + 1)), ?_⟩
  rw [map_sum]
  simp only [map_smul, hL]
  conv_rhs => rw [← Finset.univ_sum_single y]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Pi.single_smul, smul_eq_mul, div_mul_cancel₀ _ (hPne j)]

end OMA.P191450

theorem OMA.solution : type_of% @OMA.S_mo_191450.main := by
  intro n d ω η hω hd
  obtain ⟨L, hL⟩ := OMA.P191450.exL n d ω η
  rw [OMA.P191450.Z_eq n d ω η L hL, ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (Submodule.injective_subtype _) _)]
  have hr := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr (OMA.P191450.surj n d ω η hω hd L hL), finrank_top,
    Module.finrank_fin_fun, LinearEquiv.finrank_eq (degreeLTEquiv ℂ (d + 1)),
    Module.finrank_fin_fun] at hr
  omega
