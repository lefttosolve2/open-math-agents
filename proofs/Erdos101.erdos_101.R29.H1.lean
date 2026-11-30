import OMAReductions.R_Erdos101_erdos_101_R29
import Mathlib

namespace OMA_Erdos101_R29_H1

open EuclideanGeometry MvPolynomial
open scoped Classical Finset BigOperators

private def monSet (d : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (d + 1)) ×ˢ (Finset.range (d + 1))).filter (fun ij => ij.1 + ij.2 ≤ d)

private lemma two_mul_card_monSet (d : ℕ) : 2 * (monSet d).card = (d + 1) * (d + 2) := by
  induction d with
  | zero => decide
  | succ d ih =>
    let diag : Finset (ℕ × ℕ) := (Finset.range (d + 2)).image (fun i => (i, d + 1 - i))
    have hdisj : Disjoint (monSet d) diag := by
      rw [Finset.disjoint_left]
      intro ij hij1 hij2
      have h1 : ij.1 + ij.2 ≤ d := (Finset.mem_filter.mp hij1).2
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hij2
      have hi' : i ≤ d + 1 := by have := Finset.mem_range.mp hi; omega
      rw [← heq] at h1; dsimp only at h1; omega
    have hunion : monSet (d + 1) = monSet d ∪ diag := by
      ext ⟨i, j⟩
      simp only [monSet, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hij⟩
        by_cases hle : i + j ≤ d
        · left; exact ⟨⟨by omega, by omega⟩, hle⟩
        · right; exact ⟨i, by omega, rfl, by omega⟩
      · rintro (⟨⟨hi, hj⟩, hle⟩ | ⟨k, hk, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdiag_card : diag.card = d + 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h), Finset.card_range]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hdiag_card]
    nlinarith

private noncomputable def expVec (ij : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2

private lemma expVec_inj : Function.Injective expVec := by
  intro ⟨i1, j1⟩ ⟨i2, j2⟩ h
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
  simp only [expVec, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
  exact Prod.ext h0 h1

private lemma expVec_sum (ij : ℕ × ℕ) : (expVec ij).sum (fun _ e => e) = ij.1 + ij.2 := by
  have hsup : (expVec ij).support ⊆ ({0, 1} : Finset (Fin 2)) := fun x _ => by fin_cases x <;> simp
  rw [Finsupp.sum_of_support_subset _ hsup _ (fun _ _ => rfl),
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  simp [expVec]

theorem h1_proof : OMA.R_Erdos101_erdos_101_R29.H1 := by
  intro d A hAcard
  let M := monSet d
  have hMlt : A.card < M.card := by dsimp only [M]; have := two_mul_card_monSet d; omega
  let L : (M → ℝ) →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun c a => ∑ m ∈ M.attach, c m * (a.1 0) ^ m.1.1 * (a.1 1) ^ m.1.2
      map_add' := fun c1 c2 => by
        ext a; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      map_smul' := fun r c => by
        ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring }
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hle
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, mul_one] at hle
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let P : MvPolynomial (Fin 2) ℝ :=
    ∑ m ∈ M.attach, MvPolynomial.monomial (expVec m.1) (c m)
  have hPne : P ≠ 0 := by
    intro hP0
    have hex : ∃ m : M, c m ≠ 0 := by
      by_contra hall
      apply hc_ne; funext m; exact not_not.mp fun h => hall ⟨m, h⟩
    obtain ⟨m0, hm0⟩ := hex
    have hcoeff := congrArg (MvPolynomial.coeff (expVec m0.1)) hP0
    rw [MvPolynomial.coeff_zero] at hcoeff
    dsimp only [P] at hcoeff
    rw [MvPolynomial.coeff_sum] at hcoeff
    have hsingle : ∑ m ∈ M.attach, MvPolynomial.coeff (expVec m0.1) (MvPolynomial.monomial (expVec m.1) (c m)) =
        c m0 := by
      rw [Finset.sum_eq_single m0]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      · intro m _ hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne (Subtype.ext (expVec_inj h)))]
      · intro hnot; exact absurd (Finset.mem_attach M m0) hnot
    rw [hsingle] at hcoeff
    exact hm0 hcoeff
  have hPdeg : P.totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    exact (MvPolynomial.totalDegree_monomial_le (expVec m.1) (c m)).trans (by
      change ((expVec m.1).sum fun _ e => e) ≤ d
      rw [expVec_sum]
      exact (Finset.mem_filter.mp m.2).2)
  have hPeval : ∀ a ∈ A, MvPolynomial.eval (fun i => a i) P = 0 := by
    intro a ha
    have hLa : (L c) ⟨a, ha⟩ = 0 := congrFun (LinearMap.mem_ker.mp hc_mem) ⟨a, ha⟩
    dsimp only [P]
    rw [map_sum]
    have hterm : ∀ m ∈ M.attach,
        MvPolynomial.eval (fun i => a i) (MvPolynomial.monomial (expVec m.1) (c m)) =
        c m * (a 0) ^ m.1.1 * (a 1) ^ m.1.2 := by
      intro m _
      rw [MvPolynomial.eval_monomial]
      have hsup : (expVec m.1).support ⊆ ({0, 1} : Finset (Fin 2)) := fun x _ => by fin_cases x <;> simp
      rw [Finsupp.prod_of_support_subset _ hsup _ (fun _ _ => pow_zero _),
          Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
      simp only [expVec, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
      ring
    rw [Finset.sum_congr rfl hterm]
    exact hLa
  exact ⟨P, hPne, hPdeg, hPeval⟩

end OMA_Erdos101_R29_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R29.H1 :=
  OMA_Erdos101_R29_H1.h1_proof
