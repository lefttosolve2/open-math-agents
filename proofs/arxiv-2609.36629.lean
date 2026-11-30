import OMAStatements.S_arxiv_2609_36629
import Mathlib

open OMA.S_arxiv_2609_36629
open scoped MatrixGroups
open Matrix

namespace OMA.P_arxiv_2609_36629

open MulAction in
lemma card_dvd_index {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex]
    (hH : ∀ h ∈ H, IsOfFinOrder h → h = 1) (K : Subgroup G) [Finite K] :
    Nat.card K ∣ H.index := by
  classical
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let _ : Fintype K := Fintype.ofFinite _
  let _ : Fintype (orbitRel.Quotient K (G ⧸ H)) := Fintype.ofFinite _
  have hfix : ∀ k : K, k ≠ 1 → fixedBy (G ⧸ H) k = ∅ := by
    intro k hk
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [mem_fixedBy] at hx
      have h1 : (k : G) • (g : G ⧸ H) = g := hx
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul] at h1
      have hfin : IsOfFinOrder (((k : G) * g)⁻¹ * g) := by
        have hk' : IsOfFinOrder (k : G) :=
          (Function.Injective.isOfFinOrder_iff (f := K.subtype) Subtype.val_injective).2
            (isOfFinOrder_of_finite k)
        refine IsConj.isOfFinOrder (isConj_iff.2 ⟨g⁻¹, ?_⟩) hk'.inv
        group
      have h2 := hH _ h1 hfin
      apply hk
      have : (k : G) = 1 := by
        have h3 : (g⁻¹ * (k : G)⁻¹ * g) = 1 := by simpa [mul_assoc] using h2
        have : (k : G)⁻¹ = 1 := by
          have := congrArg (fun t => g * t * g⁻¹) h3
          simpa [mul_assoc] using this
        exact inv_eq_one.1 this
      exact Subtype.ext this
  have hsum := sum_card_fixedBy_eq_card_orbits_mul_card_group K (G ⧸ H)
  rw [Fintype.sum_eq_single 1 (fun k hk => by rw [Fintype.card_eq_zero_iff]; rw [hfix k hk]; exact Set.isEmpty_coe_sort.2 rfl)] at hsum
  have h1 : Fintype.card (fixedBy (G ⧸ H) (1 : K)) = Fintype.card (G ⧸ H) := by
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x => mem_fixedBy.2 (one_smul _ x)))
  rw [H.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Dvd.intro_left _ (h1 ▸ hsum).symm


abbrev π : SL(2, GaussianInt) →* PSL(2, GaussianInt) := QuotientGroup.mk' _

def A : SL(2, GaussianInt) := ⟨!![⟨0, 1⟩, 0; 0, ⟨0, -1⟩], by rw [Matrix.det_fin_two_of]; decide⟩
def B : SL(2, GaussianInt) := ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two_of]; decide⟩
def C : SL(2, GaussianInt) := ⟨!![0, -1; 1, 1], by rw [Matrix.det_fin_two_of]; decide⟩

lemma pi_neg_one : π (-1) = 1 := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨-1, by norm_num, Matrix.ext (fun i j => ?_)⟩
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_neg]

lemma AA : A * A = -1 := by
  refine Matrix.SpecialLinearGroup.ext _ _ (fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one] <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> decide

lemma BB : B * B = -1 := by
  refine Matrix.SpecialLinearGroup.ext _ _ (fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one] <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]

lemma AB : A * B = -1 * (B * A) := by
  refine Matrix.SpecialLinearGroup.ext _ _ (fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one] <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> decide

lemma CCC : C * C * C = -1 := by
  refine Matrix.SpecialLinearGroup.ext _ _ (fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one] <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]

lemma not_central {x : SL(2, GaussianInt)} (h : (x : Matrix (Fin 2) (Fin 2) GaussianInt) 0 1 ≠ 0 ∨
    (x : Matrix (Fin 2) (Fin 2) GaussianInt) 0 0 ≠ (x : Matrix (Fin 2) (Fin 2) GaussianInt) 1 1) :
    π x ≠ 1 := by
  rw [QuotientGroup.mk'_apply, Ne, QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
  rintro ⟨r, _, hr⟩
  rw [← hr] at h
  simp at h

lemma piA : π A ≠ 1 := not_central (Or.inr (by simp [A]))
lemma piB : π B ≠ 1 := not_central (Or.inl (by simp [B]))
lemma piAB : π (A * B) ≠ 1 := not_central (Or.inl (by simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]; decide))
lemma piC : π C ≠ 1 := not_central (Or.inl (by simp [C]))

lemma klein {G : Type*} [Group G] (a b : G) (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a)
    (h1 : a ≠ 1) (h2 : b ≠ 1) (h3 : a * b ≠ 1) : ∃ K : Subgroup G, Finite K ∧ Nat.card K = 4 := by
  classical
  have ha' : ∀ x, a * (a * x) = x := fun x => by rw [← mul_assoc, ha, one_mul]
  have hb' : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, hb, one_mul]
  have hba : b * a = a * b := hab.symm
  have hba' : ∀ x, b * (a * x) = a * (b * x) := fun x => by rw [← mul_assoc, hba, mul_assoc]
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  let F : Finset G := {1, a, b, a * b}
  let K : Subgroup G :=
    { carrier := (F : Set G)
      mul_mem' := by
        intro x y hx hy
        simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          simp [mul_assoc, ha, hb, ha', hb', hba, hba']
      one_mem' := by simp [F]
      inv_mem' := by
        intro x hx
        simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp [ia, ib, hba] }
  refine ⟨K, ?_, ?_⟩
  · exact (F.finite_toSet).to_subtype
  · have hK : Nat.card K = F.card := by
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
      rfl
    rw [hK]
    have n1 : (1 : G) ∉ ({a, b, a * b} : Finset G) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3⟩
    have n2 : a ∉ ({b, a * b} : Finset G) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => h3 (by rw [← h, ha]), fun h => h2 ?_⟩
      have := congrArg (fun t => a * t) h
      simpa [ha', ha] using this.symm
    have n3 : b ≠ a * b := fun h => h1 (by
      have := congrArg (fun t => t * b) h
      simpa [mul_assoc, hb] using this.symm)
    simp only [F]
    rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2, Finset.card_pair n3]

end OMA.P_arxiv_2609_36629

open OMA.P_arxiv_2609_36629 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_36629.main := by
  intro H hH htf
  have h3 : 3 ∣ H.index := by
    have hc : orderOf (π C) = 3 := by
      refine orderOf_eq_prime ?_ piC
      rw [← map_pow, pow_three', CCC, pi_neg_one]
    have : Finite (Subgroup.zpowers (π C)) :=
      Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hc]; norm_num)
    have := card_dvd_index H htf (Subgroup.zpowers (π C))
    rwa [Nat.card_zpowers, hc] at this
  have h4 : 4 ∣ H.index := by
    obtain ⟨K, hKf, hK⟩ := klein (π A) (π B)
      (by rw [← map_mul, AA, pi_neg_one]) (by rw [← map_mul, BB, pi_neg_one])
      (by rw [← map_mul, ← map_mul, AB, map_mul, pi_neg_one, one_mul])
      piA piB (by rw [← map_mul]; exact piAB)
    have := card_dvd_index H htf K
    rwa [hK] at this
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3 4) h3 h4
