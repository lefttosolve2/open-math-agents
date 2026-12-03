import OMAStatements.S_mo_331644
import Mathlib

namespace Mo331644

open Equiv OMA.S_mo_331644

theorem reduce_false {α : Type*} [DecidableEq α] :
    ∀ L : List (α × Bool), (∀ x ∈ L, x.2 = false) → FreeGroup.reduce L = L := by
  intro L
  induction L with
  | nil =>
    intro _
    rfl
  | cons x tl ih =>
    intro h
    have htl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [FreeGroup.reduce.cons, htl]
    cases tl with
    | nil => rfl
    | cons hd tl' =>
      have hx : x.2 = false := h x List.mem_cons_self
      have hhd : hd.2 = false := h hd (List.mem_cons_of_mem _ List.mem_cons_self)
      show (if x.1 = hd.1 ∧ x.2 = !hd.2 then tl' else x :: hd :: tl') = x :: hd :: tl'
      rw [if_neg]
      rintro ⟨_, h2⟩
      rw [hx, hhd] at h2
      exact absurd h2 (by decide)

theorem inverseWord_inj {k : ℕ} : Function.Injective (inverseWord (k := k)) := by
  intro σ τ h
  have hσ : ∀ x ∈ List.ofFn (fun i : Fin k => (σ i, false)), x.2 = false := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rfl
  have hτ : ∀ x ∈ List.ofFn (fun i : Fin k => (τ i, false)), x.2 = false := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rfl
  have h1 := congrArg FreeGroup.toWord h
  unfold inverseWord at h1
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, reduce_false _ hσ, reduce_false _ hτ] at h1
  have h2 := List.ofFn_injective h1
  apply Equiv.ext
  intro i
  exact congrArg Prod.fst (congrFun h2 i)

theorem laurent_ne (k : ℕ) : laurent k ≠ 0 := by
  classical
  intro h
  have h1 := congrArg (fun x : MonoidAlgebra ℤ (FreeGroup (Fin k)) =>
    x.coeff (inverseWord 1)) h
  simp only [laurent, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single_apply] at h1
  have h2 : ∀ σ : Perm (Fin k), (inverseWord σ = inverseWord 1) ↔ σ = 1 :=
    fun σ => inverseWord_inj.eq_iff
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  simp at h1

theorem altprod_zero (n : ℕ) (M : Degree n → Mat n) : alternatingProduct M = 0 := by
  classical
  have h1 : alternatingProduct M
      = MultilinearMap.alternatization (MultilinearMap.mkPiAlgebraFin ℂ (n*n+1) (Mat n)) M := by
    rw [MultilinearMap.alternatization_apply]
    unfold alternatingProduct
    apply Finset.sum_congr rfl
    intro σ _
    rw [MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply] <;> rfl
  rw [h1]
  apply AlternatingMap.map_linearDependent
  intro hli
  have h2 := hli.fintype_card_le_finrank
  rw [Module.finrank_matrix] at h2
  simp only [Fintype.card_fin, Module.finrank_self, mul_one] at h2
  omega

theorem main' (n : ℕ) :
    laurent (n*n+1) ≠ 0 ∧
    (∀ X Y : Degree n → Mat n, (∀ i, IsUnit (X i - Y i)) →
      alternatingProduct (fun i => (X i - Y i)⁻¹) = 0) ∧
    (∃ X Y : Degree n → Mat n, ∀ i, IsUnit (X i - Y i)) :=
  ⟨laurent_ne _, fun X Y _ => altprod_zero n _, ⟨fun _ => 1, fun _ => 0, fun i => by simp⟩⟩

end Mo331644

theorem OMA.solution : type_of% @OMA.S_mo_331644.main := fun n _ => Mo331644.main' n
