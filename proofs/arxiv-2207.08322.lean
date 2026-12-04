import OMAStatements.S_arxiv_2207_08322
import Mathlib

namespace OMA.S_arxiv_2207_08322

section
variable {K : Type} [Field K]

lemma m_det_ne (M : Matrix.GeneralLinearGroup (Fin 2) K) : (M : Matrix (Fin 2) (Fin 2) K).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 M.isUnit).ne_zero

def m_equiv (t : K) : {M : Matrix.GeneralLinearGroup (Fin 2) K //
      Matrix.trace (M : Matrix (Fin 2) (Fin 2) K) = t} ≃
    {x : K × K × K // x.1 * (t - x.1) - x.2.1 * x.2.2 ≠ 0} where
  toFun M := ⟨((M.1 : Matrix (Fin 2) (Fin 2) K) 0 0, (M.1 : Matrix (Fin 2) (Fin 2) K) 0 1,
      (M.1 : Matrix (Fin 2) (Fin 2) K) 1 0), by
    have h := m_det_ne M.1
    have ht := M.2
    rw [Matrix.trace_fin_two] at ht
    rw [Matrix.det_fin_two] at h
    have e : t - (M.1 : Matrix (Fin 2) (Fin 2) K) 0 0 = (M.1 : Matrix (Fin 2) (Fin 2) K) 1 1 := by
      linear_combination -ht
    simp only
    rw [e]; exact h⟩
  invFun x := ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![x.1.1, x.1.2.1; x.1.2.2, t - x.1.1] (by
      rw [Matrix.det_fin_two]; simpa using x.2), by
      simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two]⟩
  left_inv M := by
    apply Subtype.ext
    apply Units.ext
    have ht := M.2
    rw [Matrix.trace_fin_two] at ht
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.mkOfDetNeZero] <;> linear_combination -ht
  right_inv x := by
    apply Subtype.ext
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

end

section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma m_inner (b v : K) : (∑ c : K, if b * c = v then (1 : ℤ) else 0) =
    if b = 0 then (if v = 0 then (Fintype.card K : ℤ) else 0) else 1 := by
  by_cases hb : b = 0
  · subst hb
    by_cases hv : v = 0
    · subst hv; simp
    · simp [hv, Ne.symm hv]
  · rw [if_neg hb]
    have : ∀ c, (b * c = v ↔ c = v / b) := fun c => by
      constructor
      · intro h; rw [← h]; field_simp
      · intro h; rw [h]; field_simp
    simp_rw [this]
    simp

lemma m_mid (v : K) : (∑ b : K, ∑ c : K, if b * c = v then (1 : ℤ) else 0) =
    ((Fintype.card K : ℤ) - 1) + (if v = 0 then (Fintype.card K : ℤ) else 0) := by
  simp_rw [m_inner]
  rw [Finset.sum_ite]
  have h1 : (Finset.univ.filter (fun b : K => b = 0)) = {0} := by ext; simp
  have h2 : (Finset.univ.filter (fun b : K => ¬ b = 0)).card = Fintype.card K - 1 := by
    rw [Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [h1, Finset.sum_singleton, Finset.sum_const, h2, nsmul_eq_mul, mul_one]
  have : 1 ≤ Fintype.card K := Fintype.card_pos
  push_cast [this]
  ring

lemma m_sing (t : K) :
    ((Finset.univ.filter (fun x : K × K × K => x.1 * (t - x.1) - x.2.1 * x.2.2 = 0)).card : ℤ) =
      (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) - 1) +
        (Fintype.card K : ℤ) * ((Finset.univ.filter (fun a : K => a * (t - a) = 0)).card : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have : ∀ a b c : K, (a * (t - a) - b * c = 0) ↔ (b * c = a * (t - a)) := fun a b c => by
    rw [sub_eq_zero, eq_comm]
  simp_rw [this]
  push_cast
  simp_rw [m_mid]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  ring

lemma m_count (t : K) :
    (Fintype.card {x : K × K × K // x.1 * (t - x.1) - x.2.1 * x.2.2 ≠ 0} : ℤ) =
      (Fintype.card K : ℤ) ^ 3 - ((Finset.univ.filter
        (fun x : K × K × K => x.1 * (t - x.1) - x.2.1 * x.2.2 = 0)).card : ℤ) := by
  rw [Fintype.card_subtype]
  simp_rw [ne_eq]
  rw [Finset.filter_not, Finset.card_univ_diff, Nat.cast_sub (Finset.card_le_univ _),
    Fintype.card_prod, Fintype.card_prod]
  push_cast; ring

lemma m_roots (t : K) : (Finset.univ.filter (fun a : K => a * (t - a) = 0)) =
    if t = 0 then {0} else {0, t} := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_eq_zero, sub_eq_zero]
  split_ifs with ht
  · subst ht; simp [eq_comm]
  · simp [eq_comm]

end

theorem m_main : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ∀ α : ℤ,
    (¬ (ℓ : ℤ) ∣ α →
      (Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) //
          Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = (α : ZMod ℓ)} : ℤ)
        = (ℓ : ℤ) ^ 3 - (ℓ : ℤ) ^ 2 - ℓ) ∧
    ((ℓ : ℤ) ∣ α →
      (Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) //
          Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = (α : ZMod ℓ)} : ℤ)
        = (ℓ : ℤ) ^ 3 - (ℓ : ℤ) ^ 2) := by
  intro ℓ hℓ _ α
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  classical
  have key : (Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) //
          Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = (α : ZMod ℓ)} : ℤ) =
      (ℓ : ℤ) ^ 3 - ((ℓ : ℤ) * ((ℓ : ℤ) - 1) + (ℓ : ℤ) *
        ((Finset.univ.filter (fun a : ZMod ℓ => a * ((α : ZMod ℓ) - a) = 0)).card : ℤ)) := by
    rw [Nat.card_congr (m_equiv (α : ZMod ℓ)), Nat.card_eq_fintype_card, m_count, m_sing, ZMod.card]
  have hz : ((α : ZMod ℓ) = 0) ↔ (ℓ : ℤ) ∣ α := ZMod.intCast_zmod_eq_zero_iff_dvd α ℓ
  constructor
  · intro hd
    have ht : (α : ZMod ℓ) ≠ 0 := fun h => hd (hz.1 h)
    rw [key, m_roots, if_neg ht, Finset.card_pair (Ne.symm ht)]
    push_cast; ring
  · intro hd
    have ht : (α : ZMod ℓ) = 0 := hz.2 hd
    rw [key, m_roots, if_pos ht, Finset.card_singleton]
    push_cast; ring

end OMA.S_arxiv_2207_08322

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08322.main := by
  exact OMA.S_arxiv_2207_08322.m_main
