import OMAStatements.S_arxiv_2207_08507
import Mathlib

namespace OMA.W290A

theorem iter_formula {F : Type} [Field F] (a b : F) (ha : a ≠ 1) (n : ℕ) (x : F) :
    (fun x => a * x + b)^[n] x = b / (1 - a) + a ^ n * (x - b / (1 - a)) := by
  have h1 : (1 - a) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    field_simp
    ring

theorem iter_formula1 {F : Type} [Field F] (b : F) (n : ℕ) (x : F) :
    (fun x => 1 * x + b)^[n] x = x + n * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    push_cast; ring

theorem key {F : Type} [Field F] [Fintype F] [DecidableEq F] (a b : F) (ha0 : a ≠ 0)
    (S : Finset F) (hS : S.image (fun x => a * x + b) = S) (p : ℕ) [Fact p.Prime]
    (hp : (fun x => a * x + b)^[p] = id) :
    (S.filter (fun x => a * x + b = x)).card ≡ S.card [MOD p] := by
  let g : Equiv.Perm F := ⟨fun x => a * x + b, fun y => (y - b) / a,
    fun x => by field_simp; ring, fun y => by field_simp; ring⟩
  have hmem : ∀ x, x ∈ S ↔ g x ∈ S := by
    intro x
    constructor
    · intro hx
      rw [← hS]
      exact Finset.mem_image_of_mem _ hx
    · intro hx
      rw [← hS] at hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
      have : y = x := g.injective hxy
      rw [← this]; exact hy
  let σ : Equiv.Perm S := g.subtypePerm (fun x => (hmem x).symm)
  have hσ : σ ^ p ^ 1 = 1 := by
    rw [pow_one]
    ext ⟨x, hx⟩
    simp only [σ, Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_apply, Equiv.Perm.coe_one, id]
    rw [Equiv.Perm.coe_pow]
    change (fun x => a * x + b)^[p] x = x
    rw [hp]; rfl
  have hc := Equiv.Perm.card_compl_support_modEq hσ
  rw [Fintype.card_coe] at hc
  have : σ.supportᶜ.card = (S.filter (fun x => a * x + b = x)).card := by
    have e : σ.supportᶜ = (S.filter (fun x => a * x + b = x)).subtype (· ∈ S) := by
      ext ⟨x, hx⟩
      simp [σ, g, hx]
    rw [e, Finset.card_subtype]
    congr 1
    exact Finset.filter_true_of_mem (fun x hx => (Finset.mem_filter.mp hx).1)
  rw [← this]; exact hc

end OMA.W290A

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08507.main := by
  intro F _ _ _ hcard a b ha0 hsq hne S hS heq
  have h3 : (3 : F) = 0 := by
    have h27 : ((27 : ℕ) : F) = 0 := by
      rw [← hcard]; exact FiniteField.cast_card_eq_zero F
    have : (3 : F) ^ 3 = 0 := by rw [← h27]; norm_num
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  by_cases ha : a = 1
  · subst ha
    have hb : b ≠ 0 := by tauto
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hp : (fun x : F => 1 * x + b)^[3] = id := by
      funext x
      rw [OMA.W290A.iter_formula1]
      have : ((3 : ℕ) : F) = 3 := by norm_num
      rw [this, h3]; simp
    have hk := OMA.W290A.key 1 b one_ne_zero S heq 3 hp
    have hf : S.filter (fun x => 1 * x + b = x) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h
      apply hb
      linear_combination h
    rw [hf, hS] at hk
    simp [Nat.ModEq] at hk
  · obtain ⟨r, rfl⟩ := hsq
    have hr : r ≠ 0 := by rintro rfl; simp at ha0
    have h13 : (r * r) ^ 13 = 1 := by
      have := FiniteField.pow_card_sub_one_eq_one r hr
      rw [hcard] at this
      rw [← this]; ring
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    have hp : (fun x : F => (r * r) * x + b)^[13] = id := by
      funext x
      rw [OMA.W290A.iter_formula _ _ ha, h13]; simp
    have hk := OMA.W290A.key (r * r) b ha0 S heq 13 hp
    have hle : (S.filter (fun x => (r * r) * x + b = x)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_filter] at hx hy
      have h1 : (1 - r * r) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
      have hx' : x * (1 - r * r) = b := by linear_combination -hx.2
      have hy' : y * (1 - r * r) = b := by linear_combination -hy.2
      exact mul_right_cancel₀ h1 (hx'.trans hy'.symm)
    rw [hS] at hk
    unfold Nat.ModEq at hk
    interval_cases h : (S.filter (fun x => (r * r) * x + b = x)).card <;> simp_all
