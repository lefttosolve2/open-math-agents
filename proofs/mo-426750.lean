import OMAStatements.S_mo_426750
import Mathlib

namespace OMA.X_mo_426750
open OMA.S_mo_426750

def edgeEmb (N : ℕ) (s : Fin N) : Fin (1 + 1) ↪ Fin N × Fin 2 :=
  ⟨fun i => (s, i), fun i j h => by simpa using h⟩

def edges (N : ℕ) : Complex 1 (Fin N × Fin 2) (Fin N) where
  vertices := edgeEmb N
  distinct := by
    intro s t h
    have hm : (s, (0 : Fin 2)) ∈ Set.range (edgeEmb N t) := by
      have : (s, (0 : Fin 2)) ∈ Set.range (edgeEmb N s) := ⟨0, rfl⟩
      simpa [h] using this
    obtain ⟨i, hi⟩ := hm
    have := congrArg Prod.fst hi
    exact this.symm

noncomputable def height {N : ℕ} (x : (edges N).Realization) : ℝ :=
  ∑ v : Fin N × Fin 2, (3 * (v.1 : ℝ) + (v.2 : ℝ)) * x.val v

theorem height_mem {N : ℕ} (x : (edges N).Realization) (s : Fin N) (hs : (edges N).InFace s x.val) :
    3 * (s : ℝ) ≤ height x ∧ height x ≤ 3 * (s : ℝ) + 1 := by
  obtain ⟨hnn, hsum, _⟩ := x.2
  have hz : ∀ v : Fin N × Fin 2, v.1 ≠ s → x.val v = 0 := by
    intro v hv
    apply hs
    rintro ⟨i, hi⟩
    apply hv
    rw [← hi]; rfl
  have hh : height x = ∑ v : Fin N × Fin 2, (3 * (s : ℝ) + (v.2 : ℝ)) * x.val v := by
    unfold height
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v.1 = s
    · rw [hv]
    · rw [hz v hv, mul_zero, mul_zero]
  have hlo : ∑ v : Fin N × Fin 2, (3 * (s : ℝ)) * x.val v ≤ height x := by
    rw [hh]
    apply Finset.sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_right _ (hnn v)
    have : (0 : ℝ) ≤ (v.2 : ℝ) := Nat.cast_nonneg _
    linarith
  have hhi : height x ≤ ∑ v : Fin N × Fin 2, (3 * (s : ℝ) + 1) * x.val v := by
    rw [hh]
    apply Finset.sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_right _ (hnn v)
    have : (v.2 : ℝ) ≤ 1 := by
      have := v.2.isLt
      have h2 : (v.2 : ℕ) ≤ 1 := by omega
      exact_mod_cast h2
    linarith
  rw [← Finset.mul_sum, hsum, mul_one] at hlo hhi
  exact ⟨hlo, hhi⟩

theorem no_overlap (N : ℕ) (δ : ℝ) (hN : 1 < δ * N) : ¬ (edges N).HasOverlap δ := by
  classical
  intro hov
  let f : C((edges N).Realization, Fin 1 → ℝ) :=
    ⟨fun x _ => height x, by
      apply continuous_pi
      intro _
      unfold height
      apply continuous_finset_sum
      intro v _
      exact continuous_const.mul ((continuous_apply v).comp continuous_subtype_val)⟩
  obtain ⟨y, hy⟩ := hov f
  have hcard : (Finset.univ.filter fun s => ∃ x : (edges N).Realization,
      (edges N).InFace s x.val ∧ f x = y).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro s hs t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
    obtain ⟨x, hx, hfx⟩ := hs
    obtain ⟨x', hx', hfx'⟩ := ht
    have e : height x = height x' := by
      have h1 := congrFun hfx 0
      have h2 := congrFun hfx' 0
      simp only [f, ContinuousMap.coe_mk] at h1 h2
      rw [h1, h2]
    have a := height_mem x s hx
    have b := height_mem x' t hx'
    have hst : (s : ℕ) = t := by
      have h1 : (s : ℝ) < (t : ℝ) + 1 := by linarith
      have h2 : (t : ℝ) < (s : ℝ) + 1 := by linarith
      have h1' : (s : ℕ) < t + 1 := by exact_mod_cast h1
      have h2' : (t : ℕ) < s + 1 := by exact_mod_cast h2
      omega
    exact Fin.ext hst
  have : δ * (Fintype.card (Fin N) : ℝ) ≤ 1 := by
    refine hy.trans ?_
    exact_mod_cast hcard
  rw [Fintype.card_fin] at this
  linarith

end OMA.X_mo_426750

open OMA.X_mo_426750 OMA.S_mo_426750 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426750.main) := by
  intro h
  obtain ⟨δ, hδ, hK⟩ := h 1 one_pos
  set N : ℕ := ⌊δ⁻¹⌋₊ + 1 with hNdef
  have hN : 1 < δ * N := by
    have h1 : δ⁻¹ < (N : ℝ) := by
      rw [hNdef]; push_cast; exact Nat.lt_floor_add_one _
    have := mul_lt_mul_of_pos_left h1 hδ
    rwa [mul_inv_cancel₀ hδ.ne'] at this
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  apply no_overlap N δ hN
  apply hK (Fin N × Fin 2) (Fin N) (edges N) (fun _ => 0) 0
  · intro f _; simp
  · simp
