import OMAStatements.S_oeis_a283798
import Mathlib

/-!
# Proof of OMA.S_oeis_a283798.main

Disproof: the claim fails at n = 15, k = 3. All C(15,3) back-circulant matrices M(i,j) = [i+j in r]
with |r| = 3 are 14-circulant, symmetric, have row and column sums 3 and trace 3 (doubling is a
bijection of Z/15). The 4-circulant matrix E(i,j) = [j - 4i in {0,1,11}] also qualifies and is not
back-circulant (E(1,5) = 1, E(0,6) = 0), so T(15,3) >= C(15,3) + 1. (Exhaustive search gives 475.)
-/

namespace OMA.P_oeis_a283798

open OMA.S_oeis_a283798

/-- The back-circulant (Hankel) matrix with first row the indicator of `r`. -/
def hank (r : Finset (Fin 15)) : Mat 15 := fun i j => decide (i + j ∈ r)

/-- Doubling on `Fin 15`, inverted by multiplication by 8. -/
def dbl : Fin 15 ≃ Fin 15 where
  toFun i := i + i
  invFun x := 8 * x
  left_inv := by decide
  right_inv := by decide

theorem fin_add_one (i i' : Fin 15) (h : i'.val = (i.val + 1) % 15) : i' = i + 1 := by
  apply Fin.ext; rw [h, Fin.val_add]; rfl

theorem fin_add_q (j j' : Fin 15) (q : ℕ) (hq : q < 15) (h : j'.val = (j.val + q) % 15) :
    j' = j + ⟨q, hq⟩ := by
  apply Fin.ext; rw [h, Fin.val_add]

theorem hank_good (r : Finset (Fin 15)) (k : ℕ) (hr : r.card = k) : hank r ∈ good 15 k := by
  have row : ∀ i : Fin 15, (Finset.univ.filter fun j => hank r i j = true).card = k := by
    intro i
    have : (Finset.univ.filter fun j => hank r i j = true) = r.map (Equiv.addLeft (-i)).toEmbedding := by
      ext j
      simp [hank, Finset.mem_map_equiv]
    rw [this, Finset.card_map, hr]
  refine ⟨⟨14, ?_⟩, ?_, row, ?_, ?_⟩
  · intro i j i' j' hi hj
    rw [fin_add_one i i' hi, fin_add_q j j' 14 (by norm_num) hj]
    have e : ∀ a b : Fin 15, a + 1 + (b + ⟨14, by norm_num⟩) = a + b := by decide
    simp only [hank, e]
  · intro i j; simp only [hank, add_comm]
  · intro j
    have : (Finset.univ.filter fun i => hank r i j = true) =
        (Finset.univ.filter fun i => hank r j i = true) := by
      ext i; simp [hank, add_comm]
    rw [this, row]
  · have : (Finset.univ.filter fun i => hank r i i = true) = r.map dbl.symm.toEmbedding := by
      ext i
      simp only [hank, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_map_equiv, Equiv.symm_symm]
      rfl
    rw [this, Finset.card_map, hr]

theorem hank_inj : Function.Injective hank := by
  intro r r' h
  ext x
  have := congrFun (congrFun h 0) x
  simpa [hank] using this

/-- A symmetric 4-circulant matrix that is not back-circulant. -/
def E : Mat 15 := fun i j => decide (j - 4 * i ∈ ({0, 1, 11} : Finset (Fin 15)))

theorem E_good : E ∈ good 15 3 := by
  refine ⟨⟨4, ?_⟩, by decide, by decide, by decide, by decide⟩
  intro i j i' j' hi hj
  rw [fin_add_one i i' hi, fin_add_q j j' 4 (by norm_num) hj]
  have e : ∀ a b : Fin 15, b + ⟨4, by norm_num⟩ - 4 * (a + 1) = b - 4 * a := by decide
  simp only [E, e]

theorem E_not_hank (r : Finset (Fin 15)) : hank r ≠ E := by
  intro h
  have h1 := congrFun (congrFun h 1) 5
  have h2 := congrFun (congrFun h 0) 6
  have e : hank r 1 5 = hank r 0 6 := rfl
  have v1 : E 1 5 = true := by decide
  have v2 : E 0 6 = false := by decide
  rw [e, h2, v2] at h1
  rw [v1] at h1
  exact absurd h1 (by decide)

theorem lower : Nat.choose 15 3 + 1 ≤ T 15 3 := by
  set S : Finset (Mat 15) :=
    insert E ((Finset.univ.powersetCard 3).image hank) with hS
  have hcard : S.card = Nat.choose 15 3 + 1 := by
    rw [hS, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hank_inj,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    simp only [Finset.mem_image, not_exists, not_and]
    intro r _ h
    exact E_not_hank r h
  have hsub : (S : Set (Mat 15)) ⊆ good 15 3 := by
    intro M hM
    rw [hS, Finset.coe_insert, Set.mem_insert_iff] at hM
    rcases hM with rfl | hM
    · exact E_good
    · rw [Finset.coe_image] at hM
      obtain ⟨r, hr, rfl⟩ := hM
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hr
      exact hank_good r 3 hr.2
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hcard] at this
  exact this

end OMA.P_oeis_a283798

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283798.main) := by
  intro h
  have h1 := h 15 3 (by decide) (by norm_num)
  have h2 := OMA.P_oeis_a283798.lower
  omega
