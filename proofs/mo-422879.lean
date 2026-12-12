import OMAStatements.S_mo_422879
import Mathlib

open OMA.S_mo_422879

namespace OMA.P_mo_422879

lemma exact_product {D : Type} [Ring D] (d : D →+ D) (e : D →+* D)
    (ee : ∀ x, e (e x) = x) (de : ∀ x, d (e x) = -e (d x))
    (dm : ∀ x y, d (x * y) = d x * y + e x * d y)
    (a b c s t u v : D) (hb : d b = 0) (hs : d s = a * b)
    (ht : d t = b * c) (hu : d u = a) (hv : d v = c) :
    ∃ w, s * c - e a * t = d w := by
  refine ⟨e s * v + e u * t - (e u * e b) * v, ?_⟩
  simp only [map_sub, map_add, dm, de, ee, hs, ht, hu, hv, hb, map_zero,
    neg_zero, mul_zero, add_zero, map_mul]
  noncomm_ring

end OMA.P_mo_422879

open OMA.P_mo_422879

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_422879.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R S _ _ φ θX θY h h0 x hx
    rw [h, hx, h0]
  · intro R _ hc sq x y hadd hmul hx hy
    have cube (z : R) (hz : sq z = z ^ 2) : sq (z ^ 3) = z ^ 4 := by
      rw [show z ^ 3 = (z * z) * z by ring, hmul, hmul, hz,
        show z ^ 2 * z + z * z ^ 2 = z ^ 3 + z ^ 3 by ring,
        hc, zero_mul, zero_add]
      ring
    rw [hadd, cube x hx, cube y hy]
  · decide +kernel
  · intro C D _ _ dC eC dD eD φ _ eeC deC dmC _ eeD deD dmD fd fe a b c s t ha hb hc hs ht
    constructor
    · simp only [map_sub, dmC, deC, eeC, hs, ht, ha, hc, map_zero, neg_zero,
        zero_mul, mul_zero, zero_add, add_zero, mul_assoc, sub_self]
    · rintro ⟨u, hu⟩ ⟨v, hv⟩
      simp only [map_sub, map_mul, fe]
      apply exact_product dD eD eeD deD dmD (φ a) (φ b) (φ c) (φ s) (φ t) u v
      · rw [← fd, hb, map_zero]
      · rw [← fd, hs, map_mul]
      · rw [← fd, ht, map_mul]
      · exact hu.symm
      · exact hv.symm
  · intro mulB dB oneB aB bB cB sB tB mB I
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z
      funext i
      fin_cases i <;> simp [mulB] <;> ring
    · intro x
      constructor <;> funext i <;> fin_cases i <;> simp [mulB, oneB]
    · intro x
      funext i
      fin_cases i <;> rfl
    · intro x y
      funext i
      fin_cases i <;> simp [dB, mulB, Pi.add_apply, add_comm]
    · rintro x y ⟨hx, hx0, hx2, hx8⟩ hy
      have hx4 : x 4 = 0 := congrFun hx 6
      have hx5 : x 5 = 0 := congrFun hx 7
      have hy4 : y 4 = 0 := congrFun hy 6
      have hy5 : y 5 = 0 := congrFun hy 7
      change (_ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _)
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      all_goals first
        | (funext i; fin_cases i <;> simp [dB, mulB, hx4, hx5, hy4, hy5])
        | simp [mulB, hx0, hx2, hx8, hx4, hy4]
    · intro x hx hx0
      have hx4 : x 4 = 0 := congrFun hx 6
      refine ⟨fun i => if i = 4 then x 1 * x 2 else if i = 5 then x 2 * x 3 else 0, ?_⟩
      funext i
      fin_cases i <;> simp [dB, mulB, hx0, hx4]
    · funext i; fin_cases i <;> decide +kernel
    · funext i; fin_cases i <;> decide +kernel
    · funext i; fin_cases i <;> decide +kernel
    · funext i; fin_cases i <;> decide +kernel
    · funext i; fin_cases i <;> decide +kernel
    · funext i; fin_cases i <;> decide +kernel
    · exact ⟨by funext i; fin_cases i <;> decide +kernel, by decide, by decide, by decide⟩
    · exact ⟨by funext i; fin_cases i <;> decide +kernel, by decide, by decide, by decide⟩
    · funext i; fin_cases i <;> decide +kernel
    · exact fun h => (by decide : mB 8 ≠ 0) h.2.2.2
    · intro D _ d e φ _ ee de dm fadd fmul fd fe h
      have fzero : φ 0 = 0 := by
        have h0 := fadd 0 0
        rw [zero_add] at h0
        exact add_left_cancel (h0.symm.trans (add_zero _).symm)
      have fsub (x y) : φ (x - y) = φ x - φ y := by
        apply eq_sub_of_add_eq
        rw [← fadd, sub_add_cancel]
      have ha : dB aB = 0 := by funext i; fin_cases i <;> decide +kernel
      have hc : dB cB = 0 := by funext i; fin_cases i <;> decide +kernel
      have ia : I aB := ⟨ha, by decide, by decide, by decide⟩
      have ic : I cB := ⟨hc, by decide, by decide, by decide⟩
      obtain ⟨u, hu⟩ := (h aB ha).mpr ia
      obtain ⟨v, hv⟩ := (h cB hc).mpr ic
      have hb : d (φ bB) = 0 := by
        rw [← fd, show dB bB = 0 by funext i; fin_cases i <;> decide +kernel, fzero]
      have hs : d (φ sB) = φ aB * φ bB := by
        rw [← fd, ← fmul]
        congr 1
        funext i; fin_cases i <;> decide +kernel
      have ht : d (φ tB) = φ bB * φ cB := by
        rw [← fd, ← fmul]
        congr 1
        funext i; fin_cases i <;> decide +kernel
      obtain ⟨w, hw⟩ := exact_product d e ee de dm (φ aB) (φ bB) (φ cB) (φ sB)
        (φ tB) u v hb hs ht hu.symm hv.symm
      have hm : mB = mulB sB cB - mulB aB tB := by
        funext i; fin_cases i <;> decide +kernel
      have hw' : φ mB = d w := by
        rw [hm, fsub, fmul, fmul, fe aB]
        exact hw
      exact (by decide : mB 8 ≠ 0)
        ((h mB (by funext i; fin_cases i <;> decide +kernel)).mp ⟨w, hw'⟩).2.2.2
