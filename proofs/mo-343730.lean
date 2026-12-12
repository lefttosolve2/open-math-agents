import OMAStatements.S_mo_343730
import Mathlib

open OMA.S_mo_343730
open scoped BigOperators

namespace OMA.P_mo_343730

theorem sumNat_eq_range (f : Nat → Nat) (n : Nat) :
    sumNat f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, Finset.sum_range_succ, ih]

def weight {m r : Nat} (v : Fin r → Fin m) : Nat := ∑ i, (v i).val

theorem coeff_eq_sum (m r k : Nat) :
    polyPowCoeff m r k = ∑ v : Fin r → Fin m, if weight v = k then 1 else 0 := by
  induction r generalizing k with
  | zero =>
      simp [polyPowCoeff, weight, eq_comm]
  | succ r ih =>
      rw [polyPowCoeff, sumNat_eq_range, ← Fin.sum_univ_eq_sum_range]
      rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => Fin m)).sum_comp
        (fun v => if weight v = k then (1 : Nat) else 0), Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      have hcons (v : Fin r → Fin m) :
          weight (Fin.cons j v) = j.val + weight v := by
        simp [weight, Fin.sum_univ_succ]
      change (if j.val ≤ k then polyPowCoeff m r (k - j.val) else 0) =
        ∑ v : Fin r → Fin m, if weight (Fin.cons j v) = k then 1 else 0
      simp only [hcons]
      by_cases hj : j.val ≤ k
      · rw [if_pos hj, ih]
        apply Finset.sum_congr rfl
        intro v _
        have he : weight v = k - j.val ↔ j.val + weight v = k := by omega
        simp only [he]
      · rw [if_neg hj]
        symm
        apply Finset.sum_eq_zero
        intro v _
        exact if_neg (by omega)

theorem weight_bound {m r : Nat} (v : Fin r → Fin m) :
    weight v ≤ r * (m - 1) := by
  calc
    weight v ≤ ∑ _ : Fin r, (m - 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_pred_of_lt (v i).isLt
    _ = r * (m - 1) := by simp

theorem weight_rev {m r : Nat} (v : Fin r → Fin m) :
    weight v + weight (fun i => (v i).rev) = r * (m - 1) := by
  simp only [weight, ← Finset.sum_add_distrib]
  calc
    (∑ i, ((v i).val + ((v i).rev).val)) = ∑ _ : Fin r, (m - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      have h := (v i).isLt
      rw [Fin.val_rev]
      omega
    _ = r * (m - 1) := by simp

theorem coeff_facts (m r : Nat) :
    (∀ k > r * (m - 1), polyPowCoeff m r k = 0) ∧
    sumNat (polyPowCoeff m r) (r * (m - 1) + 1) = m ^ r ∧
    (∀ k ≤ r * (m - 1), polyPowCoeff m r k = polyPowCoeff m r (r * (m - 1) - k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [coeff_eq_sum]
    exact Finset.sum_eq_zero fun v _ => if_neg (ne_of_lt ((weight_bound v).trans_lt hk))
  · rw [sumNat_eq_range]
    simp_rw [coeff_eq_sum]
    rw [Finset.sum_comm]
    simp [Finset.mem_range, Nat.lt_succ_iff, weight_bound, Fintype.card_pi_const]
  · intro k hk
    simp only [coeff_eq_sum]
    rw [← (Equiv.piCongrRight (fun _ : Fin r => @Fin.revPerm m)).sum_comp
      (fun v => if weight v = r * (m - 1) - k then (1 : Nat) else 0)]
    apply Finset.sum_congr rfl
    intro v _
    change (if weight v = k then 1 else 0) =
      (if weight (fun i => (v i).rev) = r * (m - 1) - k then 1 else 0)
    have hv := weight_rev v
    have he : weight v = k ↔ weight (fun i => (v i).rev) = r * (m - 1) - k := by omega
    simp only [he]

theorem comp_involutive : ∀ m : Mono4, compMono (compMono m) = m := by decide

theorem comp_degree : ∀ m : Mono4, monoDeg m = 4 → monoDeg (compMono m) = 4 := by decide

theorem socle_sum {K : Type} [CommRing K] (f g : Mono4 → K) :
    soclePairing f g = ∑ m : Mono4, f m * g (compMono m) := by
  simp only [soclePairing, Fintype.sum_prod_type, Fin.sum_univ_three, sumFin3]
  rfl

end OMA.P_mo_343730

open OMA.P_mo_343730

theorem OMA.solution : type_of% @OMA.S_mo_343730.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro d hd
    dsimp only [lineLatticePair]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, ?_⟩
    intro a b h
    have ha := h (1, 0)
    have hb := h (0, 1)
    simp [lineLatticePair] at ha hb
    have hp : (d - 1) * (d - 1) * b = 0 := by
      linear_combination ha - d * hb
    have hn : d - 1 ≠ 0 := by omega
    have hz := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero hn hn)
    exact ⟨by simpa [hz] using hb, hz⟩
  · decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    intro d _
    have h : d - 1 - 1 = d - 2 := by omega
    simpa only [jacDim, h] using coeff_facts (d - 1) 4
  · intro T V11 V02 ivhs z h v g
    exact h (ivhs v g)
  · classical
    intro K _ f hf hex
    obtain ⟨m, hm⟩ := hex
    have hd : monoDeg (compMono m) = 4 := comp_degree m (by
      by_contra h
      exact hm (hf m h))
    refine ⟨fun n => if n = compMono m then 1 else 0, ?_, ?_⟩
    · intro n hn
      change (if n = compMono m then (1 : K) else 0) = 0
      rw [if_neg]
      intro h
      apply hn
      simpa only [h] using hd
    · rw [socle_sum]
      have he (n : Mono4) : compMono n = compMono m ↔ n = m :=
        ⟨fun h => by simpa only [comp_involutive] using congrArg compMono h,
          congrArg compMono⟩
      simpa [he, mul_ite] using hm
  · intros
    simp
