import OMAReductions.R_mo_425290_R1
import Mathlib

/-! Proof of step `mo-425290.R1.H2`. -/

-- Step mo-425290.R1.H2: density-one sets meet every fixed-proportion forward interval
-- Credit: @wqty123

theorem OMA.solution : OMA.R_mo_425290_R1.H2 := by
  classical
  intro good hdens K hK
  let L := 2 * (K + 1)
  obtain ⟨N, hN⟩ := hdens L
  refine ⟨N, ?_⟩
  intro j hj
  let n := j + j / K + 1
  have hnN : n ≥ N := by
    have hjn : j ≤ n := by
      dsimp [n]
      exact Nat.le_add_right j (j / K + 1)
    exact le_trans hj hjn
  have hdensity := hN n hnN
  by_contra hnone
  have nogood (i : ℕ) (hji : j ≤ i) (hiw : K * i ≤ (K + 1) * j)
      (hg : good i = true) : False :=
    hnone ⟨i, hji, hiw, hg⟩
  have hsub : (Finset.range n).filter (fun i => good i = true) ⊆ Finset.range j := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_range]
    by_contra hij
    have hji : j ≤ i := by omega
    have hile : i ≤ j + j / K := by omega
    have hmul : K * i ≤ K * (j + j / K) := Nat.mul_le_mul_left K hile
    have hdiv : K * (j / K) ≤ j := by
      rw [mul_comm]
      exact Nat.div_mul_le_self j K
    have hexp : K * (j + j / K) = K * j + K * (j / K) := by ring
    rw [hexp] at hmul
    have hiw : K * i ≤ (K + 1) * j := by
      calc
        K * i ≤ K * j + K * (j / K) := hmul
        _ ≤ K * j + j := Nat.add_le_add_left hdiv _
        _ = (K + 1) * j := by ring
    exact nogood i hji hiw hi.2
  have hgcard : ((Finset.range n).filter (fun i => good i = true)).card ≤ j := by
    have h := Finset.card_le_card hsub
    rwa [Finset.card_range] at h
  have hcomp : (Finset.range n).filter (fun i => ¬ good i = true) =
      (Finset.range n).filter (fun i => good i = false) := by
    apply Finset.filter_congr
    intro i hi
    cases good i <;> simp
  have hsplit := Finset.card_filter_add_card_filter_not (fun i => good i = true)
    (s := Finset.range n)
  rw [Finset.card_range, hcomp] at hsplit
  have hblow : j / K + 1 ≤ ((Finset.range n).filter fun i => good i = false).card := by
    dsimp [n] at hgcard hsplit
    dsimp [n]
    omega
  have hgt : j < K * (j / K + 1) := by
    have hdecomp := Nat.div_add_mod j K
    have hmod : j % K < K := Nat.mod_lt j hK
    have hexp : K * (j / K + 1) = K * (j / K) + K := by ring
    omega
  have htwo : 2 * j < 2 * (K * (j / K + 1)) :=
    Nat.mul_lt_mul_of_pos_left hgt (by decide)
  have hfactor : 2 * (K * (j / K + 1)) = (2 * K) * (j / K + 1) := by ring
  have hLfactor : L * (j / K + 1) = (2 * (K + 1)) * (j / K + 1) := rfl
  have hscale : (2 * K) * (j / K + 1) ≤ (2 * (K + 1)) * (j / K + 1) :=
    Nat.mul_le_mul_right (j / K + 1) (by omega)
  have hqle : (j / K + 1) ≤
      ((Finset.range n).filter fun i => good i = false).card := hblow
  have hbadmul := Nat.mul_le_mul_left L hqle
  have hnle : n ≤ 2 * j + 1 := by
    have hle : j / K ≤ j := Nat.div_le_self j K
    dsimp [n]
    omega
  omega
