import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H2_R1.H2 := by
  intro k N p hk hp hNp S hsub hno a d hd him
  have hp0 : 0 < p := hp.pos
  have hex : ∀ i, i < k → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    simpa [Finset.mem_image] using him i hi
  let s : ℕ → ℕ := fun i => if h : i < k then Classical.choose (hex i h) else 0
  have hs : ∀ i, i < k → s i ∈ S := by
    intro i hi
    unfold s
    rw [dif_pos hi]
    exact (Classical.choose_spec (hex i hi)).1
  have heq : ∀ i, i < k → (s i : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    unfold s
    rw [dif_pos hi]
    exact (Classical.choose_spec (hex i hi)).2
  have hsp : ∀ i, i < k → 1 ≤ s i ∧ s i ≤ N := by
    intro i hi
    have h := hsub (hs i hi)
    simpa [Finset.mem_Icc] using h
  have hstep : ∀ i, i + 1 < k → ((s (i + 1) : ℤ) - (s i : ℤ) : ZMod p) = d := by
    intro i hi
    have h1 := heq (i + 1) hi
    have h0 := heq i (by omega)
    calc
      ((s (i + 1) : ℤ) - (s i : ℤ) : ZMod p)
          = ((s (i + 1) : ℤ) : ZMod p) - ((s i : ℤ) : ZMod p) := by rw [Int.cast_sub]
      _ = (s (i + 1) : ZMod p) - (s i : ZMod p) := by rw [Int.cast_natCast, Int.cast_natCast]
      _ = (a + ((i + 1 : ℕ) : ZMod p) * d) - (a + (i : ZMod p) * d) := by rw [h1, h0]
      _ = d := by push_cast; ring
  let z : ℕ → ℤ := fun i => (s (i + 1) : ℤ) - (s i : ℤ)
  have hzcast : ∀ i, i + 1 < k → (z i : ZMod p) = d := by
    intro i hi
    exact hstep i hi
  have hbound : ∀ i, i + 1 < k → (z i).natAbs ≤ N - 1 := by
    intro i hi
    have ha := hsp (i + 1) hi
    have hb := hsp i (by omega)
    by_cases hle : (s i : ℤ) ≤ s (i + 1)
    · have hnn : 0 ≤ z i := by
        unfold z
        exact Int.sub_nonneg_of_le hle
      have heqz : ((z i).natAbs : ℤ) = z i := Int.natAbs_of_nonneg hnn
      have hle' : z i ≤ (N : ℤ) - 1 := by
        unfold z
        have h1 : (s (i + 1) : ℤ) ≤ N := by exact_mod_cast ha.2
        have h2 : (1 : ℤ) ≤ s i := by exact_mod_cast hb.1
        omega
      have : ((z i).natAbs : ℤ) ≤ (N : ℤ) - 1 := by
        rw [heqz]
        exact hle'
      exact_mod_cast this
    · have hle' : (s (i + 1) : ℤ) ≤ s i := le_of_not_ge hle
      have hnn : 0 ≤ (s i : ℤ) - s (i + 1) := Int.sub_nonneg_of_le hle'
      have heqz : ((z i).natAbs : ℤ) = (s i : ℤ) - s (i + 1) := by
        have : z i = -((s i : ℤ) - s (i + 1)) := by
          unfold z
          ring
        rw [this, Int.natAbs_neg, Int.natAbs_of_nonneg hnn]
      have hle'' : (s i : ℤ) - s (i + 1) ≤ (N : ℤ) - 1 := by
        have h1 : (s i : ℤ) ≤ N := by exact_mod_cast hb.2
        have h2 : (1 : ℤ) ≤ s (i + 1) := by exact_mod_cast ha.1
        omega
      have : ((z i).natAbs : ℤ) ≤ (N : ℤ) - 1 := by
        rw [heqz]
        exact hle''
      exact_mod_cast this
  have hzeq : ∀ i, i + 1 < k → z i = z 0 := by
    intro i hi
    have hdiv : (p : ℤ) ∣ z 0 - z i :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (z i) (z 0) p).mp
        (by rw [hzcast i hi, hzcast 0 (by omega)])
    have hlt : (z 0 - z i).natAbs < (p : ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      have htri := Int.natAbs_sub_le (z 0) (z i)
      have h1 := hbound i hi
      have h0b := hbound 0 (by omega)
      have hsum : (z 0).natAbs + (z i).natAbs < p := by
        have hle2 : (z 0).natAbs + (z i).natAbs ≤ (N - 1) + (N - 1) := Nat.add_le_add h0b h1
        have hltp : (N - 1) + (N - 1) < p := by omega
        omega
      exact Nat.lt_of_le_of_lt htri hsum
    have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hlt
    exact (sub_eq_zero.mp hzero).symm
  have hδ : z 0 ≠ 0 := by
    intro hz
    have : d = 0 := by
      rw [← hzcast 0 (by omega), hz]
      rfl
    exact hd this
  have hrec : ∀ i, i < k → (s i : ℤ) = (s 0 : ℤ) + (i : ℤ) * z 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      ring
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have hz := hzeq i (by omega)
      have hnext : (s (i + 1) : ℤ) = (s i : ℤ) + z i := by
        have hzdef : z i = (s (i + 1) : ℤ) - s i := by
          unfold z
          rfl
        exact (sub_eq_iff_eq_add').mp hzdef.symm
      calc
        (s (i + 1) : ℤ) = (s i : ℤ) + z i := hnext
        _ = (s i : ℤ) + z 0 := by rw [hz]
        _ = (s 0 : ℤ) + (i : ℤ) * z 0 + z 0 := by rw [ih']
        _ = (s 0 : ℤ) + ((i + 1 : ℕ) : ℤ) * z 0 := by push_cast; ring
  by_cases hpos : 0 < z 0
  · set d0 : ℕ := (z 0).natAbs
    have hdpos : 0 < d0 := by
      have hne : d0 ≠ 0 := by
        intro h
        exact hδ (Int.natAbs_eq_zero.mp h)
      omega
    have hzpos : z 0 = d0 := Int.eq_natAbs_of_nonneg (le_of_lt hpos)
    apply hno
    refine ⟨s 0, d0, hdpos, ?_⟩
    intro i hi
    have heqi : (s i : ℤ) = (s 0 + i * d0 : ℕ) := by
      calc
        (s i : ℤ) = (s 0 : ℤ) + (i : ℤ) * z 0 := hrec i hi
        _ = (s 0 : ℤ) + (i : ℤ) * d0 := by rw [hzpos]
        _ = (s 0 + i * d0 : ℕ) := by push_cast; ring
    have hnat : s i = s 0 + i * d0 := by exact_mod_cast heqi
    rw [← hnat]
    exact hs i hi
  · have hneg : z 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hδ
    set d0 : ℕ := (z 0).natAbs
    have hdpos : 0 < d0 := by
      have hne : d0 ≠ 0 := by
        intro h
        exact hδ (Int.natAbs_eq_zero.mp h)
      omega
    have hzneg : -z 0 = d0 := (neg_eq_iff_eq_neg).mpr (Int.eq_neg_natAbs_of_nonpos (le_of_lt hneg))
    have hrev : ∀ i, i < k → (s (k - 1 - i) : ℤ) = (s (k - 1) : ℤ) + (i : ℤ) * (-z 0) := by
      intro i hi
      have h1 := hrec (k - 1 - i) (by omega)
      have h2 := hrec (k - 1) (by omega)
      calc
        (s (k - 1 - i) : ℤ) = (s 0 : ℤ) + ((k - 1 - i : ℕ) : ℤ) * z 0 := h1
        _ = (s 0 : ℤ) + ((k - 1 : ℕ) : ℤ) * z 0 + (i : ℤ) * (-z 0) := by
          have hle : i ≤ k - 1 := by omega
          rw [Nat.cast_sub hle]
          push_cast
          ring
        _ = (s (k - 1) : ℤ) + (i : ℤ) * (-z 0) := by rw [← h2]
    apply hno
    refine ⟨s (k - 1), d0, hdpos, ?_⟩
    intro i hi
    have heqi : (s (k - 1 - i) : ℤ) = (s (k - 1) + i * d0 : ℕ) := by
      calc
        (s (k - 1 - i) : ℤ) = (s (k - 1) : ℤ) + (i : ℤ) * (-z 0) := hrev i hi
        _ = (s (k - 1) : ℤ) + (i : ℤ) * d0 := by rw [hzneg]
        _ = (s (k - 1) + i * d0 : ℕ) := by push_cast; ring
    have hnat : s (k - 1 - i) = s (k - 1) + i * d0 := by exact_mod_cast heqi
    rw [← hnat]
    exact hs (k - 1 - i) (by omega)
