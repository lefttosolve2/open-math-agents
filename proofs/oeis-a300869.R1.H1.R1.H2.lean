import OMAReductions.R_oeis_a300869_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a300869_R1_H1_R1.H2 := by
  intro q s b hq hs hso hqs hb hbe he _
  obtain ⟨k, hkEq⟩ := even_iff_exists_two_mul.mp hbe
  have hk : 2 ≤ k := by omega
  have hb2 : b = k + k := by omega
  have hs3 : 3 ≤ s := by
    have ht := hs.two_le
    have ho := Nat.odd_iff.mp hso
    omega
  let t := s ^ k
  let G := ∑ i ∈ Finset.range k, s ^ i
  have hGpos : 0 < G := by
    have h := Finset.single_le_sum (f := fun i : ℕ => s ^ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show 0 < k by omega))
    change 1 ≤ G at h
    exact h
  have hGle : G ≤ t := by
    have hpred : s - 1 + 1 = s := Nat.sub_add_cancel (by omega)
    have hgeom : G * (s - 1) + 1 = t := by
      simpa only [hpred, G, t] using (geom_sum_mul_add (s - 1) k)
    have hmul : G ≤ G * (s - 1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left G (show 1 ≤ s - 1 by omega)
    omega
  have hremove : (∑ i ∈ Finset.range (b + 1), s ^ i) = 1 + s * (∑ i ∈ Finset.range b, s ^ i) := by
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ']
    rw [← Finset.mul_sum]
    simp [Nat.add_comm]
  have hfactor : (∑ i ∈ Finset.range b, s ^ i) = (t + 1) * G := by
    rw [hb2, Finset.sum_range_add]
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    change G + t * G = (t + 1) * G
    ring
  rw [OMA.R_oeis_a300869_R1.S_two] at he
  have hprod : q * (q + 1) = s * ((t + 1) * G) := by
    have h := he
    rw [hremove, hfactor] at h
    calc
      q * (q + 1) = q + q ^ 2 := by ring
      _ = s * ((t + 1) * G) := by omega
  have hnot : ¬ q ∣ s := by
    intro hd
    exact ((Nat.dvd_prime hs).mp hd).elim hq.ne_one hqs
  have hdvd : q ∣ s * ((t + 1) * G) := ⟨q + 1, hprod.symm⟩
  have hsplit := hq.dvd_mul.mp ((hq.dvd_mul.mp hdvd).resolve_left hnot)
  have hqt : q ≤ t + 1 := by
    rcases hsplit with hd | hd
    · exact Nat.le_of_dvd (by omega) hd
    · exact (Nat.le_of_dvd hGpos hd).trans (hGle.trans (Nat.le_succ t))
  have hupper : q * (q + 1) ≤ (t + 1) * (t + 2) := Nat.mul_le_mul hqt (by omega)
  have hbpred : b - 1 + 1 = b := Nat.sub_add_cancel (by omega)
  have hlast : (∑ i ∈ Finset.range (b + 1), s ^ i) =
      (∑ i ∈ Finset.range (b - 1), s ^ i) + s ^ (b - 1) + s ^ b := by
    have hpre : (∑ i ∈ Finset.range b, s ^ i) =
        (∑ i ∈ Finset.range (b - 1), s ^ i) + s ^ (b - 1) := by
      simpa only [hbpred] using (Finset.sum_range_succ (fun i => s ^ i) (b - 1))
    rw [Finset.sum_range_succ, hpre]
  have hfirst : 1 + s ≤ ∑ i ∈ Finset.range (b - 1), s ^ i := by
    rw [← OMA.R_oeis_a300869_R1.S_one]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have htop : s ^ b = t ^ 2 := by
    rw [hb2, pow_add]
    change t * t = t ^ 2
    ring
  have hpenultEq : s ^ (b - 1) = t * s ^ (k - 1) := by
    rw [show b - 1 = k + (k - 1) by omega, pow_add]
  have hpow : s ≤ s ^ (k - 1) := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by omega : 0 < s) (show 1 ≤ k - 1 by omega))
  have hpenult : t * 3 ≤ s ^ (b - 1) := by
    rw [hpenultEq]
    exact Nat.mul_le_mul_left t (hs3.trans hpow)
  rw [hlast, htop] at he
  nlinarith only [he, hfirst, hpenult, hs3, hupper]
