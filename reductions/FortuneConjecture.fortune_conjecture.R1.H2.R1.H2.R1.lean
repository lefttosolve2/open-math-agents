import OMAReductions.R_FortuneConjecture_fortune_conjecture_R1_H2_R1

-- Credit: @ledester
/- Since the lower bound on a surviving least factor includes the
interval width, only the last multiple below the endpoint can occur.
The power cutoff ensures its complementary quotient is prime. -/
namespace OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1_H2_R1
open Finset

def H1 : Prop := ∀ n : ℕ, 4 ≤ n →
  let P := primorial (Nat.nth Nat.Prime n)
  let l := Nat.nth Nat.Prime (n+1)
  let N := P+l^2
  l < 2 * ((Ioo (P+2) N).filter fun m => l^2 ≤ m.minFac ∧ N^5 ≤ m.minFac^11).card

def H2 : Prop := ∀ n : ℕ, 4 ≤ n →
  let P := primorial (Nat.nth Nat.Prime n)
  let l := Nat.nth Nat.Prime (n+1)
  let N := P+l^2
  2 * ((Nat.primesLE (Nat.sqrt N)).filter fun p =>
    l^2 ≤ p ∧ N^5 ≤ p^11 ∧ ((N-1)/p).Prime ∧ P+2 < p*((N-1)/p)).card ≤ l

section Proof

private theorem split_composite {m N : ℕ} (hm : 2 ≤ m) (lt : m < N)
    (cut : N^5 ≤ m.minFac^11) (hc : ¬ m.Prime) :
    ∃ q : ℕ, q.Prime ∧ m.minFac ≤ q ∧ q ≤ m ∧ m = m.minFac*q := by
  obtain ⟨q,hq⟩ := Nat.minFac_dvd m
  have hlt := (Nat.not_prime_iff_minFac_lt hm).mp hc
  have hq2 : 2 ≤ q := by
    by_contra! small
    have := Nat.mul_le_mul_left m.minFac (show q ≤ 1 by omega)
    omega
  have hd : q ∣ m := ⟨m.minFac, hq.trans (Nat.mul_comm _ _)⟩
  refine ⟨q, ?_, Nat.minFac_le_of_dvd hq2 hd, Nat.le_of_dvd (by omega) hd, hq⟩
  by_contra h
  have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
    (dvd_trans (Nat.minFac_dvd q) hd)
  have cube : m.minFac^3 ≤ m := by
    calc
      m.minFac^3 = m.minFac * m.minFac^2 := by ring
      _ ≤ m.minFac*q := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) h))
      _ = m := hq.symm
  have bound : N^5 ≤ m^5 := by
    calc
      _ ≤ m.minFac^11 := cut
      _ ≤ m.minFac^15 := Nat.pow_le_pow_right (Nat.minFac_pos m) (by decide)
      _ = (m.minFac^3)^5 := by ring
      _ ≤ m^5 := Nat.pow_le_pow_left cube 5
  exact (Nat.pow_lt_pow_left lt (by decide : 5 ≠ 0)).not_ge bound

private theorem last_multiple {m p q P w : ℕ} (hp : 0 < p) (hw : w ≤ p)
    (lo : P+2 < m) (hi : m < P+w) (eq : m = p*q) : (P+w-1)/p = q := by
  have a : q ≤ (P+w-1)/p := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm q]; omega)
  have b : (P+w-1)/p < q+1 := (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [Nat.mul_comm (q+1),Nat.mul_add,Nat.mul_one]
    omega)
  omega

theorem main : H1 → H2 → OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1.H2 := by
  intro lower upper n hn
  let P := primorial (Nat.nth Nat.Prime n)
  let l := Nat.nth Nat.Prime (n+1)
  let N := P+l^2
  let S := (Ioo (P+2) N).filter fun m => l^2 ≤ m.minFac ∧ N^5 ≤ m.minFac^11
  let B := (Nat.primesLE (Nat.sqrt N)).filter fun p =>
    l^2 ≤ p ∧ N^5 ≤ p^11 ∧ ((N-1)/p).Prime ∧ P+2 < p*((N-1)/p)
  by_contra none
  have cover : S ⊆ B.image (fun p => p*((N-1)/p)) := by
    intro m hm
    obtain ⟨hi,width,cut⟩ := mem_filter.mp hm
    obtain ⟨lo,lt⟩ := mem_Ioo.mp hi
    have comp : ¬ m.Prime := fun h => none ⟨m,h,lo,lt⟩
    obtain ⟨q,hq,hmin,_,eq⟩ := split_composite (by omega : 2 ≤ m) lt cut comp
    have he : (N-1)/m.minFac = q := last_multiple (Nat.minFac_pos m) width lo lt eq
    have root : m.minFac ≤ Nat.sqrt N := Nat.le_sqrt.mpr
      ((Nat.mul_le_mul_left _ hmin).trans (eq.symm.le.trans lt.le))
    refine mem_image.mpr ⟨m.minFac,mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨root,Nat.minFac_prime (by omega)⟩,width,cut,?_,?_⟩,?_⟩
    · rwa [he]
    · rwa [he,← eq]
    · rw [he,← eq]
  have h : S.card ≤ B.card := (card_le_card cover).trans card_image_le
  exact (lower n hn).not_ge ((Nat.mul_le_mul_left 2 h).trans (upper n hn))

end Proof
end OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1_H2_R1
