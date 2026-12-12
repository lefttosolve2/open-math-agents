import OMAStatements.S_mo_506841
import Mathlib

/-!
# Isolated base points of Kummer-preserving Cremona maps

Cancel the common local scalar on the K3 resolution. For a fixed
divisor over at most two nodes, a sequence of effective classes gives
integral inequalities. Translate the coordinates by Euclidean division
until both multiplicities are bounded by the degree. The square
identity then forces the unique reduced vector (1,0,0).
-/

namespace OMA.P506841

lemma localFactor (R : Type) [CommRing R] (P Q b : Fin 4 → R)
    (hu : (∑ j,b j * Q j) = 1) (he : ∀ i j, P i*Q j=P j*Q i) :
    ∃! a : R, (∀ i, P i = a*Q i) ∧ ∀ z : R, (∀ i, z ∣ P i) ↔ z ∣ a := by
  let a := ∑ j, b j * P j
  have ha (i) : P i = a*Q i := by
    calc
      _ = P i * (∑ j,b j * Q j) := by rw [hu,mul_one]
      _ = a*Q i := by
        unfold a
        rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        linear_combination b j * he i j
  refine ⟨a,⟨ha,fun z => ⟨?_,?_⟩⟩,?_⟩
  · exact fun h => Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (h j) _)
  · intro h i
    rw [ha]
    exact dvd_mul_of_dvd_left h _
  · rintro c ⟨hc,_⟩
    unfold a
    simp_rw [hc, ← mul_assoc, mul_comm _ c, mul_assoc]
    rw [← Finset.mul_sum,hu,mul_one]

end OMA.P506841

namespace OMA.P506841
open OMA.S_mo_506841

lemma cons (j : ℤ) : 0 ≤ j*(j-1) ∧ 0 ≤ j*(j+1) := by
  rcases lt_trichotomy j 0 with h|h|h
  · exact ⟨mul_nonneg_of_nonpos_of_nonpos h.le (by omega),
      mul_nonneg_of_nonpos_of_nonpos h.le (by omega)⟩
  · simp [h]
  · exact ⟨mul_nonneg h.le (by omega),mul_nonneg h.le (by omega)⟩

lemma least (d m n : ℤ) (hd : 0 ≤ d) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (eq : 2*d^2-m^2-n^2 = 2) (a : m ≤ d) (b : n ≤ d) :
    d = 1 ∧ m = 0 ∧ n = 0 := by
  have hd0 : 1 ≤ d := by
    by_contra! h
    have hd' : d = 0 := by omega
    rw [hd'] at eq
    nlinarith [sq_nonneg m,sq_nonneg n]
  have hd1 : d ≤ 1 := by
    by_contra! h
    by_cases hm' : m = d
    · by_cases hn' : n = d
      · rw [hm',hn'] at eq; nlinarith
      · have h1 : n ≤ d-1 := by omega
        nlinarith [mul_nonneg (by omega : 0 ≤ d-1-n) (by omega : 0 ≤ d-1+n)]
    · have h1 : m ≤ d-1 := by omega
      nlinarith [mul_nonneg (by omega : 0 ≤ d-1-m) (by omega : 0 ≤ d-1+m),
        mul_nonneg (by omega : 0 ≤ d-n) (by omega : 0 ≤ d+n)]
  have hd' : d = 1 := by omega
  rw [hd'] at eq
  exact ⟨hd', by nlinarith [sq_nonneg n], by nlinarith [sq_nonneg m]⟩

lemma classify (d m n : ℤ) : bounds d m n ↔
    ∃ k : ℤ, d = 2*k^2+1 ∧ m = 2*k*(k+1) ∧ n = 2*k*(k-1) := by
  constructor
  · rintro ⟨hs,h⟩
    have hd : 0 ≤ d := by simpa [D] using (h 0).1
    let δ := 2*d-m-n
    have hδ : 0 < δ := by
      unfold δ
      by_contra! h0
      nlinarith [sq_nonneg (m-n), mul_nonneg (by omega : 0 ≤ m+n-2*d)
        (by omega : 0 ≤ m+n+2*d)]
    let j := (m-d)/δ+1
    have lo := Int.emod_nonneg (m-d) hδ.ne'
    have hi := Int.emod_lt_of_pos (m-d) hδ
    have idiv := Int.emod_add_mul_ediv (m-d) δ
    have r1 : D d m n j - M d m n j = j*δ-(m-d) := by unfold D M δ; ring
    have r2 : D d m n j - N d m n j = (m-d)-(j-1)*δ := by unfold D N δ; ring
    have h1 : M d m n j ≤ D d m n j := by
      rw [show j*δ = δ*((m-d)/δ)+δ by unfold j; ring] at r1
      omega
    have h2 : N d m n j ≤ D d m n j := by
      rw [show (j-1)*δ = δ*((m-d)/δ) by unfold j; ring] at r2
      omega
    have eq : 2*(D d m n j)^2-(M d m n j)^2-(N d m n j)^2=2 := by
      unfold D M N
      linear_combination hs
    obtain ⟨hD,hM,hN⟩ := least _ _ _ (h j).1 (h j).2.1 (h j).2.2 eq h1 h2
    unfold D at hD
    unfold M at hM
    unfold N at hN
    refine ⟨j,?_,?_,?_⟩
    · linear_combination (1+2*j^2)*hD + j*(1-j)*hM - j*(j+1)*hN
    · linear_combination 2*j*(j+1)*hD + (1-j^2)*hM - (j^2+2*j)*hN
    · linear_combination 2*j*(j-1)*hD + (2*j-j^2)*hM + (1-j^2)*hN
  · rintro ⟨k,rfl,rfl,rfl⟩
    constructor
    · ring
    · intro j
      obtain ⟨h1,h2⟩ := cons (k-j)
      unfold D M N
      constructor
      · nlinarith [sq_nonneg (k-j)]
      · constructor
        · nlinarith
        · nlinarith

end OMA.P506841

open OMA.P506841 OMA.S_mo_506841

theorem OMA.solution : type_of% @OMA.S_mo_506841.main := by
  refine ⟨localFactor,?_,classify,?_,?_,?_⟩
  · intro j
    exact ⟨by ring, by ring, by ring, cons j⟩
  · intro d m hm h
    obtain ⟨k,rfl,rfl,hk⟩ := (classify _ _ _).mp h
    obtain h0|h1 : k = 0 ∨ k = 1 := by
      rcases mul_eq_zero.mp hk.symm with h|h <;> omega
    · simp [h0] at hm
    · norm_num [h1]
  · intro d m n hm hn h
    obtain ⟨k,rfl,rfl,rfl⟩ := (classify _ _ _).mp h
    by_cases hi : -1 ≤ k ∧ k ≤ 1
    · obtain ⟨hl,hh⟩ := hi
      interval_cases k
      · norm_num at hm
      · norm_num at hm
      · norm_num at hn
    · rcases lt_or_ge k (-1) with h|h
      · have h' : k ≤ -2 := by omega
        nlinarith
      · have h' : 2 ≤ k := by omega
        nlinarith
  · intro A B C t x s
    unfold s
    refine ⟨by ring, by ring, by ring, fun h => ?_⟩
    exact ⟨by linear_combination -h, by linear_combination x*h⟩
