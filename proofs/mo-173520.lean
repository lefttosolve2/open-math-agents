import OMAStatements.S_mo_173520
import Mathlib

open OMA.S_mo_173520

theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b hab ha hb
  have hab' : a + b ≤ a * b := by nlinarith
  constructor
  · rintro ⟨i, j, h⟩
    have e : a * b = (i+1) * a + (j+1) * b := by
      have h' : a * b = i * a + j * b + a + b := by
        generalize a * b = P at h hab' ⊢
        generalize i * a = Q at h ⊢
        generalize j * b = R at h ⊢
        omega
      rw [h']; ring
    have d1 : a ∣ (j+1) * b := by
      have : a ∣ (i+1) * a + (j+1) * b := e ▸ dvd_mul_right a b
      exact (Nat.dvd_add_right (dvd_mul_left a (i+1))).mp this
    have d2 : b ∣ (i+1) * a := by
      have : b ∣ (i+1) * a + (j+1) * b := e ▸ dvd_mul_left b a
      exact (Nat.dvd_add_left (dvd_mul_left b (j+1))).mp this
    have l1 : a ≤ j + 1 := Nat.le_of_dvd (by omega) (hab.dvd_of_dvd_mul_right d1)
    have l2 : b ≤ i + 1 := Nat.le_of_dvd (by omega) (hab.symm.dvd_of_dvd_mul_right d2)
    have p1 : b * a ≤ (i+1) * a := Nat.mul_le_mul_right a l2
    have p2 : a * b ≤ (j+1) * b := Nat.mul_le_mul_right b l1
    have : 0 < a * b := by positivity
    nlinarith
  · intro k hk
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hab.symm ha
    set j := (m * k) % a with hjdef
    have hj : j < a := Nat.mod_lt _ (by omega)
    have h1 : j * b ≡ m * k * b [MOD a] := (Nat.mod_modEq (m*k) a).mul_right b
    have h2 : b * m ≡ 1 [MOD a] := by
      unfold Nat.ModEq; rw [hm, Nat.mod_eq_of_lt ha]
    have h3 : m * k * b ≡ k [MOD a] := by
      have := h2.mul_left k
      rw [mul_one] at this
      calc m * k * b = k * (b * m) := by ring
        _ ≡ k [MOD a] := this
    have h4 : j * b ≡ k [MOD a] := h1.trans h3
    have hjb1 : (j + 1) * b ≤ a * b := Nat.mul_le_mul_right b hj
    rw [Nat.succ_mul] at hjb1
    have hlt : j * b < k + a := by
      generalize a * b = P at hk hab' hjb1 ⊢
      generalize j * b = Q at hjb1 ⊢
      omega
    have hle : j * b ≤ k := by
      by_contra hc
      push_neg at hc
      have hd : a ∣ j * b - k := (Nat.modEq_iff_dvd' hc.le).mp h4.symm
      have hpos : 0 < j * b - k := by omega
      have := Nat.le_of_dvd hpos hd
      generalize j * b = Q at hc hlt hpos this
      omega
    obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hle).mp h4
    refine ⟨i, j, ?_⟩
    rw [mul_comm i a]
    generalize j * b = Q at hi hle ⊢
    generalize a * i = R at hi ⊢
    omega
