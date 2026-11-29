import OMAReductions.R_Erdos396_erdos_396_R14
import Mathlib

open Finset

namespace OMAR14H1Aux

theorem kumB (p X b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * X) < b) :
    (Nat.centralBinom X).factorization p =
      ((Ico 1 b).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : X ≤ 2 * X) hb]
  congr 1
  refine Finset.filter_congr (fun j _ => ?_)
  rw [show 2 * X - X = X by omega]
  omega

theorem key (p q i j : ℕ) (hp : p.Prime) (hi : 2 * i < p) :
    (p ^ (j + 1) ≤ 2 * ((p * q + i) % p ^ (j + 1)) ↔ p ^ j ≤ 2 * (q % p ^ j)) := by
  have hp0 : 0 < p := hp.pos
  have hip : i < p := by omega
  have hmod : (p * q + i) % p ^ (j + 1) = i + p * (q % p ^ j) := by
    rw [pow_succ', Nat.mod_mul]
    have h1 : (p * q + i) % p = i := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hip
    have h2 : (p * q + i) / p = q := by
      rw [Nat.mul_add_div hp0, Nat.div_eq_of_lt hip, add_zero]
    rw [h1, h2]
  rw [hmod, pow_succ']
  generalize p ^ j = P
  generalize q % P = r
  constructor
  · intro h
    have h3 : p * P < p * (2 * r + 1) := by
      calc p * P ≤ 2 * (i + p * r) := h
        _ < p * (2 * r) + p := by nlinarith
        _ = p * (2 * r + 1) := by ring
    have := Nat.lt_of_mul_lt_mul_left h3
    omega
  · intro h
    have := Nat.mul_le_mul_left p h
    nlinarith

end OMAR14H1Aux

open OMAR14H1Aux in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R14.H1 := by
  constructor
  · intro p q i hp hi
    set N := p * q + i with hN
    set b₀ := Nat.log p (2 * N) + 1 with hb₀
    have hqN : q ≤ N := by
      rw [hN]; exact le_trans (Nat.le_mul_of_pos_left q hp.pos) (Nat.le_add_right _ _)
    rw [kumB p N (b₀ + 1) hp (by omega), kumB p q b₀ hp (by
      have := Nat.log_mono_right (b := p) (Nat.mul_le_mul_left 2 hqN)
      omega)]
    have himg : ((Ico 1 (b₀ + 1)).filter fun j => p ^ j ≤ 2 * (N % p ^ j)) =
        ((Ico 1 b₀).filter fun j => p ^ j ≤ 2 * (q % p ^ j)).image (fun j => j + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, hc⟩
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hc' := (key p q i j' hp hi).mp hc
        have hj' : 1 ≤ j' := by
          rcases Nat.eq_zero_or_pos j' with h0 | h0
          · rw [h0, pow_zero, Nat.mod_one] at hc'; omega
          · exact h0
        exact ⟨j', ⟨⟨hj', by omega⟩, hc'⟩, rfl⟩
      · rintro ⟨j', ⟨⟨h1, h2⟩, hc⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, (key p q i j' hp hi).mpr hc⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  · intro p a n hp hdvd
    rcases Nat.eq_zero_or_pos a with ha | ha
    · rw [ha]; exact Nat.zero_le _
    have hp2 := hp.two_le
    have hpa : 2 ≤ p ^ a := le_trans hp2 (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha)
    have hn : 1 ≤ n := by
      have := Nat.le_of_dvd (Nat.succ_pos n) hdvd
      omega
    rw [kumB p n (Nat.log p (2 * n) + 1) hp (Nat.lt_succ_self _)]
    calc a = (Ico 1 (a + 1)).card := by simp
      _ ≤ _ := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_Ico] at hj
        simp only [Finset.mem_filter, Finset.mem_Ico]
        have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p (by omega : j ≤ a)).trans hdvd
        have hm2 : 2 ≤ p ^ j := le_trans hp2 (by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega))
        have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdj
        have hmod : n % p ^ j + 1 = p ^ j := by
          obtain ⟨c, hc⟩ := hdj
          have hc1 : 1 ≤ c := by
            rcases Nat.eq_zero_or_pos c with h | h
            · rw [h, mul_zero] at hc; omega
            · exact h
          have hpc : p ^ j * c = p ^ j * (c - 1) + p ^ j := by
            rw [← Nat.mul_succ]; congr 1; omega
          have hn' : n = p ^ j * (c - 1) + (p ^ j - 1) := by omega
          rw [hn', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p ^ j - 1 < p ^ j)]
          omega
        refine ⟨⟨hj.1, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt (by omega))⟩, ?_⟩
        omega
