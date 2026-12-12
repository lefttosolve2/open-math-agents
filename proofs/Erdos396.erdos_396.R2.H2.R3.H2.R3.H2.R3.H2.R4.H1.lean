import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4
import Mathlib

private lemma digits_sum_add_le {p : ℕ} (hp : 2 ≤ p) :
    ∀ m a b : ℕ, a + b ≤ m →
      (Nat.digits p (a + b)).sum ≤ (Nat.digits p a).sum + (Nat.digits p b).sum := by
  intro m
  induction m with
  | zero =>
    intro a b hab
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    simp
  | succ m ih =>
    intro a b hab
    by_cases h0 : a + b = 0
    · rw [h0]; simp
    · have hdig_ab : (Nat.digits p (a + b)).sum =
          (a + b) % p + (Nat.digits p ((a + b) / p)).sum := by
        rw [Nat.digits_def' (by omega) (by omega), List.sum_cons]
      have hdig_a : (Nat.digits p a).sum = a % p + (Nat.digits p (a / p)).sum := by
        by_cases ha : a = 0
        · subst ha; simp
        · rw [Nat.digits_def' (by omega) (by omega), List.sum_cons]
      have hdig_b : (Nat.digits p b).sum = b % p + (Nat.digits p (b / p)).sum := by
        by_cases hb : b = 0
        · subst hb; simp
        · rw [Nat.digits_def' (by omega) (by omega), List.sum_cons]
      rw [hdig_ab, hdig_a, hdig_b]
      by_cases hc : a % p + b % p < p
      · have hmod : (a + b) % p = a % p + b % p := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hc]
        have hdiv : (a + b) / p = a / p + b / p := by
          rw [Nat.add_div (by omega), if_neg (by omega), add_zero]
        have hlt : a / p + b / p ≤ m := by
          have := Nat.div_lt_self (by omega : 0 < a + b) (by omega : 1 < p)
          omega
        have hrec := ih (a / p) (b / p) hlt
        rw [hmod, hdiv]
        omega
      · have ha' := Nat.mod_lt a (by omega : 0 < p)
        have hb' := Nat.mod_lt b (by omega : 0 < p)
        have hmod : (a + b) % p = a % p + b % p - p := by
          rw [Nat.add_mod, Nat.mod_eq_sub_mod (by omega : p ≤ a % p + b % p),
            Nat.mod_eq_of_lt (by omega)]
        have hdiv : (a + b) / p = (a / p + b / p) + 1 := by
          rw [Nat.add_div (by omega), if_pos (by omega)]
        have hda := Nat.div_add_mod a p
        have hdb := Nat.div_add_mod b p
        have hsum_ge : 2 * (a / p + b / p + 1) ≤ a + b := by
          have hmul : 2 * (a / p + b / p) ≤ p * (a / p) + p * (b / p) := by
            have h1 := Nat.mul_le_mul_right (a / p) hp
            have h2 := Nat.mul_le_mul_right (b / p) hp
            omega
          omega
        have hlt1 : a / p + b / p + 1 ≤ m := by omega
        have hrec1 := ih (a / p + b / p) 1 hlt1
        have hrec2 := ih (a / p) (b / p) (by omega)
        have hdig1 : (Nat.digits p 1).sum = 1 := by
          rw [Nat.digits_of_lt p 1 (by omega) (by omega)]
          simp
        rw [hmod, hdiv]
        omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4.H1 := by
  intro p n hp hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hval : 1 ≤ padicValNat p ((n + n).choose n) := by
    rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose]
    exact one_le_padicValNat_of_dvd (Nat.centralBinom_ne_zero n) hdvd
  have hleg := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  have hsub_le : (Nat.digits p (n + n)).sum ≤ (Nat.digits p n).sum + (Nat.digits p n).sum :=
    digits_sum_add_le hp.two_le (n + n) n n le_rfl
  have hpos : 0 < (p - 1) * padicValNat p ((n + n).choose n) :=
    Nat.mul_pos (by have := hp.two_le; omega) (by omega)
  rw [two_mul, two_mul]
  omega
