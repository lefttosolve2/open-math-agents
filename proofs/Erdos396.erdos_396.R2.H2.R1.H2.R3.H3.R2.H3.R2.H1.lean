import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos396_Up77373_H1

open Finset
open scoped BigOperators Classical

private lemma mod_pow_eq_of_digits_eq (p : ℕ) (hp : 0 < p) :
    ∀ (m a b : ℕ), (∀ r < m, (a / p ^ r) % p = (b / p ^ r) % p) → a % p ^ m = b % p ^ m := by
  intro m
  induction m with
  | zero => intro a b _; simp [Nat.mod_one]
  | succ m ih =>
    intro a b hdig
    have h0 : a % p = b % p := by simpa using hdig 0 (by omega)
    have hq : (a / p) % p ^ m = (b / p) % p ^ m := by
      apply ih
      intro r hr
      have hr' := hdig (r + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hr'
    have hsplit : ∀ x : ℕ, x % p ^ (m + 1) = x % p + p * ((x / p) % p ^ m) := by
      intro x
      rw [pow_succ', ← Nat.mod_mul_right_div_self]
      have h1 := Nat.mod_add_div (x % (p * p ^ m)) p
      rw [Nat.mod_mul_right_mod] at h1
      omega
    rw [hsplit a, hsplit b, h0, hq]

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2.H1 := by
  intro k M T p d hp hp2 hkp hkM hndvd hpT
  let D : ℕ := p ^ (d + 1)
  have hD_pos : 0 < D := pow_pos hp.pos _
  have hDT : D ≤ T := hpT
  let Q : ℕ := T / D + 1
  have hT_lt_QD : T < Q * D := by
    have hdm := Nat.div_add_mod T D
    have hlt := Nat.mod_lt T hD_pos
    dsimp only [Q]; nlinarith
  have hQD_le : Q * D ≤ 2 * T := by
    have hle := Nat.mul_div_le T D
    dsimp only [Q]; nlinarith
  let h : ℕ := (p + 1) / 2
  let S := (range T).filter (fun t =>
    (∃ i ≤ k, p ∣ M * (t + 1) - 1 - i) ∧ ∀ r : ℕ, 2 * (((M * (t + 1) - 1) / p ^ r) % p) < p)
  let B : Finset (ℕ × ℕ × (Fin d → ℕ)) :=
    (range Q) ×ˢ ((range (k + 1)) ×ˢ Fintype.piFinset (fun _ : Fin d => range h))
  let φ : ℕ → ℕ × ℕ × (Fin d → ℕ) := fun t =>
    (t / D, (M * (t + 1) - 1) % p, fun r : Fin d => ((M * (t + 1) - 1) / p ^ (r.1 + 1)) % p)
  have hcard_B : B.card = Q * (k + 1) * h ^ d := by
    dsimp only [B]
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
      Fintype.card_piFinset]
    simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hcop : Nat.Coprime D M :=
    (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (d + 1)
  have hS_le_B : S.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn φ
    · intro t ht
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht) with ⟨htT, ⟨i, hik, hpi⟩, hdig⟩
      have ht_lt : t < T := Finset.mem_range.mp htT
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩)
      · exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hD_pos).mpr (lt_trans ht_lt hT_lt_QD))
      · have hi_le : i ≤ M * (t + 1) - 1 := by
          have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
          omega
        have hdecomp : M * (t + 1) - 1 = (M * (t + 1) - 1 - i) + i := (Nat.sub_add_cancel hi_le).symm
        obtain ⟨q, hq⟩ := hpi
        have hmod : (M * (t + 1) - 1) % p = i := by
          rw [hdecomp, hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : i < p)]
        exact Finset.mem_range.mpr (by dsimp only [φ]; rw [hmod]; omega)
      · refine Fintype.mem_piFinset.mpr fun r => Finset.mem_range.mpr ?_
        have hr := hdig (r.1 + 1)
        dsimp only [φ, h]; omega
    · intro t₁ _ t₂ _ hφ
      have hdiv_eq : t₁ / D = t₂ / D := congrArg Prod.fst hφ
      have h0_eq : (M * (t₁ + 1) - 1) % p = (M * (t₂ + 1) - 1) % p :=
        congrArg (fun x => x.2.1) hφ
      have hhi_eq : ∀ r : Fin d,
          ((M * (t₁ + 1) - 1) / p ^ (r.1 + 1)) % p = ((M * (t₂ + 1) - 1) / p ^ (r.1 + 1)) % p :=
        fun r => congrFun (congrArg (fun x => x.2.2) hφ) r
      have hmodD : (M * (t₁ + 1) - 1) % D = (M * (t₂ + 1) - 1) % D := by
        apply mod_pow_eq_of_digits_eq p hp.pos (d + 1)
        intro r hr
        cases r with
        | zero => simpa using h0_eq
        | succ r' => exact hhi_eq ⟨r', by omega⟩
      have hMt_pos : ∀ t : ℕ, 1 ≤ M * (t + 1) := fun t => by
        have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
        omega
      have hmodM : (M * (t₁ + 1)) % D = (M * (t₂ + 1)) % D := by
        have h1 : (M * (t₁ + 1) - 1 + 1) % D = (M * (t₂ + 1) - 1 + 1) % D := by
          rw [Nat.add_mod, hmodD, ← Nat.add_mod]
        rwa [Nat.sub_add_cancel (hMt_pos t₁), Nat.sub_add_cancel (hMt_pos t₂)] at h1
      have hlt_D : ∀ a b : ℕ, a ≤ b → a / D = b / D → (M * (a + 1)) % D = (M * (b + 1)) % D → a = b := by
        intro a b hab hq hm
        have hsub_dvd : D ∣ M * (b - a) := by
          have hsub : M * (b + 1) - M * (a + 1) = M * (b - a) := by
            rw [Nat.mul_sub_left_distrib]
            have : M * (b + 1) = M * b + M := by ring
            have : M * (a + 1) = M * a + M := by ring
            omega
          rw [← hsub]
          have hma := Nat.div_add_mod (M * (a + 1)) D
          have hmb := Nat.div_add_mod (M * (b + 1)) D
          have hleM : M * (a + 1) ≤ M * (b + 1) := Nat.mul_le_mul_left M (by omega)
          have hqle : M * (a + 1) / D ≤ M * (b + 1) / D := Nat.div_le_div_right hleM
          refine ⟨M * (b + 1) / D - M * (a + 1) / D, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          omega
        have hdvd_ba : D ∣ b - a := hcop.dvd_of_dvd_mul_left hsub_dvd
        have hba_lt : b - a < D := by
          have ha := Nat.div_add_mod a D
          have hb := Nat.div_add_mod b D
          rw [hq] at ha
          have hma := Nat.mod_lt a hD_pos
          have hmb := Nat.mod_lt b hD_pos
          omega
        rcases eq_or_ne (b - a) 0 with h0 | hne
        · omega
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_ba
          omega
      rcases le_total t₁ t₂ with hle | hle
      · exact hlt_D t₁ t₂ hle hdiv_eq hmodM
      · exact (hlt_D t₂ t₁ hle hdiv_eq.symm hmodM.symm).symm
  have hS_nat : S.card ≤ Q * (k + 1) * h ^ d := hS_le_B.trans_eq hcard_B
  have hS_rat : (S.card : ℚ) ≤ (Q : ℚ) * ((k : ℚ) + 1) * (h : ℚ) ^ d := by
    exact_mod_cast hS_nat
  have hp_posQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hD_posQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
  have hQ_rat : (Q : ℚ) ≤ (2 * (T : ℚ)) / (D : ℚ) := by
    rw [le_div_iff₀ hD_posQ]
    exact_mod_cast hQD_le
  have hh_nat : 3 * h ≤ 2 * p := by dsimp only [h]; omega
  have hh_rat : (h : ℚ) ≤ (2 / 3 : ℚ) * (p : ℚ) := by
    have hhQ : (3 : ℚ) * (h : ℚ) ≤ 2 * (p : ℚ) := by exact_mod_cast hh_nat
    linarith
  have hhd_rat : (h : ℚ) ^ d ≤ ((2 / 3 : ℚ) * (p : ℚ)) ^ d :=
    pow_le_pow_left₀ (by positivity) hh_rat d
  have hD_eq : (D : ℚ) = (p : ℚ) ^ d * (p : ℚ) := by
    dsimp only [D]; push_cast; rw [pow_succ]
  calc (S.card : ℚ)
      ≤ (Q : ℚ) * ((k : ℚ) + 1) * (h : ℚ) ^ d := hS_rat
    _ ≤ ((2 * (T : ℚ)) / (D : ℚ)) * ((k : ℚ) + 1) * ((2 / 3 : ℚ) * (p : ℚ)) ^ d := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right hQ_rat (by positivity)
        · exact hhd_rat
        · positivity
        · positivity
    _ = (2 * ((k : ℚ) + 1) * (T : ℚ) * (2 / 3 : ℚ) ^ d) * (1 / (p : ℚ)) := by
        rw [hD_eq, mul_pow]
        field_simp [hp_posQ.ne']

end OMA.Proof_Erdos396_Up77373_H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2.H1 :=
  OMA.Proof_Erdos396_Up77373_H1.solution_aux
