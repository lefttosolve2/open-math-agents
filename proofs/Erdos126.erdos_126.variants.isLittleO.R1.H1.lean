import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1
import Mathlib

open Filter Asymptotics
open scoped Classical

lemma erdos126_prod_pos (A : Finset ℕ) :
    0 < ∏ p ∈ A.offDiag, (p.1 + p.2) := by
  apply Finset.prod_pos
  rintro ⟨a, b⟩ hp
  rw [Finset.mem_offDiag] at hp
  omega

lemma erdos126_prime_count_mono {A B : Finset ℕ} (hAB : A ⊆ B) :
    (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card ≤
      (∏ p ∈ B.offDiag, (p.1 + p.2)).primeFactors.card := by
  have hoff : A.offDiag ⊆ B.offDiag := by
    intro x hx
    rw [Finset.mem_offDiag] at hx ⊢
    exact ⟨hAB hx.1, hAB hx.2.1, hx.2.2⟩
  have hdvd : (∏ p ∈ A.offDiag, (p.1 + p.2)) ∣ ∏ p ∈ B.offDiag, (p.1 + p.2) :=
    Finset.prod_dvd_prod_of_subset A.offDiag B.offDiag (fun p => p.1 + p.2) hoff
  have hne : (∏ p ∈ B.offDiag, (p.1 + p.2)) ≠ 0 := (erdos126_prod_pos B).ne'
  exact Finset.card_le_card (Nat.primeFactors_mono hdvd hne)

lemma erdos126_maximal_mono {f : ℕ → ℕ} (hf : Erdos126.IsMaximalAddFactorsCard f)
    {m n : ℕ} (hmn : m ≤ n) : f m ≤ f n := by
  have hvalid : f m ∈ {q : ℕ | ∀ (A : Finset ℕ), A.card = n →
      q ≤ (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card} := by
    intro B hB
    obtain ⟨A, hAB, hA⟩ := Finset.exists_subset_card_eq (show m ≤ B.card by omega)
    have hmvalid := (hf m).1
    have hlow : f m ≤ (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card :=
      hmvalid A hA
    exact hlow.trans (erdos126_prime_count_mono hAB)
  exact (hf n).2 hvalid

lemma erdos126_log_le_scale {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
  have hxlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hxltR : (n : ℝ) < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by exact_mod_cast hxlt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn)
  have hlt := Real.log_lt_log hn0 hxltR
  have hp : Real.log (((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ)) =
      ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hlt2 := hp ▸ hlt
  have hlog2 : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (x := (2 : ℝ)) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hpos : 0 < ((Nat.log 2 n + 1 : ℕ) : ℝ) := by positivity
  nlinarith

lemma erdos126_envelope {n : ℕ} (hn : 2 ≤ n) :
    ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) / ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤
      2 * (n : ℝ) / Real.log (n : ℝ) := by
  let k : ℕ := Nat.log 2 n + 1
  have hn0 : 0 < n := by omega
  have hpow : 2 ^ k ≤ 2 * n := by
    dsimp [k]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (x := n) (by omega))
  have hpowR : ((2 ^ k : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hpow
  have hlogle : Real.log (n : ℝ) ≤ (k : ℝ) := by
    dsimp [k]
    exact erdos126_log_le_scale hn
  have hlogpos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hn)
  calc ((2 ^ k : ℕ) : ℝ) / (k : ℝ)
      ≤ (2 * (n : ℝ)) / (k : ℝ) :=
        div_le_div_of_nonneg_right hpowR (Nat.cast_nonneg k)
    _ ≤ (2 * (n : ℝ)) / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogpos hlogle

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R1.H1 := by
  intro hdy f hf
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hdy (ε / 2) hε2)
  filter_upwards [eventually_ge_atTop (max 2 (2 ^ K))] with n hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnK : 2 ^ K ≤ n := (le_max_right _ _).trans hn
  let k : ℕ := Nat.log 2 n + 1
  have hkK : K ≤ k := by
    have hlog : K ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hnK
    dsimp [k]
    omega
  obtain ⟨A, hA, hcount⟩ := hK k hkK
  have hnle : n ≤ 2 ^ k := by
    dsimp [k]
    exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
  have hfmono : f n ≤ f (2 ^ k) := erdos126_maximal_mono hf hnle
  have hflow : f (2 ^ k) ≤ (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card :=
    (hf (2 ^ k)).1 A hA
  have hfn : (f n : ℝ) ≤ ((∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card : ℝ) := by
    exact_mod_cast hfmono.trans hflow
  have henv := erdos126_envelope hn2
  have hscale : (ε / 2) * ((2 : ℝ) ^ k / (k : ℝ)) ≤
      (ε / 2) * (2 * (n : ℝ) / Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by simpa [k, Nat.cast_pow] using henv) hε2.le
  have hmain : (f n : ℝ) ≤ ε * ((n : ℝ) / Real.log (n : ℝ)) := by
    calc (f n : ℝ)
        ≤ ((∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card : ℝ) := hfn
      _ ≤ (ε / 2) * ((2 : ℝ) ^ k / (k : ℝ)) := by simpa [mul_div_assoc] using hcount
      _ ≤ (ε / 2) * (2 * (n : ℝ) / Real.log (n : ℝ)) := hscale
      _ = ε * ((n : ℝ) / Real.log (n : ℝ)) := by ring
  have hlogpos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hn2)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hlogpos.le)]
  exact hmain
