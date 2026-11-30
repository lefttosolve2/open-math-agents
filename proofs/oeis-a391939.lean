-- Adapted from lefttosolve2/open-math-agents#97486 (Apache-2.0); modified.
import OMAStatements.S_oeis_a391939
import Mathlib

open OMA.S_oeis_a391939

theorem OMA.solution : type_of% @OMA.S_oeis_a391939.main := by
  intro c hc
  have hinf : (setOf Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have hpp : ∀ n, (Nat.nth Nat.Prime n).Prime := fun n => Nat.prime_nth_prime n
  have hmono : ∀ a b, a ≤ b → Nat.nth Nat.Prime a ≤ Nat.nth Nat.Prime b :=
    fun a b h => (Nat.nth_le_nth hinf).2 h
  have hid : ∀ n, n ≤ Nat.nth Nat.Prime n := fun n => (Nat.nth_strictMono hinf).id_le n
  have hbert : ∀ J, Nat.nth Nat.Prime (J+1) ≤ 2 * Nat.nth Nat.Prime J := by
    intro J
    obtain ⟨p, hp, h1, h2⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime J) (hpp J).pos.ne'
    have hc1 : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
    have hlt : J < Nat.count Nat.Prime p := by
      by_contra hcon
      push_neg at hcon
      have := hmono _ _ hcon
      omega
    have := hmono (J+1) _ hlt
    omega
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ, ∀ r, P r = ∏ t ∈ Finset.range r, Nat.nth Nat.Prime t :=
    ⟨_, fun _ => rfl⟩
  have hP0 : P 0 = 1 := by rw [hP]; simp
  have hPs : ∀ r, P (r+1) = P r * Nat.nth Nat.Prime r := by
    intro r
    rw [hP, hP, Finset.prod_range_succ]
  have hPpos : ∀ r, 0 < P r := by
    intro r
    induction r with
    | zero => rw [hP0]; norm_num
    | succ r ih => rw [hPs]; exact Nat.mul_pos ih (hpp r).pos
  have hPmono : Monotone P := by
    apply monotone_nat_of_le_succ
    intro r
    rw [hPs]
    have := (hpp r).pos
    nlinarith [hPpos r]
  have hPlt : ∀ r, r < P r := by
    intro r
    induction r with
    | zero => rw [hP0]; norm_num
    | succ r ih =>
      rw [hPs]
      nlinarith [(hpp r).two_le, ih]
  -- bound on pe
  have hH : ∀ r f i n, n < ∏ t ∈ Finset.range r, Nat.nth Nat.Prime (i+t) →
      pe f i n ≤ Nat.nth Nat.Prime (i+r) ^ ps f i n := by
    intro r
    induction r with
    | zero =>
      intro f i n hn
      simp at hn
      subst hn
      cases f <;> simp [pe, ps]
    | succ r ih =>
      intro f i n hn
      cases f with
      | zero => simp [pe, ps]
      | succ f =>
        by_cases h0 : n = 0
        · subst h0; simp [pe, ps]
        · have hprod : ∏ t ∈ Finset.range r, Nat.nth Nat.Prime (i+(t+1))
              = ∏ t ∈ Finset.range r, Nat.nth Nat.Prime (i+1+t) :=
            Finset.prod_congr rfl (fun t _ => by rw [show i+1+t = i+(t+1) by omega])
          rw [Finset.prod_range_succ', hprod] at hn
          have hdiv : n / Nat.nth Nat.Prime i
              < ∏ t ∈ Finset.range r, Nat.nth Nat.Prime (i+1+t) := by
            rw [Nat.div_lt_iff_lt_mul (hpp i).pos]
            simpa using hn
          have h1 := ih f (i+1) (n / Nat.nth Nat.Prime i) hdiv
          rw [show i+1+r = i+(r+1) by omega] at h1
          have hle : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime (i+(r+1)) :=
            hmono _ _ (by omega)
          simp only [pe, ps, h0, if_false, ↓reduceIte]
          calc _ ≤ Nat.nth Nat.Prime (i+(r+1)) ^ (n % Nat.nth Nat.Prime i)
                * Nat.nth Nat.Prime (i+(r+1)) ^ ps f (i+1) (n / Nat.nth Nat.Prime i) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left hle _) h1
            _ = _ := (pow_add _ _ _).symm
  have hAbound : ∀ k r, k < P r → A276086 k ≤ Nat.nth Nat.Prime r ^ A276150 k := by
    intro k r h
    rw [hP] at h
    have h' : k < ∏ t ∈ Finset.range r, Nat.nth Nat.Prime (0+t) := by simpa using h
    have := hH r k 0 k h'
    rw [Nat.zero_add] at this
    exact this
  -- growth
  have hG : ∀ M : ℕ, ∃ S0, ∀ s, S0 ≤ s → Nat.nth Nat.Prime s ^ M < P s := by
    intro M
    obtain ⟨J1, hJ1⟩ : ∃ J1, J1 = 2^(M+1) := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C, C = Nat.nth Nat.Prime J1 ^ M := ⟨_, rfl⟩
    have hCpos : 0 < C := by rw [hC]; exact pow_pos (hpp _).pos _
    have key : ∀ d, Nat.nth Nat.Prime (J1+d) ^ M * 2^d ≤ C * P (J1+d) := by
      intro d
      induction d with
      | zero =>
        simp only [Nat.add_zero, pow_zero, mul_one]
        rw [hC]
        nlinarith [hPpos J1, Nat.zero_le (Nat.nth Nat.Prime J1 ^ M)]
      | succ d ih =>
        have hJ : 2^(M+1) ≤ Nat.nth Nat.Prime (J1+d) :=
          calc 2^(M+1) = J1 := hJ1.symm
            _ ≤ J1 + d := Nat.le_add_right _ _
            _ ≤ _ := hid _
        have hb := hbert (J1+d)
        show Nat.nth Nat.Prime (J1+d+1) ^ M * 2^(d+1) ≤ C * P (J1+d+1)
        calc Nat.nth Nat.Prime (J1+d+1) ^ M * 2^(d+1)
            ≤ (2 * Nat.nth Nat.Prime (J1+d)) ^ M * 2^(d+1) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb M)
          _ = 2^(M+1) * (Nat.nth Nat.Prime (J1+d) ^ M * 2^d) := by ring
          _ ≤ Nat.nth Nat.Prime (J1+d) * (Nat.nth Nat.Prime (J1+d) ^ M * 2^d) :=
              Nat.mul_le_mul_right _ hJ
          _ ≤ Nat.nth Nat.Prime (J1+d) * (C * P (J1+d)) := Nat.mul_le_mul_left _ ih
          _ = C * (P (J1+d) * Nat.nth Nat.Prime (J1+d)) := by ring
          _ = C * P (J1+d+1) := by rw [hPs]
    refine ⟨J1 + C, fun s hs => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show J1 ≤ s by omega)
    have hdC : C ≤ d := by omega
    have h2d : d < 2^d := by
      first
        | exact Nat.lt_two_pow_self
        | exact Nat.lt_two_pow_self d
        | exact Nat.lt_two_pow d
    have hC2 : C < 2^d := lt_of_le_of_lt hdC h2d
    have hApos : 0 < Nat.nth Nat.Prime (J1+d) ^ M := pow_pos (hpp _).pos _
    by_contra hcon
    push_neg at hcon
    have h3 : C * P (J1+d) ≤ C * Nat.nth Nat.Prime (J1+d) ^ M :=
      Nat.mul_le_mul_left _ hcon
    have h4 : Nat.nth Nat.Prime (J1+d) ^ M * C < Nat.nth Nat.Prime (J1+d) ^ M * 2^d :=
      mul_lt_mul_of_pos_left hC2 hApos
    nlinarith [h3, h4, key d]
  -- derivative bound
  have hadb : ∀ k, 1 < k → ¬ k.Prime → k ≤ (ad k)^2 := by
    intro k hk hnp
    have hk0 : k ≠ 0 := by omega
    have hp : (Nat.minFac k).Prime := Nat.minFac_prime (by omega)
    have hsq : (Nat.minFac k)^2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
    obtain ⟨m, hm⟩ := Nat.minFac_dvd k
    obtain ⟨p, hpdef⟩ : ∃ p, p = Nat.minFac k := ⟨_, rfl⟩
    rw [← hpdef] at hp hsq hm
    have hdvd : p ∣ k := ⟨m, hm⟩
    have hmem : p ∈ k.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hdvd, hk0⟩
    have hmeq : k / p = m := by
      rw [hm]; exact Nat.mul_div_cancel_left m hp.pos
    have hpm : p ≤ m := by
      have h1 : p * p ≤ p * m := by nlinarith [hsq, hm]
      exact Nat.le_of_mul_le_mul_left h1 hp.pos
    have hterm : k.factorization p * (k / p) ≤ ad k := by
      unfold ad
      exact Finset.single_le_sum (f := fun q => k.factorization q * (k / q))
        (fun _ _ => Nat.zero_le _) hmem
    have hfac : 0 < k.factorization p := hp.factorization_pos_of_dvd hk0 hdvd
    rw [hmeq] at hterm
    have hm' : m ≤ ad k := le_trans (by nlinarith [hfac]) hterm
    calc k = p * m := hm
      _ ≤ m * m := Nat.mul_le_mul_right m hpm
      _ ≤ ad k * ad k := Nat.mul_le_mul hm' hm'
      _ = ad k ^ 2 := (sq _).symm
  -- main
  obtain ⟨S0, hS0⟩ := hG (4*c)
  apply Set.Finite.subset (Set.finite_Iio (P S0))
  intro k hk
  have hk' : IsTerm k ∧ A276150 k = c := hk
  obtain ⟨hT, hc'⟩ := hk'
  unfold IsTerm at hT
  obtain ⟨hk1, hnp, hle⟩ := hT
  simp only [Set.mem_Iio]
  by_contra hcon
  push_neg at hcon
  classical
  have hex : ∃ r, k < P r := ⟨k, hPlt k⟩
  have hgt' : S0 < Nat.find hex := by
    by_contra h
    push_neg at h
    have := hPmono h
    have h2 := Nat.find_spec hex
    omega
  obtain ⟨r0, hr0, hmin, hgt⟩ : ∃ r0, k < P r0 ∧ (∀ m < r0, ¬ k < P m) ∧ S0 < r0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm, hgt'⟩
  obtain ⟨s, rfl⟩ : ∃ s, r0 = s + 1 := ⟨r0 - 1, by omega⟩
  have hs0 : S0 ≤ s := by omega
  have hPsk : P s ≤ k := not_lt.1 (hmin s (by omega))
  have hA := hAbound k (s+1) hr0
  rw [hc'] at hA
  have h5 : A276086 k ≤ (Nat.nth Nat.Prime s * Nat.nth Nat.Prime s)^c :=
    le_trans hA (Nat.pow_le_pow_left
      (le_trans (hbert s) (Nat.mul_le_mul_right _ (hpp s).two_le)) c)
  have h6 : k ≤ (Nat.nth Nat.Prime s)^(4*c) :=
    calc k ≤ (ad k)^2 := hadb k hk1 hnp
      _ ≤ (A276086 k)^2 := Nat.pow_le_pow_left hle 2
      _ ≤ ((Nat.nth Nat.Prime s * Nat.nth Nat.Prime s)^c)^2 := Nat.pow_le_pow_left h5 2
      _ = (Nat.nth Nat.Prime s)^(4*c) := by ring
  have h7 := hS0 s hs0
  exact lt_irrefl _ (lt_of_le_of_lt (le_trans hPsk h6) h7)
