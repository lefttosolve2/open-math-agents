import OMAStatements.S_mse_447334

namespace OMA.S_mse_447334

private lemma exists_crt_fin :
    ∀ (k : ℕ) (m a : Fin k → ℕ),
      Pairwise (fun i j => Nat.Coprime (m i) (m j)) →
      ∃ x : ℕ, ∀ i : Fin k, x ≡ a i [MOD m i]
  | 0, _, _, _ => ⟨0, fun i => Fin.elim0 i⟩
  | k + 1, m, a, hcop => by
    have hcop' : Pairwise (fun i j : Fin k => Nat.Coprime (m i.castSucc) (m j.castSucc)) :=
      fun i j hij => hcop (fun h => hij (Fin.castSucc_inj.mp h))
    obtain ⟨x₀, hx₀⟩ := exists_crt_fin k (fun i => m i.castSucc) (fun i => a i.castSucc) hcop'
    let M : ℕ := ∏ i : Fin k, m i.castSucc
    have hcopM : Nat.Coprime M (m (Fin.last k)) := by
      apply Nat.Coprime.prod_left
      intro i _
      exact hcop (Fin.castSucc_lt_last i).ne
    let cr := Nat.chineseRemainder hcopM x₀ (a (Fin.last k))
    refine ⟨cr.1, fun i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · exact cr.2.2
    · intro j
      have hdvd : m j.castSucc ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      exact (cr.2.1.of_dvd hdvd).trans (hx₀ j)

private lemma prime_nth (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma prime_nth_injective : Function.Injective (Nat.nth Nat.Prime) :=
  Nat.nth_injective Nat.infinite_setOfPred_prime

private lemma good_mono {n e₁ e₂ : ℕ} (hle : e₁ ≤ e₂) (h : Good n e₁) : Good n e₂ := by
  intro n' hn'
  obtain ⟨p, p', hp, hp', h1, h2, h3, h4, hcop⟩ := h n' hn'
  exact ⟨p, p', hp, hp', le_trans (Nat.sub_le_sub_left hle n) h1, h2,
    le_trans (Nat.sub_le_sub_left hle n') h3, h4, hcop⟩

private lemma good_self {n : ℕ} (hn : 1 ≤ n) : Good n n := by
  intro n' hn'
  refine ⟨1, n', by omega, by omega, by omega, hn, Nat.sub_le n' n, le_rfl,
    Nat.coprime_one_left n'⟩

end OMA.S_mse_447334

theorem OMA.solution : type_of% @OMA.S_mse_447334.main := by
  intro C N
  let K := C + 1
  let q : Fin K → Fin K → ℕ := fun i j => Nat.nth Nat.Prime (i.1 * K + j.1)
  have hq_prime : ∀ i j, (q i j).Prime := fun i j => OMA.S_mse_447334.prime_nth _
  have hq_inj : ∀ i₁ j₁ i₂ j₂, q i₁ j₁ = q i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ h
    have heq := OMA.S_mse_447334.prime_nth_injective h
    have hi : i₁.1 = i₂.1 := by
      have hj1 : j₁.1 < K := j₁.2
      have hj2 : j₂.1 < K := j₂.2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    have hj : j₁.1 = j₂.1 := by
      rw [hi] at heq
      omega
    exact ⟨Fin.ext hi, Fin.ext hj⟩
  let M : Fin K → ℕ := fun i => ∏ j : Fin K, q i j
  let M' : Fin K → ℕ := fun j => ∏ i : Fin K, q i j
  have hcopM : Pairwise (fun i₁ i₂ => Nat.Coprime (M i₁) (M i₂)) := by
    intro i₁ i₂ hne
    apply Nat.Coprime.prod_left
    intro j₁ _
    apply Nat.Coprime.prod_right
    intro j₂ _
    exact (Nat.coprime_primes (hq_prime i₁ j₁) (hq_prime i₂ j₂)).mpr fun h =>
      hne (hq_inj i₁ j₁ i₂ j₂ h).1
  have hcopM' : Pairwise (fun j₁ j₂ => Nat.Coprime (M' j₁) (M' j₂)) := by
    intro j₁ j₂ hne
    apply Nat.Coprime.prod_left
    intro i₁ _
    apply Nat.Coprime.prod_right
    intro i₂ _
    exact (Nat.coprime_primes (hq_prime i₁ j₁) (hq_prime i₂ j₂)).mpr fun h =>
      hne (hq_inj i₁ j₁ i₂ j₂ h).2
  obtain ⟨x₀, hx₀⟩ := OMA.S_mse_447334.exists_crt_fin K M (fun i => i.1) hcopM
  obtain ⟨y₀, hy₀⟩ := OMA.S_mse_447334.exists_crt_fin K M' (fun j => j.1) hcopM'
  let P : ℕ := ∏ i : Fin K, M i
  let P' : ℕ := ∏ j : Fin K, M' j
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (hq_prime i j).pos
  have hP'_pos : 0 < P' := Finset.prod_pos fun j _ => Finset.prod_pos fun i _ => (hq_prime i j).pos
  let n : ℕ := x₀ + max N (C + 1) * P
  let n' : ℕ := y₀ + n * P'
  have hn_ge_N : N ≤ n := by
    have h1 : max N (C + 1) ≤ max N (C + 1) * P := Nat.le_mul_of_pos_right _ hP_pos
    have h2 : N ≤ max N (C + 1) := le_max_left _ _
    omega
  have hn_ge_C1 : C + 1 ≤ n := by
    have h1 : max N (C + 1) ≤ max N (C + 1) * P := Nat.le_mul_of_pos_right _ hP_pos
    have h2 : C + 1 ≤ max N (C + 1) := le_max_right _ _
    omega
  have hn'_ge_n : n ≤ n' := by
    have h1 : n ≤ n * P' := Nat.le_mul_of_pos_right _ hP'_pos
    omega
  have hnotGood : ¬ OMA.S_mse_447334.Good n C := by
    intro hG
    obtain ⟨p, p', _, _, hp1, hp2, hp'1, hp'2, hcop⟩ := hG n' hn'_ge_n
    let i : Fin K := ⟨n - p, by omega⟩
    let j : Fin K := ⟨n' - p', by omega⟩
    have hq_dvd_M : q i j ∣ M i := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hq_dvd_M' : q i j ∣ M' j := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hM_dvd_P : M i ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hM'_dvd_P' : M' j ∣ P' := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hmod_n : n ≡ i.1 [MOD q i j] := by
      have h1 : x₀ + max N (C + 1) * P ≡ x₀ + 0 [MOD M i] :=
        Nat.ModEq.add_left x₀ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hM_dvd_P _))
      have h2 : n ≡ i.1 [MOD M i] := by
        simpa [n] using h1.trans (hx₀ i)
      exact h2.of_dvd hq_dvd_M
    have hmod_n' : n' ≡ j.1 [MOD q i j] := by
      have h1 : y₀ + n * P' ≡ y₀ + 0 [MOD M' j] :=
        Nat.ModEq.add_left y₀ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hM'_dvd_P' _))
      have h2 : n' ≡ j.1 [MOD M' j] := by
        simpa [n'] using h1.trans (hy₀ j)
      exact h2.of_dvd hq_dvd_M'
    have hdvd_p : q i j ∣ p := by
      have hsub : p + i.1 = n := by dsimp [i]; omega
      have hmod : p + i.1 ≡ 0 + i.1 [MOD q i j] := by
        simpa [hsub] using hmod_n
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' i.1 hmod)
    have hdvd_p' : q i j ∣ p' := by
      have hsub : p' + j.1 = n' := by dsimp [j]; omega
      have hmod : p' + j.1 ≡ 0 + j.1 [MOD q i j] := by
        simpa [hsub] using hmod_n'
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' j.1 hmod)
    have hdvd_gcd : q i j ∣ Nat.gcd p p' := Nat.dvd_gcd hdvd_p hdvd_p'
    rw [hcop.gcd_eq_one] at hdvd_gcd
    exact (hq_prime i j).not_dvd_one hdvd_gcd
  refine ⟨n, hn_ge_N, ?_⟩
  have hne : {e : ℕ | OMA.S_mse_447334.Good n e}.Nonempty :=
    ⟨n, OMA.S_mse_447334.good_self (by omega)⟩
  have hle : C + 1 ≤ OMA.S_mse_447334.d n := by
    apply le_csInf hne
    intro e he
    by_contra hlt
    have hleC : e ≤ C := by omega
    exact hnotGood (OMA.S_mse_447334.good_mono hleC he)
  omega
