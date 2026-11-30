import OMAStatements.S_mo_139457

namespace OMA_mo_139457_disproof

open OMA.S_mo_139457

/-! ### Part 1: Sum-of-two-squares prime obstruction -/

private lemma not_isGaussNorm_of_prime_mod_four {ℓ : ℕ} (hℓ : ℓ.Prime) (hmod : ℓ % 4 = 3)
    {r : ℚ} (hdvd : (ℓ : ℤ) ∣ r.num) (hndvd : ¬ ((ℓ ^ 2 : ℤ) ∣ r.num)) :
    ¬ IsGaussNorm r := by
  rintro ⟨a, b, hr⟩
  have hr_nonneg : 0 ≤ r := by
    rw [hr]
    positivity
  have hnum_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr_nonneg
  have hnum_ne : r.num ≠ 0 := by
    intro h0
    apply hndvd
    rw [h0]
    exact dvd_zero _
  set m : ℕ := r.num.natAbs with hm_def
  have hm_cast : (m : ℤ) = r.num := Int.natAbs_of_nonneg hnum_nonneg
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hnum_ne
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hdvd_m : ℓ ∣ m := by
    rw [← Int.natCast_dvd_natCast, hm_cast]
    exact hdvd
  have hndvd_m : ¬ (ℓ ^ 2 ∣ m) := by
    intro h
    apply hndvd
    rw [← hm_cast]
    exact_mod_cast h
  set d : ℕ := a.den * b.den with hd_def
  have hd_pos : 0 < d := mul_pos a.pos b.pos
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hden_ne : r.den ≠ 0 := r.pos.ne'
  set X : ℕ := (a.num * (b.den : ℤ) * (r.den : ℤ)).natAbs
  set Y : ℕ := (b.num * (a.den : ℤ) * (r.den : ℤ)).natAbs
  have hq : ((m * r.den * d ^ 2 : ℕ) : ℚ) = ((X ^ 2 + Y ^ 2 : ℕ) : ℚ) := by
    have hr' : (r.num : ℚ) / (r.den : ℚ) =
        ((a.num : ℚ) / (a.den : ℚ)) ^ 2 + ((b.num : ℚ) / (b.den : ℚ)) ^ 2 := by
      simpa only [Rat.num_div_den] using hr
    have hq_int : (r.num : ℚ) * (r.den : ℚ) * ((a.den : ℚ) * (b.den : ℚ)) ^ 2 =
        ((a.num : ℚ) * (b.den : ℚ) * (r.den : ℚ)) ^ 2 +
        ((b.num : ℚ) * (a.den : ℚ) * (r.den : ℚ)) ^ 2 := by
      have hrden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_ne
      have haden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
      have hbden : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
      field_simp at hr' ⊢
      linarith
    have hX : ((X : ℤ) : ℚ) ^ 2 = ((a.num : ℚ) * (b.den : ℚ) * (r.den : ℚ)) ^ 2 := by
      have : (X : ℤ) ^ 2 = (a.num * (b.den : ℤ) * (r.den : ℤ)) ^ 2 := Int.natAbs_sq _
      exact_mod_cast this
    have hY : ((Y : ℤ) : ℚ) ^ 2 = ((b.num : ℚ) * (a.den : ℚ) * (r.den : ℚ)) ^ 2 := by
      have : (Y : ℤ) ^ 2 = (b.num * (a.den : ℤ) * (r.den : ℤ)) ^ 2 := Int.natAbs_sq _
      exact_mod_cast this
    have hm_q : (m : ℚ) = (r.num : ℚ) := by exact_mod_cast hm_cast
    push_cast [hd_def]
    rw [hm_q, hq_int]
    have hX' : (X : ℚ) ^ 2 = ((a.num : ℚ) * (b.den : ℚ) * (r.den : ℚ)) ^ 2 := by
      simpa using hX
    have hY' : (Y : ℚ) ^ 2 = ((b.num : ℚ) * (a.den : ℚ) * (r.den : ℚ)) ^ 2 := by
      simpa using hY
    rw [hX', hY']
  have hnat : m * r.den * d ^ 2 = X ^ 2 + Y ^ 2 := Nat.cast_injective hq
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hmem : ℓ ∈ (m * r.den * d ^ 2).primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨hℓ, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd_m _) _, ?_⟩
    positivity
  have heven : Even (padicValNat ℓ (m * r.den * d ^ 2)) :=
    (Nat.eq_sq_add_sq_iff.mp ⟨X, Y, hnat⟩) ℓ hmem hmod
  have hval_mul : padicValNat ℓ (m * r.den * d ^ 2) =
      padicValNat ℓ m + padicValNat ℓ r.den + 2 * padicValNat ℓ d := by
    rw [padicValNat.mul (mul_ne_zero hm_ne hden_ne) (pow_ne_zero 2 hd_ne),
        padicValNat.mul hm_ne hden_ne,
        padicValNat.pow d 2]
  have hval_m : padicValNat ℓ m = 1 := by
    have h1 : 1 ≤ padicValNat ℓ m :=
      (padicValNat_dvd_iff_le hm_ne).mp (by simpa using hdvd_m)
    have h2 : ¬ (2 ≤ padicValNat ℓ m) := fun h =>
      hndvd_m ((padicValNat_dvd_iff_le hm_ne).mpr h)
    omega
  have hndvd_den : ¬ (ℓ ∣ r.den) := by
    intro h
    have hcop : Nat.Coprime m r.den := r.reduced
    have hd1 : ℓ ∣ Nat.gcd m r.den := Nat.dvd_gcd hdvd_m h
    rw [hcop.gcd_eq_one] at hd1
    exact hℓ.not_dvd_one hd1
  have hval_den : padicValNat ℓ r.den = 0 := padicValNat.eq_zero_of_not_dvd hndvd_den
  rw [hval_mul, hval_m, hval_den] at heven
  rcases heven with ⟨t, ht⟩
  omega

/-! ### Part 2: Primes congruent to 3 mod 4 and CRT step -/

private lemma exists_prime_dvd_mod_four :
    ∀ n : ℕ, n % 4 = 3 → ∃ ℓ : ℕ, ℓ ∣ n ∧ ℓ.Prime ∧ ℓ % 4 = 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hpr : n.Prime
    · exact ⟨n, dvd_refl n, hpr, hn⟩
    · have hn1 : n ≠ 1 := by omega
      have hn0 : n ≠ 0 := by omega
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hp_ne2 : p ≠ 2 := by
        intro hp2
        rw [hp2] at hpdvd
        rcases hpdvd with ⟨k, hk⟩
        omega
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hp_ne2
        · exact hodd
      rcases Nat.odd_mod_four_iff.mp hp_odd with hp1 | hp3
      · rcases hpdvd with ⟨k, hk⟩
        have hk_pos : 0 < k := by
          rcases k with _ | k
          · simp at hk; omega
          · omega
        have hk_lt : k < n := by
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        have hk_mod : k % 4 = 3 := by
          have : (p * k) % 4 = 3 := hk ▸ hn
          rw [Nat.mul_mod, hp1] at this
          omega
        obtain ⟨ℓ, hℓk, hℓp, hℓ3⟩ := ih k hk_lt hk_mod
        exact ⟨ℓ, dvd_trans hℓk ⟨p, by rw [mul_comm]; exact hk⟩, hℓp, hℓ3⟩
      · exact ⟨p, hpdvd, hp, hp3⟩

private lemma exists_prime_mod_four_gt (N : ℕ) :
    ∃ ℓ : ℕ, N < ℓ ∧ ℓ.Prime ∧ ℓ % 4 = 3 := by
  have hfac : 1 ≤ N.factorial := Nat.factorial_pos N
  set m := 4 * N.factorial - 1
  have hm : m % 4 = 3 := by omega
  obtain ⟨ℓ, hℓm, hℓp, hℓ3⟩ := exists_prime_dvd_mod_four m hm
  refine ⟨ℓ, ?_, hℓp, hℓ3⟩
  by_contra hle
  push Not at hle
  have h1 : ℓ ∣ N.factorial := Nat.dvd_factorial hℓp.pos hle
  have h2 : ℓ ∣ 4 * N.factorial := dvd_mul_of_dvd_right h1 4
  have hsub : ℓ ∣ 4 * N.factorial - m := Nat.dvd_sub h2 hℓm
  have hdiff : 4 * N.factorial - m = 1 := by omega
  rw [hdiff] at hsub
  exact hℓp.not_dvd_one hsub

private lemma crt_list (K p_cur p_prev : ℕ) (hp : 0 < p_cur) :
    ∀ L : List (ℤ × ℤ), (∀ uv ∈ L, 1 ≤ uv.1 ∧ uv.1 ≤ (K : ℤ)) →
      ∃ M r : ℕ, 0 < M ∧
        ∀ a : ℕ, a ≡ r [MOD M] →
          ∀ uv ∈ L, ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ % 4 = 3 ∧
            (ℓ : ℤ) ∣ (uv.1 * ((a : ℤ) * (p_cur : ℤ) + (p_prev : ℤ)) + uv.2 * (p_cur : ℤ)) ∧
            ¬ ((ℓ ^ 2 : ℤ) ∣ (uv.1 * ((a : ℤ) * (p_cur : ℤ) + (p_prev : ℤ)) + uv.2 * (p_cur : ℤ))) := by
  intro L
  induction L with
  | nil =>
    intro _
    exact ⟨1, 0, Nat.one_pos, fun _ _ _ h => absurd h List.not_mem_nil⟩
  | cons uv tl ih =>
    intro hL
    have huv : 1 ≤ uv.1 ∧ uv.1 ≤ (K : ℤ) := hL uv (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, 1 ≤ x.1 ∧ x.1 ≤ (K : ℤ) := fun x hx =>
      hL x (List.mem_cons_of_mem _ hx)
    obtain ⟨M, r, hM_pos, hIH⟩ := ih htl
    obtain ⟨ℓ, hℓ_gt, hℓp, hℓ3⟩ := exists_prime_mod_four_gt (max (max K p_cur) M)
    have hℓ_K : K < ℓ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hℓ_gt
    have hℓ_p : p_cur < ℓ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hℓ_gt
    have hℓ_M : M < ℓ := lt_of_le_of_lt (le_max_right _ _) hℓ_gt
    have hcop_Mℓ : M.Coprime ℓ := (hℓp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hM_pos hℓ_M)).symm
    have hcop_Mℓ2 : M.Coprime (ℓ ^ 2) := hcop_Mℓ.pow_right 2
    set uN : ℕ := uv.1.natAbs
    have huN_cast : (uN : ℤ) = uv.1 := Int.natAbs_of_nonneg (by omega)
    have huN_pos : 0 < uN := by omega
    have huN_lt : uN < ℓ := by omega
    have hcop_uℓ : uN.Coprime ℓ := (hℓp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt huN_pos huN_lt)).symm
    have hcop_pℓ : p_cur.Coprime ℓ := (hℓp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hp hℓ_p)).symm
    set c : ℕ := uN * p_cur
    have hcop_cℓ2 : c.Coprime (ℓ ^ 2) := (hcop_uℓ.mul_left hcop_pℓ).pow_right 2
    set inv : ℤ := Nat.gcdA c (ℓ ^ 2)
    have hbez : (ℓ ^ 2 : ℤ) ∣ (uv.1 * (p_cur : ℤ) * inv - 1) := by
      have h1 := Nat.gcd_eq_gcd_ab c (ℓ ^ 2)
      rw [hcop_cℓ2.gcd_eq_one] at h1
      have hc_cast : (c : ℤ) = uv.1 * (p_cur : ℤ) := by
        simp [c, huN_cast]
      change ((1 : ℕ) : ℤ) = (c : ℤ) * inv + ((ℓ ^ 2 : ℕ) : ℤ) * Nat.gcdB c (ℓ ^ 2) at h1
      rw [hc_cast] at h1
      refine ⟨-Nat.gcdB c (ℓ ^ 2), ?_⟩
      push_cast at h1 ⊢
      linarith
    set t0 : ℤ := uv.1 * (p_prev : ℤ) + uv.2 * (p_cur : ℤ)
    set b_int : ℤ := inv * ((ℓ : ℤ) - t0)
    have hℓ2_pos : (0 : ℤ) < (ℓ ^ 2 : ℤ) := by
      have : 0 < ℓ := hℓp.pos
      positivity
    set b : ℕ := (b_int % (ℓ ^ 2 : ℤ)).toNat
    have hb_cast : (b : ℤ) = b_int % (ℓ ^ 2 : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hℓ2_pos.ne')
    have hb_dvd : (ℓ ^ 2 : ℤ) ∣ ((b : ℤ) - b_int) := by
      rw [hb_cast]
      refine ⟨-(b_int / (ℓ ^ 2 : ℤ)), ?_⟩
      have hdiv := Int.emod_add_mul_ediv b_int (ℓ ^ 2 : ℤ)
      linarith
    obtain ⟨r', hr'M, hr'ℓ⟩ := Nat.chineseRemainder hcop_Mℓ2 r b
    refine ⟨M * ℓ ^ 2, r', mul_pos hM_pos (pow_pos hℓp.pos 2), fun a ha x hx => ?_⟩
    rcases List.mem_cons.mp hx with hxeq | hxtl
    · rw [hxeq]
      have haℓ : a ≡ b [MOD ℓ ^ 2] :=
        (Nat.ModEq.of_mul_left M ha).trans hr'ℓ
      have ha_dvd : (ℓ ^ 2 : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
        have := Nat.modEq_iff_dvd.mp haℓ.symm
        simpa using this
      have hE_sub :
          uv.1 * ((a : ℤ) * (p_cur : ℤ) + (p_prev : ℤ)) + uv.2 * (p_cur : ℤ) - (ℓ : ℤ) =
          uv.1 * (p_cur : ℤ) * ((a : ℤ) - (b : ℤ)) +
          uv.1 * (p_cur : ℤ) * ((b : ℤ) - b_int) +
          (uv.1 * (p_cur : ℤ) * inv - 1) * ((ℓ : ℤ) - t0) := by
        dsimp only [b_int, t0]
        ring
      have hℓ2_sub : (ℓ ^ 2 : ℤ) ∣
          (uv.1 * ((a : ℤ) * (p_cur : ℤ) + (p_prev : ℤ)) + uv.2 * (p_cur : ℤ) - (ℓ : ℤ)) := by
        rw [hE_sub]
        exact dvd_add
          (dvd_add (dvd_mul_of_dvd_right ha_dvd _) (dvd_mul_of_dvd_right hb_dvd _))
          (dvd_mul_of_dvd_left hbez _)
      refine ⟨ℓ, hℓp, hℓ3, ?_, ?_⟩
      · have hℓ_sub : (ℓ : ℤ) ∣
            (uv.1 * ((a : ℤ) * (p_cur : ℤ) + (p_prev : ℤ)) + uv.2 * (p_cur : ℤ) - (ℓ : ℤ)) :=
          dvd_trans ⟨(ℓ : ℤ), by ring⟩ hℓ2_sub
        have hsum := dvd_add hℓ_sub (dvd_refl (ℓ : ℤ))
        simpa using hsum
      · intro hdiv
        have hℓ2_dvd_ℓ : (ℓ ^ 2 : ℤ) ∣ (ℓ : ℤ) := by
          have := dvd_sub hdiv hℓ2_sub
          simpa using this
        have hnat_dvd : ℓ ^ 2 ∣ ℓ := by exact_mod_cast hℓ2_dvd_ℓ
        have hle : ℓ ^ 2 ≤ ℓ := Nat.le_of_dvd hℓp.pos hnat_dvd
        have h2 : 2 ≤ ℓ := hℓp.two_le
        nlinarith
    · exact hIH a ((Nat.ModEq.of_mul_right (ℓ ^ 2) ha).trans hr'M) x hxtl

private lemma exists_good_a (K p_cur p_prev : ℕ) (hp : 0 < p_cur) :
    ∃ a : ℕ, 4 * K ≤ a ∧
      ∀ u v : ℤ, 1 ≤ u → u ≤ (K : ℤ) → -(K : ℤ) ≤ v → v ≤ (K : ℤ) →
        ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ % 4 = 3 ∧
          (ℓ : ℤ) ∣ (u * ((a : ℤ) * (p_cur : ℤ) + (p_prev : ℤ)) + v * (p_cur : ℤ)) ∧
          ¬ ((ℓ ^ 2 : ℤ) ∣ (u * ((a : ℤ) * (p_cur : ℤ) + (p_prev : ℤ)) + v * (p_cur : ℤ))) := by
  let L : List (ℤ × ℤ) :=
    (List.range K).flatMap fun (i : ℕ) =>
      (List.range (2 * K + 1)).map fun (j : ℕ) => ((i : ℤ) + 1, (j : ℤ) - (K : ℤ))
  have hL : ∀ uv ∈ L, 1 ≤ uv.1 ∧ uv.1 ≤ (K : ℤ) := by
    intro uv huv
    simp only [L, List.mem_flatMap, List.mem_map] at huv
    rcases huv with ⟨i, hi, j, _, rfl⟩
    rw [List.mem_range] at hi
    omega
  obtain ⟨M, r, hM_pos, hspec⟩ := crt_list K p_cur p_prev hp L hL
  refine ⟨r + 4 * K * M, ?_, fun u v hu1 huK hv1 hv2 => ?_⟩
  · have : 4 * K ≤ 4 * K * M := Nat.le_mul_of_pos_right _ hM_pos
    omega
  · have hmod : r + 4 * K * M ≡ r [MOD M] := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨-(4 * K : ℤ), ?_⟩
      push_cast
      ring
    have hmem : (u, v) ∈ L := by
      simp only [L, List.mem_flatMap, List.mem_map]
      refine ⟨(u - 1).toNat, List.mem_range.mpr (by omega),
        (v + (K : ℤ)).toNat, List.mem_range.mpr (by omega), ?_⟩
      ext <;> dsimp only <;> omega
    exact hspec (r + 4 * K * M) hmod (u, v) hmem

/-! ### Part 3: Convergents `(p n, q n)` and limit `α` -/

private noncomputable def chooseA (K p_cur p_prev : ℕ) : ℕ :=
  if h : 0 < p_cur then (exists_good_a K p_cur p_prev h).choose else 4 * K

private lemma chooseA_ge (K p_cur p_prev : ℕ) : 4 * K ≤ chooseA K p_cur p_prev := by
  unfold chooseA
  split_ifs with h
  · exact (exists_good_a K p_cur p_prev h).choose_spec.1
  · exact le_refl _

private lemma chooseA_spec (K p_cur p_prev : ℕ) (hp : 0 < p_cur)
    {u v : ℤ} (hu1 : 1 ≤ u) (huK : u ≤ (K : ℤ)) (hv1 : -(K : ℤ) ≤ v) (hv2 : v ≤ (K : ℤ)) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ % 4 = 3 ∧
      (ℓ : ℤ) ∣ (u * ((chooseA K p_cur p_prev : ℤ) * (p_cur : ℤ) + (p_prev : ℤ)) + v * (p_cur : ℤ)) ∧
      ¬ ((ℓ ^ 2 : ℤ) ∣ (u * ((chooseA K p_cur p_prev : ℤ) * (p_cur : ℤ) + (p_prev : ℤ)) + v * (p_cur : ℤ))) := by
  unfold chooseA
  rw [dif_pos hp]
  exact (exists_good_a K p_cur p_prev hp).choose_spec.2 u v hu1 huK hv1 hv2

private noncomputable def seq (K : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 0, 1, 1)
  | n + 1 =>
    let st := seq K n
    let p0 := st.1
    let q0 := st.2.1
    let p1 := st.2.2.1
    let q1 := st.2.2.2
    let a := chooseA K p1 p0
    (p1, q1, a * p1 + p0, a * q1 + q0)

private noncomputable def pSeq (K n : ℕ) : ℕ := (seq K n).1
private noncomputable def qSeq (K n : ℕ) : ℕ := (seq K n).2.1
private noncomputable def aSeq (K n : ℕ) : ℕ := chooseA K (pSeq K (n + 1)) (pSeq K n)

private lemma seq_snd_fst (K n : ℕ) : (seq K n).2.2.1 = pSeq K (n + 1) := rfl
private lemma seq_snd_snd (K n : ℕ) : (seq K n).2.2.2 = qSeq K (n + 1) := rfl

private lemma pSeq_zero (K : ℕ) : pSeq K 0 = 1 := rfl
private lemma qSeq_zero (K : ℕ) : qSeq K 0 = 0 := rfl
private lemma pSeq_one (K : ℕ) : pSeq K 1 = 1 := rfl
private lemma qSeq_one (K : ℕ) : qSeq K 1 = 1 := rfl

private lemma pSeq_succ_succ (K n : ℕ) :
    pSeq K (n + 2) = aSeq K n * pSeq K (n + 1) + pSeq K n := rfl

private lemma qSeq_succ_succ (K n : ℕ) :
    qSeq K (n + 2) = aSeq K n * qSeq K (n + 1) + qSeq K n := rfl

private lemma aSeq_ge (K n : ℕ) : 4 * K ≤ aSeq K n := chooseA_ge _ _ _

private lemma pSeq_pos (K n : ℕ) : 0 < pSeq K n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [pSeq_zero]
    | 1 => simp [pSeq_one]
    | k + 2 =>
      rw [pSeq_succ_succ]
      have hk : 0 < pSeq K k := ih k (by omega)
      omega

private lemma qSeq_pos (K : ℕ) (hK : 1 ≤ K) : ∀ n, 1 ≤ n → 0 < qSeq K n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => simp [qSeq_one]
    | k + 2 =>
      rw [qSeq_succ_succ]
      have hk1 : 0 < qSeq K (k + 1) := ih (k + 1) (by omega) (by omega)
      have ha : 4 ≤ aSeq K k := by have := aSeq_ge K k; omega
      nlinarith

private lemma qSeq_mul_le (K : ℕ) (n : ℕ) :
    4 * K * qSeq K (n + 1) ≤ qSeq K (n + 2) := by
  rw [qSeq_succ_succ]
  have ha := aSeq_ge K n
  have hmul : 4 * K * qSeq K (n + 1) ≤ aSeq K n * qSeq K (n + 1) :=
    Nat.mul_le_mul_right _ ha
  omega

private lemma qSeq_strictMono (K : ℕ) (hK : 1 ≤ K) : StrictMono (qSeq K) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  match n with
  | 0 => simp [qSeq_zero, qSeq_one]
  | k + 1 =>
    have hq : 0 < qSeq K (k + 1) := qSeq_pos K hK (k + 1) (by omega)
    have hle := qSeq_mul_le K k
    nlinarith

private lemma qSeq_det (K n : ℕ) :
    (pSeq K (n + 1) : ℤ) * (qSeq K n : ℤ) - (pSeq K n : ℤ) * (qSeq K (n + 1) : ℤ) =
    (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero =>
    simp [pSeq_zero, qSeq_zero, pSeq_one, qSeq_one]
  | succ k ih =>
    rw [pSeq_succ_succ, qSeq_succ_succ]
    push_cast
    calc
      ((aSeq K k : ℤ) * (pSeq K (k + 1) : ℤ) + (pSeq K k : ℤ)) * (qSeq K (k + 1) : ℤ) -
        (pSeq K (k + 1) : ℤ) * ((aSeq K k : ℤ) * (qSeq K (k + 1) : ℤ) + (qSeq K k : ℤ))
        = -((pSeq K (k + 1) : ℤ) * (qSeq K k : ℤ) - (pSeq K k : ℤ) * (qSeq K (k + 1) : ℤ)) := by ring
      _ = -((-1 : ℤ) ^ (k + 1)) := by rw [ih]
      _ = (-1 : ℤ) ^ (k + 2) := by ring

private noncomputable def xSeq (K n : ℕ) : ℝ := (pSeq K n : ℝ) / (qSeq K n : ℝ)

private lemma xSeq_succ_sub (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    xSeq K (n + 1) - xSeq K n =
    ((-1 : ℝ) ^ (n + 1)) / ((qSeq K (n + 1) : ℝ) * (qSeq K n : ℝ)) := by
  have hqn : (qSeq K n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qSeq_pos K hK n hn).ne'
  have hqn1 : (qSeq K (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qSeq_pos K hK (n + 1) (by omega)).ne'
  have hdet : (pSeq K (n + 1) : ℝ) * (qSeq K n : ℝ) - (pSeq K n : ℝ) * (qSeq K (n + 1) : ℝ) =
      (-1 : ℝ) ^ (n + 1) := by exact_mod_cast qSeq_det K n
  unfold xSeq
  rw [div_sub_div _ _ hqn1 hqn, mul_comm (qSeq K (n + 1) : ℝ), hdet]

private lemma xSeq_succ_succ_sub (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    xSeq K (n + 2) - xSeq K n =
    (aSeq K n : ℝ) * ((-1 : ℝ) ^ (n + 1)) / ((qSeq K (n + 2) : ℝ) * (qSeq K n : ℝ)) := by
  have hqn : (qSeq K n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qSeq_pos K hK n hn).ne'
  have hqn2 : (qSeq K (n + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qSeq_pos K hK (n + 2) (by omega)).ne'
  have hdet : (pSeq K (n + 1) : ℝ) * (qSeq K n : ℝ) - (pSeq K n : ℝ) * (qSeq K (n + 1) : ℝ) =
      (-1 : ℝ) ^ (n + 1) := by exact_mod_cast qSeq_det K n
  have hnum : (pSeq K (n + 2) : ℝ) * (qSeq K n : ℝ) - (pSeq K n : ℝ) * (qSeq K (n + 2) : ℝ) =
      (aSeq K n : ℝ) * ((-1 : ℝ) ^ (n + 1)) := by
    rw [pSeq_succ_succ, qSeq_succ_succ]
    push_cast
    calc
      ((aSeq K n : ℝ) * (pSeq K (n + 1) : ℝ) + (pSeq K n : ℝ)) * (qSeq K n : ℝ) -
        (pSeq K n : ℝ) * ((aSeq K n : ℝ) * (qSeq K (n + 1) : ℝ) + (qSeq K n : ℝ))
        = (aSeq K n : ℝ) * ((pSeq K (n + 1) : ℝ) * (qSeq K n : ℝ) - (pSeq K n : ℝ) * (qSeq K (n + 1) : ℝ)) := by
          ring
      _ = (aSeq K n : ℝ) * ((-1 : ℝ) ^ (n + 1)) := by rw [hdet]
  unfold xSeq
  rw [div_sub_div _ _ hqn2 hqn, mul_comm (qSeq K (n + 2) : ℝ), hnum]

private lemma xSeq_odd_strictMono (K : ℕ) (hK : 1 ≤ K) :
    StrictMono (fun k => xSeq K (2 * k + 1)) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hsub := xSeq_succ_succ_sub K hK (2 * k + 1) (by omega)
  have hpow : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
    have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [this, pow_mul]
    norm_num
  have ha : (0 : ℝ) < (aSeq K (2 * k + 1) : ℝ) := by
    have := aSeq_ge K (2 * k + 1)
    exact_mod_cast (show 0 < aSeq K (2 * k + 1) by omega)
  have hq1 : (0 : ℝ) < (qSeq K (2 * k + 1) : ℝ) := Nat.cast_pos.mpr (qSeq_pos K hK _ (by omega))
  have hq3 : (0 : ℝ) < (qSeq K (2 * k + 3) : ℝ) := Nat.cast_pos.mpr (qSeq_pos K hK _ (by omega))
  have hpos : 0 < xSeq K (2 * (k + 1) + 1) - xSeq K (2 * k + 1) := by
    have heq : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
    rw [heq, hsub, hpow, mul_one]
    positivity
  linarith

private lemma xSeq_even_strictAnti (K : ℕ) (hK : 1 ≤ K) :
    StrictAnti (fun k => xSeq K (2 * k + 2)) := by
  refine strictAnti_nat_of_succ_lt fun k => ?_
  have hsub := xSeq_succ_succ_sub K hK (2 * k + 2) (by omega)
  have hpow : (-1 : ℝ) ^ (2 * k + 2 + 1) = -1 := by
    have : 2 * k + 2 + 1 = 2 * (k + 1) + 1 := by omega
    rw [this, pow_succ, pow_mul]
    norm_num
  have ha : (0 : ℝ) < (aSeq K (2 * k + 2) : ℝ) := by
    have := aSeq_ge K (2 * k + 2)
    exact_mod_cast (show 0 < aSeq K (2 * k + 2) by omega)
  have hq2 : (0 : ℝ) < (qSeq K (2 * k + 2) : ℝ) := Nat.cast_pos.mpr (qSeq_pos K hK _ (by omega))
  have hq4 : (0 : ℝ) < (qSeq K (2 * k + 4) : ℝ) := Nat.cast_pos.mpr (qSeq_pos K hK _ (by omega))
  have hneg : xSeq K (2 * (k + 1) + 2) - xSeq K (2 * k + 2) < 0 := by
    have heq : 2 * (k + 1) + 2 = 2 * k + 2 + 2 := by omega
    rw [heq, hsub, hpow, mul_neg_one, neg_div]
    linarith [div_pos ha (mul_pos hq4 hq2)]
  linarith

private lemma xSeq_odd_lt_even (K : ℕ) (hK : 1 ≤ K) (j k : ℕ) :
    xSeq K (2 * j + 1) < xSeq K (2 * k + 2) := by
  set m := max j k
  have h1 : xSeq K (2 * j + 1) ≤ xSeq K (2 * m + 1) :=
    (xSeq_odd_strictMono K hK).monotone (le_max_left j k)
  have h2 : xSeq K (2 * m + 2) ≤ xSeq K (2 * k + 2) :=
    (xSeq_even_strictAnti K hK).antitone (le_max_right j k)
  have h3 : xSeq K (2 * m + 1) < xSeq K (2 * m + 2) := by
    have hsub := xSeq_succ_sub K hK (2 * m + 1) (by omega)
    have hpow : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
      have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [this, pow_mul]
      norm_num
    have hq1 : (0 : ℝ) < (qSeq K (2 * m + 1) : ℝ) := Nat.cast_pos.mpr (qSeq_pos K hK _ (by omega))
    have hq2 : (0 : ℝ) < (qSeq K (2 * m + 2) : ℝ) := Nat.cast_pos.mpr (qSeq_pos K hK _ (by omega))
    have hpos : 0 < xSeq K (2 * m + 2) - xSeq K (2 * m + 1) := by
      rw [hsub, hpow]
      positivity
    linarith
  linarith

private noncomputable def alphaLim (K : ℕ) : ℝ := ⨆ k : ℕ, xSeq K (2 * k + 1)

private lemma xSeq_odd_lt_alphaLim (K : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    xSeq K (2 * k + 1) < alphaLim K := by
  have hbdd : BddAbove (Set.range (fun j => xSeq K (2 * j + 1))) :=
    ⟨xSeq K 2, by rintro _ ⟨j, rfl⟩; exact le_of_lt (xSeq_odd_lt_even K hK j 0)⟩
  have hlt : xSeq K (2 * k + 1) < xSeq K (2 * (k + 1) + 1) :=
    xSeq_odd_strictMono K hK (Nat.lt_succ_self k)
  have hle : xSeq K (2 * (k + 1) + 1) ≤ alphaLim K := le_ciSup hbdd (k + 1)
  linarith

private lemma alphaLim_lt_xSeq_even (K : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    alphaLim K < xSeq K (2 * k + 2) := by
  have hle : alphaLim K ≤ xSeq K (2 * (k + 1) + 2) :=
    ciSup_le fun j => le_of_lt (xSeq_odd_lt_even K hK j (k + 1))
  have hlt : xSeq K (2 * (k + 1) + 2) < xSeq K (2 * k + 2) :=
    xSeq_even_strictAnti K hK (Nat.lt_succ_self k)
  linarith

private lemma alphaLim_pos (K : ℕ) (hK : 1 ≤ K) : 0 < alphaLim K := by
  have h1 : xSeq K 1 < alphaLim K := xSeq_odd_lt_alphaLim K hK 0
  have hx1 : xSeq K 1 = 1 := by simp [xSeq, pSeq_one, qSeq_one]
  linarith

private lemma alphaLim_approx_bounds (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    1 / (2 * (qSeq K (n + 1) : ℝ)) < |(qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ)| ∧
    |(qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ)| < 1 / (qSeq K (n + 1) : ℝ) := by
  have hqn_pos : (0 : ℝ) < (qSeq K n : ℝ) := Nat.cast_pos.mpr (qSeq_pos K hK n hn)
  have hqn1_pos : (0 : ℝ) < (qSeq K (n + 1) : ℝ) := Nat.cast_pos.mpr (qSeq_pos K hK (n + 1) (by omega))
  have hqn2_pos : (0 : ℝ) < (qSeq K (n + 2) : ℝ) := Nat.cast_pos.mpr (qSeq_pos K hK (n + 2) (by omega))
  have ha_pos : (0 : ℝ) < (aSeq K n : ℝ) := by
    have := aSeq_ge K n
    exact_mod_cast (show 0 < aSeq K n by omega)
  have hqn2_lt : (qSeq K (n + 2) : ℝ) < 2 * (aSeq K n : ℝ) * (qSeq K (n + 1) : ℝ) := by
    rw [qSeq_succ_succ]
    push_cast
    have hlt : (qSeq K n : ℝ) < (qSeq K (n + 1) : ℝ) :=
      Nat.cast_lt.mpr (qSeq_strictMono K hK (Nat.lt_succ_self n))
    have ha1 : (1 : ℝ) ≤ (aSeq K n : ℝ) := by
      have := aSeq_ge K n
      exact_mod_cast (show 1 ≤ aSeq K n by omega)
    nlinarith
  have hlow_frac : 1 / (2 * (qSeq K (n + 1) : ℝ)) < (aSeq K n : ℝ) / (qSeq K (n + 2) : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hqn2_pos]
    linarith
  have hmul_eq : (qSeq K n : ℝ) * (alphaLim K - xSeq K n) =
      (qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ) := by
    unfold xSeq
    field_simp [hqn_pos.ne']
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    have hn_eq : n = 2 * m + 2 := by omega
    subst hn_eq
    have hlt1 : alphaLim K < xSeq K (2 * m + 2) := alphaLim_lt_xSeq_even K hK m
    have hlt2 : xSeq K (2 * (m + 1) + 1) < alphaLim K := xSeq_odd_lt_alphaLim K hK (m + 1)
    have hlt3 : alphaLim K < xSeq K (2 * (m + 1) + 2) := alphaLim_lt_xSeq_even K hK (m + 1)
    have habs : |(qSeq K (2 * m + 2) : ℝ) * alphaLim K - (pSeq K (2 * m + 2) : ℝ)| =
        (qSeq K (2 * m + 2) : ℝ) * (xSeq K (2 * m + 2) - alphaLim K) := by
      rw [← hmul_eq, abs_of_neg (mul_neg_of_pos_of_neg hqn_pos (sub_neg.mpr hlt1))]
      ring
    rw [habs]
    have hsub1 := xSeq_succ_sub K hK (2 * m + 2) (by omega)
    have hpow1 : (-1 : ℝ) ^ (2 * m + 2 + 1) = -1 := by
      have : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
      rw [this, pow_succ, pow_mul]
      norm_num
    have hsub2 := xSeq_succ_succ_sub K hK (2 * m + 2) (by omega)
    constructor
    · have hstep : xSeq K (2 * m + 2) - xSeq K (2 * m + 4) < xSeq K (2 * m + 2) - alphaLim K := by
        have heq : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
        linarith [heq ▸ hlt3]
      have hval : (qSeq K (2 * m + 2) : ℝ) * (xSeq K (2 * m + 2) - xSeq K (2 * m + 4)) =
          (aSeq K (2 * m + 2) : ℝ) / (qSeq K (2 * m + 4) : ℝ) := by
        have h' : xSeq K (2 * m + 2) - xSeq K (2 * m + 4) =
            (aSeq K (2 * m + 2) : ℝ) / ((qSeq K (2 * m + 4) : ℝ) * (qSeq K (2 * m + 2) : ℝ)) := by
          rw [show xSeq K (2 * m + 2) - xSeq K (2 * m + 4) = -(xSeq K (2 * m + 2 + 2) - xSeq K (2 * m + 2)) by ring,
              hsub2, hpow1]
          ring
        rw [h']
        field_simp [hqn_pos.ne', hqn2_pos.ne']
      calc 1 / (2 * (qSeq K (2 * m + 2 + 1) : ℝ))
          < (aSeq K (2 * m + 2) : ℝ) / (qSeq K (2 * m + 2 + 2) : ℝ) := hlow_frac
        _ = (qSeq K (2 * m + 2) : ℝ) * (xSeq K (2 * m + 2) - xSeq K (2 * m + 4)) := hval.symm
        _ < (qSeq K (2 * m + 2) : ℝ) * (xSeq K (2 * m + 2) - alphaLim K) :=
            mul_lt_mul_of_pos_left hstep hqn_pos
    · have hstep : xSeq K (2 * m + 2) - alphaLim K < xSeq K (2 * m + 2) - xSeq K (2 * m + 3) := by
        have heq : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
        linarith [heq ▸ hlt2]
      have hval : (qSeq K (2 * m + 2) : ℝ) * (xSeq K (2 * m + 2) - xSeq K (2 * m + 3)) =
          1 / (qSeq K (2 * m + 3) : ℝ) := by
        have h' : xSeq K (2 * m + 2) - xSeq K (2 * m + 3) =
            1 / ((qSeq K (2 * m + 3) : ℝ) * (qSeq K (2 * m + 2) : ℝ)) := by
          rw [show xSeq K (2 * m + 2) - xSeq K (2 * m + 3) = -(xSeq K (2 * m + 2 + 1) - xSeq K (2 * m + 2)) by ring,
              hsub1, hpow1]
          ring
        rw [h']
        field_simp [hqn_pos.ne', hqn1_pos.ne']
      calc (qSeq K (2 * m + 2) : ℝ) * (xSeq K (2 * m + 2) - alphaLim K)
          < (qSeq K (2 * m + 2) : ℝ) * (xSeq K (2 * m + 2) - xSeq K (2 * m + 3)) :=
            mul_lt_mul_of_pos_left hstep hqn_pos
        _ = 1 / (qSeq K (2 * m + 2 + 1) : ℝ) := hval
  · subst hk
    have hlt1 : xSeq K (2 * k + 1) < alphaLim K := xSeq_odd_lt_alphaLim K hK k
    have hlt2 : alphaLim K < xSeq K (2 * k + 2) := alphaLim_lt_xSeq_even K hK k
    have hlt3 : xSeq K (2 * (k + 1) + 1) < alphaLim K := xSeq_odd_lt_alphaLim K hK (k + 1)
    have habs : |(qSeq K (2 * k + 1) : ℝ) * alphaLim K - (pSeq K (2 * k + 1) : ℝ)| =
        (qSeq K (2 * k + 1) : ℝ) * (alphaLim K - xSeq K (2 * k + 1)) := by
      rw [← hmul_eq, abs_of_pos (mul_pos hqn_pos (sub_pos.mpr hlt1))]
    rw [habs]
    have hsub1 := xSeq_succ_sub K hK (2 * k + 1) (by omega)
    have hpow1 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [this, pow_mul]
      norm_num
    have hsub2 := xSeq_succ_succ_sub K hK (2 * k + 1) (by omega)
    constructor
    · have hstep : xSeq K (2 * k + 3) - xSeq K (2 * k + 1) < alphaLim K - xSeq K (2 * k + 1) := by
        have heq : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
        linarith [heq ▸ hlt3]
      have hval : (qSeq K (2 * k + 1) : ℝ) * (xSeq K (2 * k + 3) - xSeq K (2 * k + 1)) =
          (aSeq K (2 * k + 1) : ℝ) / (qSeq K (2 * k + 3) : ℝ) := by
        rw [show 2 * k + 3 = 2 * k + 1 + 2 by omega, hsub2, hpow1, mul_one]
        field_simp [hqn_pos.ne', hqn2_pos.ne']
      calc 1 / (2 * (qSeq K (2 * k + 1 + 1) : ℝ))
          < (aSeq K (2 * k + 1) : ℝ) / (qSeq K (2 * k + 1 + 2) : ℝ) := hlow_frac
        _ = (qSeq K (2 * k + 1) : ℝ) * (xSeq K (2 * k + 3) - xSeq K (2 * k + 1)) := hval.symm
        _ < (qSeq K (2 * k + 1) : ℝ) * (alphaLim K - xSeq K (2 * k + 1)) :=
            mul_lt_mul_of_pos_left hstep hqn_pos
    · have hstep : alphaLim K - xSeq K (2 * k + 1) < xSeq K (2 * k + 2) - xSeq K (2 * k + 1) := by
        linarith
      have hval : (qSeq K (2 * k + 1) : ℝ) * (xSeq K (2 * k + 2) - xSeq K (2 * k + 1)) =
          1 / (qSeq K (2 * k + 2) : ℝ) := by
        rw [show 2 * k + 2 = 2 * k + 1 + 1 by omega, hsub1, hpow1]
        field_simp [hqn_pos.ne', hqn1_pos.ne']
      calc (qSeq K (2 * k + 1) : ℝ) * (alphaLim K - xSeq K (2 * k + 1))
          < (qSeq K (2 * k + 1) : ℝ) * (xSeq K (2 * k + 2) - xSeq K (2 * k + 1)) :=
            mul_lt_mul_of_pos_left hstep hqn_pos
        _ = 1 / (qSeq K (2 * k + 1 + 1) : ℝ) := hval

private lemma alphaLim_irrational (K : ℕ) (hK : 1 ≤ K) : Irrational (alphaLim K) := by
  rw [irrational_iff_ne_rational]
  intro a b hb
  have hb_ne : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  set n : ℕ := b.natAbs + 1
  have hn1 : 1 ≤ n := by omega
  have hbn_lt : b.natAbs < qSeq K (n + 1) := by
    have hle : n + 1 ≤ qSeq K (n + 1) := (qSeq_strictMono K hK).id_le (n + 1)
    omega
  have hbounds := alphaLim_approx_bounds K hK n hn1
  intro heq
  have hval : (qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ) =
      (((qSeq K n : ℤ) * a - (pSeq K n : ℤ) * b : ℤ) : ℝ) / (b : ℝ) := by
    rw [heq]
    push_cast
    field_simp [hb_ne]
  have habs_lt : |(((qSeq K n : ℤ) * a - (pSeq K n : ℤ) * b : ℤ) : ℝ)| < 1 := by
    have h1 := hbounds.2
    rw [hval, abs_div] at h1
    have hbp : (0 : ℝ) < |(b : ℝ)| := abs_pos.mpr hb_ne
    have hq1p : (0 : ℝ) < (qSeq K (n + 1) : ℝ) := Nat.cast_pos.mpr (qSeq_pos K hK (n + 1) (by omega))
    have hlt2 : |(b : ℝ)| / (qSeq K (n + 1) : ℝ) < 1 := by
      rw [div_lt_one hq1p]
      have hcast : |(b : ℝ)| = (b.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        simp
      rw [hcast]
      exact Nat.cast_lt.mpr hbn_lt
    have hlt3 : |(((qSeq K n : ℤ) * a - (pSeq K n : ℤ) * b : ℤ) : ℝ)| <
        |(b : ℝ)| / (qSeq K (n + 1) : ℝ) := by
      rw [div_lt_iff₀ hbp] at h1
      linarith [show 1 / (qSeq K (n + 1) : ℝ) * |(b : ℝ)| = |(b : ℝ)| / (qSeq K (n + 1) : ℝ) by ring]
    linarith
  have hzero_int : (qSeq K n : ℤ) * a - (pSeq K n : ℤ) * b = 0 := by
    have h1 := abs_lt.mp (by exact_mod_cast habs_lt : |((qSeq K n : ℤ) * a - (pSeq K n : ℤ) * b)| < 1)
    omega
  have hzero : |(qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ)| = 0 := by
    rw [hval, hzero_int]
    simp
  have hpos : (0 : ℝ) < 1 / (2 * (qSeq K (n + 1) : ℝ)) := by
    have : (0 : ℝ) < (qSeq K (n + 1) : ℝ) := Nat.cast_pos.mpr (qSeq_pos K hK (n + 1) (by omega))
    positivity
  linarith [hbounds.1]

/-! ### Part 4: Ruling out all large-denominator approximations -/

private lemma not_isGaussNorm_of_lincomb {K m : ℕ} (hm : 1 ≤ m) {r : ℚ} {u v : ℤ}
    (hnum : r.num = u * (pSeq K (m + 1) : ℤ) + v * (pSeq K m : ℤ))
    (hu1 : 1 ≤ u) (huK : u ≤ (K : ℤ)) (hv1 : -(K : ℤ) ≤ v) (hv2 : v ≤ (K : ℤ)) :
    ¬ IsGaussNorm r := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hp_rec : (pSeq K (j + 2) : ℤ) =
      (chooseA K (pSeq K (j + 1)) (pSeq K j) : ℤ) * (pSeq K (j + 1) : ℤ) + (pSeq K j : ℤ) := by
    exact_mod_cast pSeq_succ_succ K j
  obtain ⟨ℓ, hℓp, hℓ3, hdvd, hndvd⟩ :=
    chooseA_spec K (pSeq K (j + 1)) (pSeq K j) (pSeq_pos K (j + 1)) hu1 huK hv1 hv2
  rw [← hp_rec, ← hnum] at hdvd hndvd
  exact not_isGaussNorm_of_prime_mod_four hℓp hℓ3 hdvd hndvd

private lemma lincomb_of_rat (K k : ℕ) (r : ℚ) :
    let u : ℤ := (-1 : ℤ) ^ (k + 1) * (r.num * (qSeq K k : ℤ) - (r.den : ℤ) * (pSeq K k : ℤ))
    let v : ℤ := (-1 : ℤ) ^ (k + 1) * ((r.den : ℤ) * (pSeq K (k + 1) : ℤ) - r.num * (qSeq K (k + 1) : ℤ))
    r.num = u * (pSeq K (k + 1) : ℤ) + v * (pSeq K k : ℤ) ∧
    (r.den : ℤ) = u * (qSeq K (k + 1) : ℤ) + v * (qSeq K k : ℤ) := by
  dsimp only
  have hdet := qSeq_det K k
  have hsq : ((-1 : ℤ) ^ (k + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  constructor
  · calc
      r.num = r.num * (((-1 : ℤ) ^ (k + 1)) ^ 2) := by rw [hsq, mul_one]
      _ = (-1 : ℤ) ^ (k + 1) * r.num *
          ((pSeq K (k + 1) : ℤ) * (qSeq K k : ℤ) - (pSeq K k : ℤ) * (qSeq K (k + 1) : ℤ)) := by
        rw [hdet]; ring
      _ = _ := by ring
  · calc
      (r.den : ℤ) = (r.den : ℤ) * (((-1 : ℤ) ^ (k + 1)) ^ 2) := by rw [hsq, mul_one]
      _ = (-1 : ℤ) ^ (k + 1) * (r.den : ℤ) *
          ((pSeq K (k + 1) : ℤ) * (qSeq K k : ℤ) - (pSeq K k : ℤ) * (qSeq K (k + 1) : ℤ)) := by
        rw [hdet]; ring
      _ = _ := by ring

private lemma not_isGaussNorm_of_large_den {C C' : ℝ} {K : ℕ}
    (hCC' : C ≤ C') (hC'1 : 1 ≤ C') (hK_bound : 4 * C' ≤ (K : ℝ)) (hK1 : 1 ≤ K)
    {r : ℚ} (hden_ge : qSeq K 2 ≤ r.den)
    (happrox : |(r.den : ℝ) * alphaLim K - (r.num : ℝ)| ≤ C / (r.den : ℝ)) :
    ¬ IsGaussNorm r := by
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have happrox' : |(r.den : ℝ) * alphaLim K - (r.num : ℝ)| ≤ C' / (r.den : ℝ) :=
    le_trans happrox (div_le_div_of_nonneg_right hCC' hden_pos.le)
  have hex : ∃ m, r.den < qSeq K m :=
    ⟨r.den + 1, lt_of_lt_of_le (Nat.lt_succ_self _) ((qSeq_strictMono K hK1).id_le _)⟩
  let m0 := Nat.find hex
  have hm0_spec : r.den < qSeq K m0 := Nat.find_spec hex
  have hm0_ge3 : 3 ≤ m0 := by
    by_contra hlt
    have hle2 : m0 ≤ 2 := by omega
    have : qSeq K m0 ≤ qSeq K 2 := (qSeq_strictMono K hK1).monotone hle2
    omega
  set n : ℕ := m0 - 1
  have hn2 : 2 ≤ n := by omega
  have hqn_le : qSeq K n ≤ r.den := by
    have hlt : n < m0 := by omega
    have hnot := Nat.find_min hex hlt
    omega
  have hr_lt_qn1 : r.den < qSeq K (n + 1) := by
    have : n + 1 = m0 := by omega
    rwa [this]
  have hqn_pos : (0 : ℝ) < (qSeq K n : ℝ) := Nat.cast_pos.mpr (qSeq_pos K hK1 n (by omega))
  have hqn1_pos : (0 : ℝ) < (qSeq K (n + 1) : ℝ) := Nat.cast_pos.mpr (qSeq_pos K hK1 (n + 1) (by omega))
  have hqn2_pos : (0 : ℝ) < (qSeq K (n + 2) : ℝ) := Nat.cast_pos.mpr (qSeq_pos K hK1 (n + 2) (by omega))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hcase1 : (r.den : ℝ) ≤ 2 * C' * (qSeq K n : ℝ)
  · -- Case 1: q_n ≤ r.den ≤ 2 C' q_n, use basis (p_n, q_n), (p_{n-1}, q_{n-1})
    set k : ℕ := n - 1
    have hk1 : 1 ≤ k := by omega
    have hk_succ : k + 1 = n := by omega
    set u : ℤ := (-1 : ℤ) ^ (k + 1) * (r.num * (qSeq K k : ℤ) - (r.den : ℤ) * (pSeq K k : ℤ))
    set v : ℤ := (-1 : ℤ) ^ (k + 1) * ((r.den : ℤ) * (pSeq K (k + 1) : ℤ) - r.num * (qSeq K (k + 1) : ℤ))
    have hlc := lincomb_of_rat K k r
    have hnum_eq : r.num = u * (pSeq K (k + 1) : ℤ) + v * (pSeq K k : ℤ) := hlc.1
    have hden_eq : (r.den : ℤ) = u * (qSeq K (k + 1) : ℤ) + v * (qSeq K k : ℤ) := hlc.2
    have hv_abs : |(v : ℝ)| < (K : ℝ) := by
      have habs_sign : |(v : ℝ)| =
          |(r.den : ℝ) * (pSeq K n : ℝ) - (r.num : ℝ) * (qSeq K n : ℝ)| := by
        dsimp only [v]
        rw [hk_succ]
        push_cast
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hdecomp :
          (r.den : ℝ) * (pSeq K n : ℝ) - (r.num : ℝ) * (qSeq K n : ℝ) =
          -(r.den : ℝ) * ((qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ)) +
          (qSeq K n : ℝ) * ((r.den : ℝ) * alphaLim K - (r.num : ℝ)) := by ring
      have htri : |(v : ℝ)| ≤
          (r.den : ℝ) * |(qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ)| +
          (qSeq K n : ℝ) * |(r.den : ℝ) * alphaLim K - (r.num : ℝ)| := by
        rw [habs_sign, hdecomp]
        calc
          |-(r.den : ℝ) * ((qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ)) +
            (qSeq K n : ℝ) * ((r.den : ℝ) * alphaLim K - (r.num : ℝ))|
            ≤ |-(r.den : ℝ) * ((qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ))| +
              |(qSeq K n : ℝ) * ((r.den : ℝ) * alphaLim K - (r.num : ℝ))| := abs_add_le _ _
          _ = (r.den : ℝ) * |(qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ)| +
              (qSeq K n : ℝ) * |(r.den : ℝ) * alphaLim K - (r.num : ℝ)| := by
            rw [abs_mul, abs_neg, abs_of_pos hden_pos, abs_mul, abs_of_pos hqn_pos]
      have hb1 : (r.den : ℝ) * |(qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ)| <
          (r.den : ℝ) / (qSeq K (n + 1) : ℝ) := by
        have hlt := (alphaLim_approx_bounds K hK1 n (by omega)).2
        have := mul_lt_mul_of_pos_left hlt hden_pos
        linarith [show (r.den : ℝ) * (1 / (qSeq K (n + 1) : ℝ)) = (r.den : ℝ) / (qSeq K (n + 1) : ℝ) by ring]
      have hterm1 : (r.den : ℝ) / (qSeq K (n + 1) : ℝ) < 1 := by
        rw [div_lt_one hqn1_pos]
        exact Nat.cast_lt.mpr hr_lt_qn1
      have hterm2 : (qSeq K n : ℝ) * |(r.den : ℝ) * alphaLim K - (r.num : ℝ)| ≤ C' := by
        have h1 := mul_le_mul_of_nonneg_left happrox' hqn_pos.le
        have h2 : (qSeq K n : ℝ) * (C' / (r.den : ℝ)) ≤ C' := by
          rw [mul_div_assoc', div_le_iff₀ hden_pos]
          have hle : (qSeq K n : ℝ) ≤ (r.den : ℝ) := Nat.cast_le.mpr hqn_le
          nlinarith
        linarith
      linarith
    have hv_le : -(K : ℤ) ≤ v ∧ v ≤ (K : ℤ) := by
      have h1 := abs_lt.mp (by exact_mod_cast hv_abs : |v| < (K : ℤ))
      omega
    have hqk_mul : 4 * (K : ℝ) * (qSeq K k : ℝ) ≤ (qSeq K n : ℝ) := by
      have hstep : 4 * K * qSeq K (k - 1 + 1) ≤ qSeq K (k - 1 + 2) := qSeq_mul_le K (k - 1)
      have he1 : k - 1 + 1 = k := by omega
      have he2 : k - 1 + 2 = n := by omega
      rw [he1, he2] at hstep
      exact_mod_cast hstep
    have hvk_abs : |(v : ℝ) * (qSeq K k : ℝ)| ≤ (qSeq K n : ℝ) / 4 := by
      have hqk_nn : (0 : ℝ) ≤ (qSeq K k : ℝ) := Nat.cast_nonneg _
      rw [abs_mul, abs_of_nonneg hqk_nn]
      nlinarith [hv_abs]
    have hden_r : (r.den : ℝ) = (u : ℝ) * (qSeq K n : ℝ) + (v : ℝ) * (qSeq K k : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hden_eq
      rw [hk_succ] at this
      simpa using this
    have hu1 : 1 ≤ u := by
      have hle : (qSeq K n : ℝ) ≤ (r.den : ℝ) := Nat.cast_le.mpr hqn_le
      have hvk_le : (v : ℝ) * (qSeq K k : ℝ) ≤ (qSeq K n : ℝ) / 4 := (abs_le.mp hvk_abs).2
      have hpos_u : (0 : ℝ) < (u : ℝ) := by nlinarith
      have : (0 : ℤ) < u := by exact_mod_cast hpos_u
      omega
    have huK : u ≤ (K : ℤ) := by
      have hvk_ge : -((qSeq K n : ℝ) / 4) ≤ (v : ℝ) * (qSeq K k : ℝ) := (abs_le.mp hvk_abs).1
      have hlt_u : (u : ℝ) < (K : ℝ) := by nlinarith
      have : u < (K : ℤ) := by exact_mod_cast hlt_u
      omega
    exact not_isGaussNorm_of_lincomb hk1 hnum_eq hu1 huK hv_le.1 hv_le.2
  · push Not at hcase1
    by_cases hcase2 : (r.den : ℝ) < (qSeq K (n + 1) : ℝ) / 2
    · -- Case 2: 2 C' q_n < r.den < q_{n+1}/2 is impossible!
      set m : ℤ := r.num * (qSeq K n : ℤ) - (r.den : ℤ) * (pSeq K n : ℤ)
      have hm_abs : |(m : ℝ)| < 1 := by
        have hdecomp : (m : ℝ) =
            (r.den : ℝ) * ((qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ)) -
            (qSeq K n : ℝ) * ((r.den : ℝ) * alphaLim K - (r.num : ℝ)) := by
          dsimp only [m]; push_cast; ring
        have htri : |(m : ℝ)| ≤
            (r.den : ℝ) * |(qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ)| +
            (qSeq K n : ℝ) * |(r.den : ℝ) * alphaLim K - (r.num : ℝ)| := by
          rw [hdecomp]
          calc
            |(r.den : ℝ) * ((qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ)) -
              (qSeq K n : ℝ) * ((r.den : ℝ) * alphaLim K - (r.num : ℝ))|
              ≤ |(r.den : ℝ) * ((qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ))| +
                |(qSeq K n : ℝ) * ((r.den : ℝ) * alphaLim K - (r.num : ℝ))| := abs_sub _ _
            _ = (r.den : ℝ) * |(qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ)| +
                (qSeq K n : ℝ) * |(r.den : ℝ) * alphaLim K - (r.num : ℝ)| := by
              rw [abs_mul, abs_of_pos hden_pos, abs_mul, abs_of_pos hqn_pos]
        have hb1 : (r.den : ℝ) * |(qSeq K n : ℝ) * alphaLim K - (pSeq K n : ℝ)| <
            (r.den : ℝ) / (qSeq K (n + 1) : ℝ) := by
          have hlt := (alphaLim_approx_bounds K hK1 n (by omega)).2
          have := mul_lt_mul_of_pos_left hlt hden_pos
          linarith [show (r.den : ℝ) * (1 / (qSeq K (n + 1) : ℝ)) = (r.den : ℝ) / (qSeq K (n + 1) : ℝ) by ring]
        have ht1 : (r.den : ℝ) / (qSeq K (n + 1) : ℝ) < 1 / 2 := by
          rw [div_lt_div_iff₀ hqn1_pos two_pos]
          linarith
        have ht2 : (qSeq K n : ℝ) * |(r.den : ℝ) * alphaLim K - (r.num : ℝ)| < 1 / 2 := by
          have h1 := mul_le_mul_of_nonneg_left happrox' hqn_pos.le
          have h2 : (qSeq K n : ℝ) * (C' / (r.den : ℝ)) < 1 / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ hden_pos two_pos]
            linarith
          linarith
        linarith
      have hm0 : m = 0 := by
        have h1 := abs_lt.mp (by exact_mod_cast hm_abs : |m| < 1)
        omega
      have heq : r.num * (qSeq K n : ℤ) = (r.den : ℤ) * (pSeq K n : ℤ) := by
        dsimp only [m] at hm0; omega
      have hdvd_nat : r.den ∣ r.num.natAbs * qSeq K n := by
        have h1 : (r.den : ℤ) ∣ r.num * (qSeq K n : ℤ) := ⟨pSeq K n, heq⟩
        have h2 := Int.natAbs_dvd_natAbs.mpr h1
        simpa [Int.natAbs_mul] using h2
      have hdvd_qn : r.den ∣ qSeq K n := r.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
      have hle_qn : r.den ≤ qSeq K n := Nat.le_of_dvd (qSeq_pos K hK1 n (by omega)) hdvd_qn
      have hle_qn_r : (r.den : ℝ) ≤ (qSeq K n : ℝ) := Nat.cast_le.mpr hle_qn
      nlinarith
    · -- Case 3: q_{n+1}/2 ≤ r.den < q_{n+1}, use basis (p_{n+1}, q_{n+1}), (p_n, q_n)
      push Not at hcase2
      set u : ℤ := (-1 : ℤ) ^ (n + 1) * (r.num * (qSeq K n : ℤ) - (r.den : ℤ) * (pSeq K n : ℤ))
      set v : ℤ := (-1 : ℤ) ^ (n + 1) * ((r.den : ℤ) * (pSeq K (n + 1) : ℤ) - r.num * (qSeq K (n + 1) : ℤ))
      have hlc := lincomb_of_rat K n r
      have hnum_eq : r.num = u * (pSeq K (n + 1) : ℤ) + v * (pSeq K n : ℤ) := hlc.1
      have hden_eq : (r.den : ℤ) = u * (qSeq K (n + 1) : ℤ) + v * (qSeq K n : ℤ) := hlc.2
      have hv_abs : |(v : ℝ)| < (K : ℝ) := by
        have habs_sign : |(v : ℝ)| =
            |(r.den : ℝ) * (pSeq K (n + 1) : ℝ) - (r.num : ℝ) * (qSeq K (n + 1) : ℝ)| := by
          dsimp only [v]
          push_cast
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hdecomp :
            (r.den : ℝ) * (pSeq K (n + 1) : ℝ) - (r.num : ℝ) * (qSeq K (n + 1) : ℝ) =
            -(r.den : ℝ) * ((qSeq K (n + 1) : ℝ) * alphaLim K - (pSeq K (n + 1) : ℝ)) +
            (qSeq K (n + 1) : ℝ) * ((r.den : ℝ) * alphaLim K - (r.num : ℝ)) := by ring
        have htri : |(v : ℝ)| ≤
            (r.den : ℝ) * |(qSeq K (n + 1) : ℝ) * alphaLim K - (pSeq K (n + 1) : ℝ)| +
            (qSeq K (n + 1) : ℝ) * |(r.den : ℝ) * alphaLim K - (r.num : ℝ)| := by
          rw [habs_sign, hdecomp]
          calc
            |-(r.den : ℝ) * ((qSeq K (n + 1) : ℝ) * alphaLim K - (pSeq K (n + 1) : ℝ)) +
              (qSeq K (n + 1) : ℝ) * ((r.den : ℝ) * alphaLim K - (r.num : ℝ))|
              ≤ |-(r.den : ℝ) * ((qSeq K (n + 1) : ℝ) * alphaLim K - (pSeq K (n + 1) : ℝ))| +
                |(qSeq K (n + 1) : ℝ) * ((r.den : ℝ) * alphaLim K - (r.num : ℝ))| := abs_add_le _ _
            _ = (r.den : ℝ) * |(qSeq K (n + 1) : ℝ) * alphaLim K - (pSeq K (n + 1) : ℝ)| +
                (qSeq K (n + 1) : ℝ) * |(r.den : ℝ) * alphaLim K - (r.num : ℝ)| := by
              rw [abs_mul, abs_neg, abs_of_pos hden_pos, abs_mul, abs_of_pos hqn1_pos]
        have hb1 : (r.den : ℝ) * |(qSeq K (n + 1) : ℝ) * alphaLim K - (pSeq K (n + 1) : ℝ)| <
            (r.den : ℝ) / (qSeq K (n + 2) : ℝ) := by
          have hlt := (alphaLim_approx_bounds K hK1 (n + 1) (by omega)).2
          have := mul_lt_mul_of_pos_left hlt hden_pos
          linarith [show (r.den : ℝ) * (1 / (qSeq K (n + 2) : ℝ)) = (r.den : ℝ) / (qSeq K (n + 2) : ℝ) by ring]
        have hterm1 : (r.den : ℝ) / (qSeq K (n + 2) : ℝ) < 1 := by
          rw [div_lt_one hqn2_pos]
          have hlt2 : r.den < qSeq K (n + 2) :=
            lt_trans hr_lt_qn1 (qSeq_strictMono K hK1 (Nat.lt_succ_self (n + 1)))
          exact Nat.cast_lt.mpr hlt2
        have hterm2 : (qSeq K (n + 1) : ℝ) * |(r.den : ℝ) * alphaLim K - (r.num : ℝ)| ≤ 2 * C' := by
          have h1 := mul_le_mul_of_nonneg_left happrox' hqn1_pos.le
          have h2 : (qSeq K (n + 1) : ℝ) * (C' / (r.den : ℝ)) ≤ 2 * C' := by
            rw [mul_div_assoc', div_le_iff₀ hden_pos]
            nlinarith
          linarith
        linarith
      have hv_le : -(K : ℤ) ≤ v ∧ v ≤ (K : ℤ) := by
        have h1 := abs_lt.mp (by exact_mod_cast hv_abs : |v| < (K : ℤ))
        omega
      have hqn_mul : 4 * (K : ℝ) * (qSeq K n : ℝ) ≤ (qSeq K (n + 1) : ℝ) := by
        have hstep : 4 * K * qSeq K (n - 1 + 1) ≤ qSeq K (n - 1 + 2) := qSeq_mul_le K (n - 1)
        have he1 : n - 1 + 1 = n := by omega
        have he2 : n - 1 + 2 = n + 1 := by omega
        rw [he1, he2] at hstep
        exact_mod_cast hstep
      have hvn_abs : |(v : ℝ) * (qSeq K n : ℝ)| ≤ (qSeq K (n + 1) : ℝ) / 4 := by
        rw [abs_mul, abs_of_pos hqn_pos]
        nlinarith [hv_abs]
      have hden_r : (r.den : ℝ) = (u : ℝ) * (qSeq K (n + 1) : ℝ) + (v : ℝ) * (qSeq K n : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hden_eq
        simpa using this
      have hu1 : 1 ≤ u := by
        have hvn_le : (v : ℝ) * (qSeq K n : ℝ) ≤ (qSeq K (n + 1) : ℝ) / 4 := (abs_le.mp hvn_abs).2
        have hpos_u : (0 : ℝ) < (u : ℝ) := by nlinarith
        have : (0 : ℤ) < u := by exact_mod_cast hpos_u
        omega
      have huK : u ≤ (K : ℤ) := by
        have hvn_ge : -((qSeq K (n + 1) : ℝ) / 4) ≤ (v : ℝ) * (qSeq K n : ℝ) := (abs_le.mp hvn_abs).1
        have hr_lt_r : (r.den : ℝ) < (qSeq K (n + 1) : ℝ) := Nat.cast_lt.mpr hr_lt_qn1
        have hlt_u : (u : ℝ) < 2 := by nlinarith
        have : u < 2 := by exact_mod_cast hlt_u
        omega
      exact not_isGaussNorm_of_lincomb (by omega) hnum_eq hu1 huK hv_le.1 hv_le.2

end OMA_mo_139457_disproof

/-! ### Part 5: Main disproof -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139457.main) := by
  rintro ⟨C, hC, h_all⟩
  set C' : ℝ := max C 1
  have hCC' : C ≤ C' := le_max_left _ _
  have hC'1 : 1 ≤ C' := le_max_right _ _
  set K : ℕ := Nat.ceil (4 * C') + 2
  have hK_bound : 4 * C' ≤ (K : ℝ) := by
    have h1 : 4 * C' ≤ (Nat.ceil (4 * C') : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * C') : ℝ) ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith
    linarith
  have hK1 : 1 ≤ K := by omega
  set α : ℝ := OMA_mo_139457_disproof.alphaLim K
  have hinf := h_all α
    (OMA_mo_139457_disproof.alphaLim_irrational K hK1)
    (OMA_mo_139457_disproof.alphaLim_pos K hK1)
  have hα_pos : 0 < α := OMA_mo_139457_disproof.alphaLim_pos K hK1
  set S : Set ℚ :=
    {r : ℚ | OMA.S_mo_139457.IsGaussNorm r ∧ |(r.den : ℝ) * α - (r.num : ℝ)| ≤ C / (r.den : ℝ)}
  set B : ℕ := Nat.ceil (C' + (OMA_mo_139457_disproof.qSeq K 2 : ℝ) * α)
  let f : ℚ → ℤ × ℕ := fun r => (r.num, r.den)
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    have h1 : r₁.num = r₂.num := congrArg Prod.fst h
    have h2 : r₁.den = r₂.den := congrArg Prod.snd h
    exact Rat.ext h1 h2
  have hsub : f '' S ⊆ (Set.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ (Set.Iio (OMA_mo_139457_disproof.qSeq K 2)) := by
    rintro _ ⟨r, ⟨hgn, happrox⟩, rfl⟩
    have hden_lt : r.den < OMA_mo_139457_disproof.qSeq K 2 := by
      by_contra hge
      push Not at hge
      exact OMA_mo_139457_disproof.not_isGaussNorm_of_large_den hCC' hC'1 hK_bound hK1 hge happrox hgn
    have hnum_le : |(r.num : ℝ)| ≤ (B : ℝ) := by
      have hden_ge1 : (1 : ℝ) ≤ (r.den : ℝ) := Nat.one_le_cast.mpr r.pos
      have hden_pos : (0 : ℝ) < (r.den : ℝ) := by linarith
      have hc1 : C / (r.den : ℝ) ≤ C' := by
        rw [div_le_iff₀ hden_pos]
        nlinarith
      have htri : |(r.num : ℝ)| ≤ |(r.den : ℝ) * α - (r.num : ℝ)| + |(r.den : ℝ) * α| := by
        have h : (r.num : ℝ) = (r.den : ℝ) * α - ((r.den : ℝ) * α - (r.num : ℝ)) := by ring
        calc |(r.num : ℝ)| = |(r.den : ℝ) * α - ((r.den : ℝ) * α - (r.num : ℝ))| := congrArg abs h
          _ ≤ |(r.den : ℝ) * α| + |(r.den : ℝ) * α - (r.num : ℝ)| := abs_sub _ _
          _ = |(r.den : ℝ) * α - (r.num : ℝ)| + |(r.den : ℝ) * α| := add_comm _ _
      have hprod : |(r.den : ℝ) * α| ≤ (OMA_mo_139457_disproof.qSeq K 2 : ℝ) * α := by
        rw [abs_of_pos (mul_pos hden_pos hα_pos)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hden_lt.le) hα_pos.le
      have hB : C' + (OMA_mo_139457_disproof.qSeq K 2 : ℝ) * α ≤ (B : ℝ) := Nat.le_ceil _
      linarith
    have hnum_int := abs_le.mp (by exact_mod_cast hnum_le : |r.num| ≤ (B : ℤ))
    exact ⟨hnum_int, hden_lt⟩
  have hfin_box : ((Set.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ (Set.Iio (OMA_mo_139457_disproof.qSeq K 2))).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_lt_nat _)
  have hfin : S.Finite := Set.Finite.of_finite_image (hfin_box.subset hsub) hf_inj.injOn
  exact hinf hfin
