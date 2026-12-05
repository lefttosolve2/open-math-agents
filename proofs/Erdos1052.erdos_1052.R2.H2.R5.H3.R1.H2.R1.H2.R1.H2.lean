import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1_H2_R1

namespace OMA.UPGap
open Finset

theorem pow_bound (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∀ n : ℕ, (1 + t) ^ n ≤ 1 + (2 ^ n - 1) * t := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    have hA : 0 ≤ 1 + t := by linarith
    calc (1 + t) ^ n * (1 + t) ≤ (1 + (2 ^ n - 1) * t) * (1 + t) :=
          mul_le_mul_of_nonneg_right ih hA
      _ ≤ 1 + (2 ^ n * 2 - 1) * t := by
          nlinarith [mul_nonneg (sub_nonneg.mpr h2) (mul_nonneg h0 (sub_nonneg.mpr h1))]

theorem factor_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / b ≤ ((a : ℚ) + 1) / a := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast (lt_of_lt_of_le ha hab)
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ hb' ha']
  nlinarith

theorem factor_ge_one {x : ℕ} (hx : 0 < x) : (1 : ℚ) ≤ ((x : ℚ) + 1) / x := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  rw [le_div_iff₀ hx']
  linarith

theorem exists_min_pos (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ m ∈ s, 0 < f m) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ m ∈ s, δ ≤ f m := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert x s hx ih =>
    obtain ⟨δ, hδ, hle⟩ := ih (fun m hm => hf m (mem_insert_of_mem hm))
    refine ⟨min δ (f x), lt_min hδ (hf x (mem_insert_self _ _)), ?_⟩
    intro m hm
    rcases mem_insert.mp hm with rfl | hm
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle m hm)

/-- Products of at most `K` factors `(x+1)/x` that stay below `L` stay below `L - δ`. -/
theorem gap : ∀ (K : ℕ) (L : ℚ), ∃ δ : ℚ, 0 < δ ∧ ∀ s : Finset ℕ, s.card ≤ K →
    (∀ x ∈ s, 0 < x) → ∏ x ∈ s, ((x : ℚ) + 1) / x < L →
    ∏ x ∈ s, ((x : ℚ) + 1) / x ≤ L - δ := by
  intro K
  induction K with
  | zero =>
    intro L
    by_cases hL : 1 < L
    · refine ⟨L - 1, by linarith, ?_⟩
      intro s hs _ _
      have : s = ∅ := Finset.card_eq_zero.mp (by omega)
      subst this
      simp
    · refine ⟨1, one_pos, ?_⟩
      intro s hs _ hlt
      have : s = ∅ := Finset.card_eq_zero.mp (by omega)
      subst this
      simp at hlt
      linarith
  | succ K ih =>
    intro L
    choose δf hδpos hδ using ih
    by_cases hL : 1 < L
    swap
    · refine ⟨1, one_pos, ?_⟩
      intro s _ hpos hlt
      have hge1 : (1 : ℚ) ≤ ∏ x ∈ s, ((x : ℚ) + 1) / x :=
        Finset.one_le_prod (fun x hx => factor_ge_one (hpos x hx))
      linarith
    set M : ℕ := ⌈((2 : ℚ) ^ (K + 1) - 1) * 2 / (L - 1)⌉₊ with hM
    obtain ⟨δ', hδ'pos, hδ'le⟩ := exists_min_pos (Finset.range (M + 1))
      (fun m => δf (L * m / (m + 1))) (fun m _ => hδpos _)
    refine ⟨min ((L - 1) / 2) δ', lt_min (by linarith) hδ'pos, ?_⟩
    intro s hcard hpos hlt
    rcases s.eq_empty_or_nonempty with hs | hne
    · subst hs
      simp
      have := min_le_left ((L - 1) / 2) δ'
      linarith
    set m := s.min' hne with hm
    have hms : m ∈ s := Finset.min'_mem s hne
    have hmpos : 0 < m := hpos m hms
    have hmQ : (0 : ℚ) < m := by exact_mod_cast hmpos
    have hmin : ∀ x ∈ s, m ≤ x := fun x hx => Finset.min'_le s x hx
    by_cases hmM : M < m
    · -- all factors are small
      have hfac : ∀ x ∈ s, ((x : ℚ) + 1) / x ≤ ((m : ℚ) + 1) / m :=
        fun x hx => factor_le hmpos (hmin x hx)
      have h1 : ∏ x ∈ s, ((x : ℚ) + 1) / x ≤ (((m : ℚ) + 1) / m) ^ s.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun x hx => by
          have := factor_ge_one (hpos x hx); linarith) hfac
      have h2 : (((m : ℚ) + 1) / m) ^ s.card ≤ (((m : ℚ) + 1) / m) ^ (K + 1) :=
        pow_le_pow_right₀ (factor_ge_one hmpos) hcard
      have hfm : ((m : ℚ) + 1) / m = 1 + 1 / m := by field_simp
      have ht0 : (0 : ℚ) ≤ 1 / m := by positivity
      have ht1 : (1 : ℚ) / m ≤ 1 := by
        rw [div_le_one hmQ]; exact_mod_cast hmpos
      have h3 := pow_bound (1 / m) ht0 ht1 (K + 1)
      have hMle : ((2 : ℚ) ^ (K + 1) - 1) * 2 / (L - 1) ≤ M := Nat.le_ceil _
      have hMm : (M : ℚ) ≤ m := by exact_mod_cast hmM.le
      have h4 : ((2 : ℚ) ^ (K + 1) - 1) * (1 / m) ≤ (L - 1) / 2 := by
        have hL1 : (0 : ℚ) < L - 1 := by linarith
        have hc : ((2 : ℚ) ^ (K + 1) - 1) * 2 ≤ m * (L - 1) := by
          have := (div_le_iff₀ hL1).mp (hMle.trans hMm)
          linarith
        rw [mul_one_div, div_le_div_iff₀ hmQ (by norm_num)]
        linarith
      have := min_le_left ((L - 1) / 2) δ'
      rw [hfm] at h1 h2
      linarith
    · replace hmM := not_lt.mp hmM
      set t := s.erase m with ht
      have htcard : t.card ≤ K := by
        rw [ht, Finset.card_erase_of_mem hms]; omega
      have hsplit : ∏ x ∈ s, ((x : ℚ) + 1) / x =
          (((m : ℚ) + 1) / m) * ∏ x ∈ t, ((x : ℚ) + 1) / x :=
        (Finset.mul_prod_erase s _ hms).symm
      have hfpos : (0 : ℚ) < ((m : ℚ) + 1) / m := by positivity
      have htlt : ∏ x ∈ t, ((x : ℚ) + 1) / x < L * m / (m + 1) := by
        rw [hsplit] at hlt
        have e : L * m / (m + 1) = L / (((m : ℚ) + 1) / m) := by
          field_simp
        rw [e, lt_div_iff₀ hfpos]
        linarith
      have htle := hδ (L * m / (m + 1)) t htcard
        (fun x hx => hpos x (Finset.mem_of_mem_erase hx)) htlt
      have hδm : δ' ≤ δf (L * m / (m + 1)) :=
        hδ'le m (Finset.mem_range.mpr (by omega))
      have := min_le_right ((L - 1) / 2) δ'
      rw [hsplit]
      have hfm1 : (1 : ℚ) ≤ ((m : ℚ) + 1) / m := factor_ge_one hmpos
      calc (((m : ℚ) + 1) / m) * ∏ x ∈ t, ((x : ℚ) + 1) / x
          ≤ (((m : ℚ) + 1) / m) * (L * m / (m + 1) - δ') :=
            mul_le_mul_of_nonneg_left (by linarith) hfpos.le
        _ = L - (((m : ℚ) + 1) / m) * δ' := by
            field_simp
        _ ≤ L - δ' := by nlinarith
        _ ≤ L - min ((L - 1) / 2) δ' := by linarith

theorem u_eq (a c : ℕ) (ha : 0 < a) (hc : Odd c) :
    ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2c : ¬ 2 ∣ c := by
    intro h; exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h)
  have h2c' : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) hc0,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two, Finset.insert_eq]
  have hf : (2 ^ a * c).factorization = (2 ^ a).factorization + c.factorization :=
    Nat.factorization_mul (by positivity) hc0
  rw [hpf, Finset.prod_insert h2c']
  congr 1
  · rw [hf, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h2c,
      Nat.Prime.factorization_pow Nat.prime_two]
    simp
  · apply Finset.prod_congr rfl
    intro q hq
    have hq2 : q ≠ 2 := by rintro rfl; exact h2c' hq
    rw [hf, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two]
    simp [Ne.symm hq2]

theorem solH2 : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1_H2_R1.H2 := by
  intro c hc _ K
  set Uc := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) with hUcdef
  obtain ⟨δ, hδ, hgap⟩ := gap K (2 * c / Uc)
  refine ⟨⌈2 * (c : ℚ) / δ⌉₊, ?_⟩
  intro a S b u ha _ _ hprime hbal hK
  have hu : u = (1 + 2 ^ a) * Uc := u_eq a c (by omega) hc
  have hc0 : 0 < c := hc.pos
  have hUc : 0 < Uc := Finset.prod_pos (fun _ _ => by positivity)
  have hSpos : ∀ x ∈ S, 0 < x := fun x hx => (hprime x hx).1.pos
  have hcQ : (0 : ℚ) < c := by exact_mod_cast hc0
  have hUcQ : (0 : ℚ) < Uc := by exact_mod_cast hUc
  have huQ : (u : ℚ) = (1 + 2 ^ a) * Uc := by exact_mod_cast hu
  have hbQ : (b : ℚ) = 2 ^ a * c := by simp [b]
  have hupos : (0 : ℚ) < u := by rw [huQ]; positivity
  have hSprod : (0 : ℚ) < ∏ q ∈ S, (q : ℚ) :=
    Finset.prod_pos (fun x hx => by exact_mod_cast hSpos x hx)
  have hbalQ : (u : ℚ) * ∏ q ∈ S, ((q : ℚ) + 1) = 2 * b * ∏ q ∈ S, (q : ℚ) := by
    have := congrArg (fun n : ℕ => (n : ℚ)) hbal
    push_cast at this
    simpa [add_comm] using this
  have hprodQ : ∏ x ∈ S, ((x : ℚ) + 1) / x = 2 * b / u := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hSprod.ne' hupos.ne']
    linarith
  have hlt : (2 * b / u : ℚ) < 2 * c / Uc := by
    rw [hbQ, huQ, div_lt_div_iff₀ (by positivity) hUcQ]
    have : (0 : ℚ) < 2 * c * Uc := by positivity
    nlinarith
  have hle := hgap S hK hSpos (hprodQ ▸ hlt)
  rw [hprodQ] at hle
  have hdiff : (2 * c / Uc : ℚ) - 2 * b / u = 2 * c / u := by
    rw [hbQ, huQ]
    field_simp
    ring
  have hδu : δ ≤ 2 * c / u := by linarith
  have h1 : (u : ℚ) ≤ 2 * c / δ := by
    rw [le_div_iff₀ hδ]
    rw [le_div_iff₀ hupos] at hδu
    linarith
  exact_mod_cast h1.trans (Nat.le_ceil _)

end OMA.UPGap

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1_H2_R1.H2 := OMA.UPGap.solH2
