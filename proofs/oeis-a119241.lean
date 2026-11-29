import OMAStatements.S_oeis_a119241

namespace OMA.Proof_oeis_a119241

open OMA.S_oeis_a119241

private lemma powerful_mul_sq_cube {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) :
    Powerful (a ^ 2 * p ^ 3) := by
  refine ⟨Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hp.pos), fun q hq hqdvd => ?_⟩
  rcases hq.dvd_mul.mp hqdvd with hqa | hqp
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hqa) 2) _
  · have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
    subst q
    exact dvd_mul_of_dvd_right (pow_dvd_pow p (by decide)) _

private lemma mul_sq_cube_inj {M : ℕ} {p a : Fin M → ℕ}
    (hp : ∀ j, (p j).Prime) (hp_inj : Function.Injective p)
    (ha : ∀ j, 1 ≤ a j) :
    Function.Injective (fun j => a j ^ 2 * p j ^ 3) := by
  intro i j hij
  by_contra hne
  have hp_ne : p i ≠ p j := fun h => hne (hp_inj h)
  have hpi := hp i
  have hpj := hp j
  have hfact := congrArg (fun x => x.factorization (p i)) hij
  have hai0 : a i ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.one_le_iff_ne_zero.mp (ha i))
  have haj0 : a j ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.one_le_iff_ne_zero.mp (ha j))
  have hpi30 : p i ^ 3 ≠ 0 := pow_ne_zero 3 hpi.ne_zero
  have hpj30 : p j ^ 3 ≠ 0 := pow_ne_zero 3 hpj.ne_zero
  rw [Nat.factorization_mul hai0 hpi30, Nat.factorization_mul haj0 hpj30,
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow,
    Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hpi.factorization_self, mul_one] at hfact
  have hzero : (p j).factorization (p i) = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      hp_ne ((Nat.prime_dvd_prime_iff_eq hpi hpj).mp h)
  rw [hzero, mul_zero, add_zero] at hfact
  omega

private lemma ne_sq_cube (n a p : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    n ^ 2 ≠ a ^ 2 * p ^ 3 := by
  intro heq
  have hfact := congrArg (fun x => x.factorization p) heq
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have ha20 : a ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.one_le_iff_ne_zero.mp ha)
  have hp30 : p ^ 3 ≠ 0 := pow_ne_zero 3 hp.ne_zero
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul ha20 hp30, Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, hp.factorization_self, mul_one] at hfact
  omega

private lemma card_filter_lt_div {M : ℕ} (P : Fin M → Prop) [DecidablePred P]
    {B : ℕ} (hM : M = 2 * B + 1) :
    B < (Finset.univ.filter P).card ∨ B < (Finset.univ.filter fun j => ¬ P j).card := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M))) P
  have hcard : (Finset.univ : Finset (Fin M)).card = 2 * B + 1 := by
    rw [Finset.card_univ, Fintype.card_fin, hM]
  omega

private lemma main' : ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < a n := by
  classical
  intro B
  let M : ℕ := 2 * B + 1
  let p : Fin M → ℕ := fun j => Nat.nth Nat.Prime j.val
  have hp : ∀ j, (p j).Prime := fun j =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j.val
  have hp_inj : Function.Injective p := by
    intro i j hij
    exact Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hij)
  let Q : ℕ := 2 * (∑ j : Fin M, p j ^ 2) + 2
  have hQ_pos : 0 < Q := by positivity
  let α : Fin M → ℝ := fun j => 1 / ((p j : ℝ) * Real.sqrt (p j))
  have hα_pos : ∀ j, 0 < α j := fun j => by
    have hp0 : (0 : ℝ) < p j := Nat.cast_pos.mpr (hp j).pos
    positivity
  let grid : Fin (Q ^ M + 1) → (Fin M → Fin Q) := fun t j =>
    ⟨Nat.floor (Int.fract ((t.val : ℝ) * α j) * Q), by
      have h0 : 0 ≤ Int.fract ((t.val : ℝ) * α j) := Int.fract_nonneg _
      have h1 : Int.fract ((t.val : ℝ) * α j) < 1 := Int.fract_lt_one _
      have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
      exact Nat.floor_lt (by positivity) |>.mpr (by nlinarith)⟩
  have hcard : Fintype.card (Fin M → Fin Q) < Fintype.card (Fin (Q ^ M + 1)) := by
    simp
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt grid hcard
  have hdiff : ∃ s₁ s₂ : Fin (Q ^ M + 1), s₁.val < s₂.val ∧ grid s₁ = grid s₂ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨t₁, t₂, hlt, heq⟩
    · exact ⟨t₂, t₁, hlt, heq.symm⟩
  obtain ⟨s₁, s₂, hslt, hgrid⟩ := hdiff
  let n : ℕ := s₂.val - s₁.val
  have hn_pos : 1 ≤ n := by dsimp [n]; omega
  have happrox : ∀ j : Fin M, ∃ a : ℕ, 1 ≤ a ∧
      |(n : ℝ) - (a : ℝ) * ((p j : ℝ) * Real.sqrt (p j))| < 1 / 2 := by
    intro j
    have hg := congrArg Fin.val (congrFun hgrid j)
    dsimp [grid] at hg
    set f₁ := Int.fract ((s₁.val : ℝ) * α j)
    set f₂ := Int.fract ((s₂.val : ℝ) * α j)
    have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
    set k := Nat.floor (f₁ * Q)
    have hk1 : (k : ℝ) ≤ f₁ * Q ∧ f₁ * Q < (k : ℝ) + 1 :=
      ⟨Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hQr.le),
        Nat.lt_floor_add_one _⟩
    have hk2 : (k : ℝ) ≤ f₂ * Q ∧ f₂ * Q < (k : ℝ) + 1 := by
      rw [hg]
      exact ⟨Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hQr.le),
        Nat.lt_floor_add_one _⟩
    have hfrac_abs : |f₂ * Q - f₁ * Q| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hfrac_sub : |f₂ - f₁| < 1 / (Q : ℝ) := by
      rw [← sub_mul, abs_mul, abs_of_pos hQr] at hfrac_abs
      exact (lt_div_iff₀ hQr).mpr hfrac_abs
    let m : ℤ := ⌊(s₂.val : ℝ) * α j⌋ - ⌊(s₁.val : ℝ) * α j⌋
    have hn_cast : (n : ℝ) = (s₂.val : ℝ) - (s₁.val : ℝ) := by
      have : n + s₁.val = s₂.val := Nat.sub_add_cancel hslt.le
      have hc : (n : ℝ) + (s₁.val : ℝ) = (s₂.val : ℝ) := by exact_mod_cast this
      linarith
    have hsub_eq : f₂ - f₁ = (n : ℝ) * α j - (m : ℝ) := by
      simp only [f₁, f₂, m, Int.fract, Int.cast_sub]
      rw [hn_cast]
      ring
    rw [hsub_eq] at hfrac_sub
    have hp_pos : (0 : ℝ) < p j := Nat.cast_pos.mpr (hp j).pos
    have hsq_pos : 0 < (p j : ℝ) * Real.sqrt (p j) :=
      mul_pos hp_pos (Real.sqrt_pos.mpr hp_pos)
    have hmul_abs : |(n : ℝ) - (m : ℝ) * ((p j : ℝ) * Real.sqrt (p j))| <
        ((p j : ℝ) * Real.sqrt (p j)) / Q := by
      have hid : (n : ℝ) - (m : ℝ) * ((p j : ℝ) * Real.sqrt (p j)) =
          ((n : ℝ) * α j - (m : ℝ)) * ((p j : ℝ) * Real.sqrt (p j)) := by
        simp only [α]
        field_simp
      rw [hid, abs_mul, abs_of_pos hsq_pos]
      calc |(n : ℝ) * α j - (m : ℝ)| * ((p j : ℝ) * Real.sqrt (p j))
          < (1 / (Q : ℝ)) * ((p j : ℝ) * Real.sqrt (p j)) :=
            mul_lt_mul_of_pos_right hfrac_sub hsq_pos
        _ = ((p j : ℝ) * Real.sqrt (p j)) / Q := by ring
    have hsqrt_le : Real.sqrt (p j) ≤ p j := by
      have h1p : (1 : ℝ) ≤ p j := by exact_mod_cast (hp j).one_lt.le
      have hsq : Real.sqrt (p j) ^ 2 ≤ (p j : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hp_pos.le]
        nlinarith
      exact (abs_le_of_sq_le_sq' hsq hp_pos.le).2
    have hpj_sq_le : (p j : ℝ) ^ 2 ≤ ∑ i : Fin M, (p i : ℝ) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (p i : ℝ)) (Finset.mem_univ j)
    have hQ_bound : (p j : ℝ) * Real.sqrt (p j) < (Q : ℝ) / 2 := by
      have h1 : (p j : ℝ) * Real.sqrt (p j) ≤ (p j : ℝ) ^ 2 := by
        nlinarith
      have hQ_eq : (Q : ℝ) = 2 * (∑ i : Fin M, (p i : ℝ) ^ 2) + 2 := by
        dsimp [Q]
        push_cast
        rfl
      linarith
    have hlt_half : |(n : ℝ) - (m : ℝ) * ((p j : ℝ) * Real.sqrt (p j))| < 1 / 2 := by
      have hdiv : ((p j : ℝ) * Real.sqrt (p j)) / Q < 1 / 2 := by
        rw [div_lt_div_iff₀ hQr (by norm_num)]
        linarith
      exact hmul_abs.trans hdiv
    have hm_pos_r : (0 : ℝ) < m := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      have hlow : (1 : ℝ) / 2 < (m : ℝ) * ((p j : ℝ) * Real.sqrt (p j)) := by
        linarith [(abs_lt.mp hlt_half).2]
      exact pos_of_mul_pos_left (by linarith) hsq_pos.le
    have hm_pos : 0 < m := Int.cast_pos.mp hm_pos_r
    refine ⟨m.toNat, by omega, ?_⟩
    have hm_eq : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_pos.le
    rwa [hm_eq]
  choose a ha_pos ha_abs using happrox
  have hinterval : ∀ j : Fin M,
      a j ^ 2 * p j ^ 3 ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2) ∨
      (2 ≤ n ∧ a j ^ 2 * p j ^ 3 ∈ Finset.Ioo ((n - 1) ^ 2) (n ^ 2)) := by
    intro j
    have hpj := hp j
    have haj := ha_pos j
    have habs := ha_abs j
    have hp_pos : (0 : ℝ) < p j := Nat.cast_pos.mpr hpj.pos
    have ha_pos_r : (0 : ℝ) < a j := Nat.cast_pos.mpr haj
    let y : ℝ := (a j : ℝ) * ((p j : ℝ) * Real.sqrt (p j))
    have hy_pos : 0 < y := mul_pos ha_pos_r (mul_pos hp_pos (Real.sqrt_pos.mpr hp_pos))
    have hy_sq : y ^ 2 = ((a j ^ 2 * p j ^ 3 : ℕ) : ℝ) := by
      dsimp [y]
      rw [mul_pow, mul_pow, Real.sq_sqrt hp_pos.le]
      push_cast
      ring
    have hne : (n : ℝ) ≠ y := by
      intro hny
      have hsq := congrArg (fun x : ℝ => x ^ 2) hny
      rw [hy_sq] at hsq
      have hnat : n ^ 2 = a j ^ 2 * p j ^ 3 := by exact_mod_cast hsq
      exact ne_sq_cube n (a j) (p j) hpj haj hn_pos hnat
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      have hup : y < (n : ℝ) + 1 := by linarith [(abs_lt.mp habs).1]
      have h1 : ((n : ℝ) ^ 2) < y ^ 2 := by nlinarith [show (0 : ℝ) < n by exact_mod_cast hn_pos]
      have h2 : y ^ 2 < ((n : ℝ) + 1) ^ 2 := by nlinarith
      rw [hy_sq] at h1 h2
      have h1n : n ^ 2 < a j ^ 2 * p j ^ 3 := by exact_mod_cast h1
      have h2n : a j ^ 2 * p j ^ 3 < (n + 1) ^ 2 := by exact_mod_cast h2
      exact Finset.mem_Ioo.mpr ⟨h1n, h2n⟩
    · right
      have hn2 : 2 ≤ n := by
        by_contra hn1
        have hneq1 : n = 1 := by omega
        have hlt1 : y < 1 := by simpa [hneq1] using hgt
        have hsq1 : y ^ 2 < 1 := by nlinarith
        rw [hy_sq] at hsq1
        have hnat1 : a j ^ 2 * p j ^ 3 < 1 := by exact_mod_cast hsq1
        have hp2 := hpj.two_le
        have hp3 : 8 ≤ p j ^ 3 := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ p j ^ 3 := Nat.pow_le_pow_left hp2 3
        have ha1 : 1 ≤ a j ^ 2 := Nat.pow_pos haj
        nlinarith
      have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hlow : (n : ℝ) - 1 < y := by linarith [(abs_lt.mp habs).2]
      have h1 : ((n : ℝ) - 1) ^ 2 < y ^ 2 := by nlinarith
      have h2 : y ^ 2 < (n : ℝ) ^ 2 := by nlinarith
      rw [hy_sq] at h1 h2
      have h1n : (n - 1) ^ 2 < a j ^ 2 * p j ^ 3 := by
        have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        exact_mod_cast (hc ▸ h1)
      have h2n : a j ^ 2 * p j ^ 3 < n ^ 2 := by exact_mod_cast h2
      exact ⟨hn2, Finset.mem_Ioo.mpr ⟨h1n, h2n⟩⟩
  let P : Fin M → Prop := fun j => a j ^ 2 * p j ^ 3 ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2)
  have hinj := mul_sq_cube_inj hp hp_inj ha_pos
  rcases card_filter_lt_div P rfl with h1 | h2
  · refine ⟨n, hn_pos, h1.trans_le ?_⟩
    rw [← Finset.card_image_of_injective _ hinj]
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_image] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    exact Finset.mem_filter.mpr ⟨hj.2, powerful_mul_sq_cube (ha_pos j) (hp j)⟩
  · have hnonempty : (Finset.univ.filter fun j => ¬ P j).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.card_empty] at h2
      omega
    obtain ⟨j₀, hj₀⟩ := hnonempty
    rw [Finset.mem_filter] at hj₀
    have hn2 : 2 ≤ n := ((hinterval j₀).resolve_left hj₀.2).1
    refine ⟨n - 1, by omega, h2.trans_le ?_⟩
    rw [← Finset.card_image_of_injective _ hinj]
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_image] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    rw [show n - 1 + 1 = n by omega]
    exact Finset.mem_filter.mpr ⟨((hinterval j).resolve_left hj.2).2,
      powerful_mul_sq_cube (ha_pos j) (hp j)⟩

end OMA.Proof_oeis_a119241

theorem OMA.solution : type_of% @OMA.S_oeis_a119241.main := OMA.Proof_oeis_a119241.main'
