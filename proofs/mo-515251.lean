import OMAStatements.S_mo_515251

open scoped BigOperators Real
open Complex Filter Topology

namespace OMA.P_mo_515251

/-! ### Part 1: Reduction of the floor sum inequality to the Legendre-weighted sum -/

private lemma sum_sq_Icc (k : ℕ) :
    6 * ∑ a ∈ Finset.Icc 1 k, a ^ 2 = k * (k + 1) * (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hmem, mul_add, ih]
    ring

private lemma sum_Ico_one (p : ℕ) (hp : 1 ≤ p) :
    2 * ∑ r ∈ Finset.Ico 1 p, r = p * (p - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  clear hp
  induction m with
  | zero => simp
  | succ m ih =>
    have hIco : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hmem : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
    rw [hIco, Finset.sum_insert hmem, mul_add, ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma legendreSym_values (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 0 ∨ legendreSym p a = 1 ∨ legendreSym p a = -1 := by
  by_cases h : (a : ZMod p) = 0
  · left; exact (legendreSym.eq_zero_iff p a).mpr h
  · right
    simpa [legendreSym] using quadraticChar_dichotomy h

private lemma sum_sq_mod_eq_sum_qr (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), a ^ 2 % p =
      ∑ r ∈ (Finset.Ico 1 p).filter (fun r : ℕ => legendreSym p (r : ℤ) = 1), r := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  refine Finset.sum_bij (fun a _ => a ^ 2 % p) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have ha_ndvd : ¬ p ∣ a := by
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have ha2_ndvd : ¬ p ∣ a ^ 2 := by
      intro hd
      exact ha_ndvd (hp.dvd_of_dvd_pow hd)
    have hmod_pos : 0 < a ^ 2 % p := by
      have hne : a ^ 2 % p ≠ 0 := fun h => ha2_ndvd (Nat.dvd_of_mod_eq_zero h)
      omega
    refine ⟨⟨hmod_pos, Nat.mod_lt _ hp_pos⟩, ?_⟩
    have hcast : ((a ^ 2 % p : ℕ) : ZMod p) = ((a : ZMod p) ^ 2) := by
      rw [ZMod.natCast_mod]
      push_cast
      rfl
    have ha_zmod : (a : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact ha_ndvd
    have hne0 : ((a ^ 2 % p : ℕ) : ZMod p) ≠ 0 := by
      rw [hcast]
      exact pow_ne_zero 2 ha_zmod
    rw [legendreSym.eq_one_iff p (by exact_mod_cast hne0)]
    refine ⟨(a : ZMod p), ?_⟩
    rw [← sq]
    exact_mod_cast hcast
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_Icc] at ha₁ ha₂
    have hmod : ((a₁ : ZMod p)) ^ 2 = ((a₂ : ZMod p)) ^ 2 := by
      have h1 : ((a₁ ^ 2 % p : ℕ) : ZMod p) = ((a₂ ^ 2 % p : ℕ) : ZMod p) := by rw [heq]
      simpa [ZMod.natCast_mod] using h1
    have hfac : ((a₁ : ZMod p) - (a₂ : ZMod p)) * ((a₁ : ZMod p) + (a₂ : ZMod p)) = 0 := by
      linear_combination hmod
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · have heq' : (a₁ : ZMod p) = (a₂ : ZMod p) := sub_eq_zero.mp hsub
      have hv1 : (a₁ : ZMod p).val = a₁ := ZMod.val_natCast_of_lt (by omega)
      have hv2 : (a₂ : ZMod p).val = a₂ := ZMod.val_natCast_of_lt (by omega)
      rw [← hv1, ← hv2, heq']
    · have hsum_z : ((a₁ + a₂ : ℕ) : ZMod p) = 0 := by simpa using hadd
      rw [ZMod.natCast_eq_zero_iff] at hsum_z
      have := Nat.le_of_dvd (by omega) hsum_z
      omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Ico] at hr
    rcases hr with ⟨⟨hr1, hrp⟩, hleg⟩
    have hr0 : (r : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hsq : IsSquare (r : ZMod p) := by
      simpa using (legendreSym.eq_one_iff p (by exact_mod_cast hr0)).mp hleg
    rcases hsq with ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hx
      exact hr0 hx
    have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx0 (by
      rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]))
    have hxlt : x.val < p := x.val_lt
    by_cases hle : x.val ≤ (p - 1) / 2
    · refine ⟨x.val, by simp [Finset.mem_Icc]; omega, ?_⟩
      have hcast : ((x.val ^ 2 % p : ℕ) : ZMod p) = (r : ZMod p) := by
        rw [ZMod.natCast_mod]
        push_cast
        rw [ZMod.natCast_zmod_val, sq, ← hx]
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos), ZMod.val_natCast_of_lt hrp] at hval
      exact hval
    · refine ⟨p - x.val, by simp [Finset.mem_Icc]; omega, ?_⟩
      have hneg : ((p - x.val : ℕ) : ZMod p) = -x := by
        rw [Nat.cast_sub hxlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      have hcast : (((p - x.val) ^ 2 % p : ℕ) : ZMod p) = (r : ZMod p) := by
        rw [ZMod.natCast_mod]
        push_cast
        rw [hneg, neg_sq, sq, ← hx]
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos), ZMod.val_natCast_of_lt hrp] at hval
      exact hval
  · intro _ _
    rfl

private lemma floor_sum_identity (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    (p : ℤ) * (((p : ℤ) - 1) * ((p : ℤ) - 5) - 24 * (OMA.S_mo_515251.F p : ℤ)) =
      12 * ∑ r ∈ Finset.Ico 1 p, (r : ℤ) * legendreSym p (r : ℤ) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_le
  have hdiv : p * OMA.S_mo_515251.F p + ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), a ^ 2 % p =
      ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), a ^ 2 := by
    rw [OMA.S_mo_515251.F, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Nat.div_add_mod (a ^ 2) p
  have hsq : 24 * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), a ^ 2 = p * (p - 1) * (p + 1) := by
    have h6 := sum_sq_Icc ((p - 1) / 2)
    have h2k : 2 * ((p - 1) / 2) = p - 1 := by omega
    have h2k1 : 2 * ((p - 1) / 2) + 1 = p := by omega
    have h2k2 : 2 * (((p - 1) / 2) + 1) = p + 1 := by omega
    calc 24 * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), a ^ 2
        = 4 * (6 * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), a ^ 2) := by ring
      _ = (2 * ((p - 1) / 2)) * (2 * (((p - 1) / 2) + 1)) * (2 * ((p - 1) / 2) + 1) := by
          rw [h6]; ring
      _ = (p - 1) * (p + 1) * p := by rw [h2k1, h2k2, h2k]
      _ = p * (p - 1) * (p + 1) := by ring
  let Sqr := (Finset.Ico 1 p).filter (fun r : ℕ => legendreSym p (r : ℤ) = 1)
  have hqr_nat : ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), a ^ 2 % p = ∑ r ∈ Sqr, r :=
    sum_sq_mod_eq_sum_qr p hp4
  have hsum_leg :
      ∑ r ∈ Finset.Ico 1 p, (r : ℤ) * legendreSym p (r : ℤ) =
        2 * (∑ r ∈ Sqr, (r : ℤ)) - ∑ r ∈ Finset.Ico 1 p, (r : ℤ) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 p)
      (fun r : ℕ => legendreSym p (r : ℤ) = 1) (fun r : ℕ => (r : ℤ) * legendreSym p (r : ℤ))).symm
    rw [hsplit]
    have hpos_part : ∑ r ∈ Sqr, (r : ℤ) * legendreSym p (r : ℤ) = ∑ r ∈ Sqr, (r : ℤ) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have h1 : legendreSym p (r : ℤ) = 1 := (Finset.mem_filter.mp hr).2
      rw [h1, mul_one]
    have hneg_part :
        ∑ r ∈ (Finset.Ico 1 p).filter (fun r : ℕ => ¬ legendreSym p (r : ℤ) = 1),
            (r : ℤ) * legendreSym p (r : ℤ) =
          - ∑ r ∈ (Finset.Ico 1 p).filter (fun r : ℕ => ¬ legendreSym p (r : ℤ) = 1), (r : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at hr
      have hr0 : ((r : ℤ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        intro hd
        have hd' : p ∣ r := Int.natCast_dvd_natCast.mp hd
        have := Nat.le_of_dvd (by omega) hd'
        omega
      have htrich := legendreSym_values p (r : ℤ)
      have hne0 : legendreSym p (r : ℤ) ≠ 0 := by
        rw [Ne, legendreSym.eq_zero_iff]
        exact hr0
      have hneg1 : legendreSym p (r : ℤ) = -1 := by
        rcases htrich with h0 | h1 | hm1
        · exact absurd h0 hne0
        · exact absurd h1 hr.2
        · exact hm1
      rw [hneg1]
      ring
    have htot := (Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 p)
      (fun r : ℕ => legendreSym p (r : ℤ) = 1) (fun r : ℕ => (r : ℤ))).symm
    change ∑ r ∈ Sqr, (r : ℤ) * legendreSym p (r : ℤ) +
        ∑ r ∈ (Finset.Ico 1 p).filter (fun r : ℕ => ¬ legendreSym p (r : ℤ) = 1),
          (r : ℤ) * legendreSym p (r : ℤ) = _
    rw [hpos_part, hneg_part]
    linarith [htot]
  have hsum_all_nat : 2 * ∑ r ∈ Finset.Ico 1 p, r = p * (p - 1) := sum_Ico_one p hp1
  have hdiv_z : (p : ℤ) * (OMA.S_mo_515251.F p : ℤ) + (∑ r ∈ Sqr, (r : ℤ)) =
      ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), ((a ^ 2 : ℕ) : ℤ) := by
    have hdiv' : p * OMA.S_mo_515251.F p + ∑ r ∈ Sqr, r =
        ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), a ^ 2 := by
      rwa [hqr_nat] at hdiv
    have := congrArg (Nat.cast (R := ℤ)) hdiv'
    simpa [Nat.cast_sum] using this
  have hsq_z : 24 * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), ((a ^ 2 : ℕ) : ℤ) =
      (p : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) + 1) := by
    have := congrArg (Nat.cast (R := ℤ)) hsq
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub hp1] at this
    exact this
  have hall_z : 2 * ∑ r ∈ Finset.Ico 1 p, (r : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
    have := congrArg (Nat.cast (R := ℤ)) hsum_all_nat
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub hp1, Nat.cast_one] at this
    exact this
  rw [hsum_leg]
  linarith

/-! ### Part 2: Quadratic Dirichlet character and positivity of L(1, chi) -/

private noncomputable def quadChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)

private lemma quadChar_apply_int (p : ℕ) [Fact p.Prime] (a : ℤ) :
    quadChar p (a : ZMod p) = (legendreSym p a : ℂ) := by
  simp only [quadChar, MulChar.ringHomComp_apply, Int.coe_castRingHom, legendreSym]

private lemma quadChar_apply_nat (p : ℕ) [Fact p.Prime] (n : ℕ) :
    quadChar p (n : ZMod p) = (legendreSym p (n : ℤ) : ℂ) := by
  simpa using quadChar_apply_int p (n : ℤ)

private lemma quadChar_isQuadratic (p : ℕ) [Fact p.Prime] :
    (quadChar p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

private lemma quadChar_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    quadChar p (-1) = -1 := by
  have h : quadChar p ((-1 : ℤ) : ZMod p) = (legendreSym p (-1) : ℂ) :=
    quadChar_apply_int p (-1)
  rw [Int.cast_neg, Int.cast_one] at h
  rw [h]
  have hp2 : p ≠ 2 := by omega
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp4]
  norm_num

private lemma quadChar_ne_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    quadChar p ≠ 1 := by
  intro h
  have h1 : quadChar p (-1) = 1 := by
    rw [h, MulChar.one_apply isUnit_one.neg]
  rw [quadChar_neg_one p hp4] at h1
  norm_num at h1

private lemma quadChar_zero (p : ℕ) [Fact p.Prime] : quadChar p 0 = 0 :=
  MulChar.map_nonunit (quadChar p) not_isUnit_zero

private lemma quadChar_im_zero (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    (quadChar p x).im = 0 := by
  simp [quadChar, MulChar.ringHomComp_apply]

private lemma quadChar_norm_le_one (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    ‖quadChar p x‖ ≤ 1 := by
  simp only [quadChar, MulChar.ringHomComp_apply, Int.coe_castRingHom, Complex.norm_intCast]
  by_cases hx : x = 0
  · subst hx; simp
  · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num

private lemma LFunction_quadChar_real_pos (p : ℕ) [Fact p.Prime]
    {x : ℝ} (hx : 1 < x) :
    (DirichletCharacter.LFunction (quadChar p) (x : ℂ)).im = 0 ∧
      0 < (DirichletCharacter.LFunction (quadChar p) (x : ℂ)).re := by
  have hre : 1 < ((x : ℂ)).re := by simpa using hx
  rw [DirichletCharacter.LFunction_eq_LSeries (quadChar p) hre,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log (quadChar p) hre]
  set f : Nat.Primes → ℂ := fun q => -Complex.log (1 - quadChar p (q : ℕ) * (q : ℂ) ^ (-(x : ℂ)))
  have hterm_im : ∀ q : Nat.Primes, (f q).im = 0 := by
    intro q
    simp only [f, Complex.neg_im, neg_eq_zero]
    have hq_pos : (0 : ℝ) < (q : ℕ) := Nat.cast_pos.mpr q.prop.pos
    have hq2 : (2 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.prop.two_le
    have hrpow_pos : (0 : ℝ) < ((q : ℕ) : ℝ) ^ (-x) := Real.rpow_pos_of_pos hq_pos (-x)
    have hrpow_lt1 : ((q : ℕ) : ℝ) ^ (-x) < 1 := by
      rw [Real.rpow_neg hq_pos.le, inv_lt_one_iff₀]
      right
      exact Real.one_lt_rpow (by linarith) (by linarith)
    have hcast_eq :
        1 - quadChar p (q : ℕ) * ((q : ℕ) : ℂ) ^ (-(x : ℂ)) =
          ((1 - (legendreSym p (q : ℤ) : ℝ) * ((q : ℕ) : ℝ) ^ (-x) : ℝ) : ℂ) := by
      rw [quadChar_apply_nat, ← Complex.ofReal_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow hq_pos.le]
      push_cast
      rfl
    have hpos_real : 0 < 1 - (legendreSym p (q : ℤ) : ℝ) * ((q : ℕ) : ℝ) ^ (-x) := by
      have hleg : |(legendreSym p (q : ℤ) : ℝ)| ≤ 1 := by
        rcases legendreSym_values p (q : ℤ) with h | h | h <;> rw [h] <;> norm_num
      have hmul : (legendreSym p (q : ℤ) : ℝ) * ((q : ℕ) : ℝ) ^ (-x) < 1 := by
        calc (legendreSym p (q : ℤ) : ℝ) * ((q : ℕ) : ℝ) ^ (-x)
            ≤ |(legendreSym p (q : ℤ) : ℝ) * ((q : ℕ) : ℝ) ^ (-x)| := le_abs_self _
          _ = |(legendreSym p (q : ℤ) : ℝ)| * ((q : ℕ) : ℝ) ^ (-x) := by
              rw [abs_mul, abs_of_pos hrpow_pos]
          _ ≤ 1 * ((q : ℕ) : ℝ) ^ (-x) :=
              mul_le_mul_of_nonneg_right hleg hrpow_pos.le
          _ < 1 := by linarith
      linarith
    rw [hcast_eq, ← Complex.ofReal_log hpos_real.le, Complex.ofReal_im]
  have hsum_im : (∑' q : Nat.Primes, f q).im = 0 := by
    by_cases hs : Summable f
    · rw [Complex.im_tsum hs]
      simp [hterm_im]
    · rw [tsum_eq_zero_of_not_summable hs, Complex.zero_im]
  have hreal : ∑' q : Nat.Primes, f q = (((∑' q : Nat.Primes, f q).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hsum_im
  rw [hreal, ← Complex.ofReal_exp]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Real.exp_pos _⟩

private lemma LFunction_quadChar_one_pos (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    (DirichletCharacter.LFunction (quadChar p) 1).im = 0 ∧
      0 < (DirichletCharacter.LFunction (quadChar p) 1).re := by
  have hne : quadChar p ≠ 1 := quadChar_ne_one p hp4
  have hcont : Continuous (fun x : ℝ => DirichletCharacter.LFunction (quadChar p) (x : ℂ)) :=
    (DirichletCharacter.differentiable_LFunction hne).continuous.comp Complex.continuous_ofReal
  have htend : Tendsto (fun x : ℝ => DirichletCharacter.LFunction (quadChar p) (x : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction (quadChar p) 1)) := by
    have ht := (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa only [Complex.ofReal_one] using ht
  have him : (DirichletCharacter.LFunction (quadChar p) 1).im = 0 := by
    have ht_im : Tendsto (fun x : ℝ => (DirichletCharacter.LFunction (quadChar p) (x : ℂ)).im)
        (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction (quadChar p) 1).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp htend
    have hconst : Tendsto (fun x : ℝ => (DirichletCharacter.LFunction (quadChar p) (x : ℂ)).im)
        (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (LFunction_quadChar_real_pos p hx).1.symm
    exact tendsto_nhds_unique ht_im hconst
  have hre_ge : 0 ≤ (DirichletCharacter.LFunction (quadChar p) 1).re := by
    have ht_re : Tendsto (fun x : ℝ => (DirichletCharacter.LFunction (quadChar p) (x : ℂ)).re)
        (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction (quadChar p) 1).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp htend
    refine ge_of_tendsto ht_re ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (LFunction_quadChar_real_pos p hx).2.le
  have hL_ne : DirichletCharacter.LFunction (quadChar p) 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re (quadChar p) (Or.inl hne) (by simp)
  have hre_ne : (DirichletCharacter.LFunction (quadChar p) 1).re ≠ 0 := by
    intro h0
    apply hL_ne
    exact Complex.ext (by simpa using h0) (by simpa using him)
  exact ⟨him, lt_of_le_of_ne hre_ge (Ne.symm hre_ne)⟩

/-! ### Part 3: Schur determination of the quadratic Gauss sum sign -/

private def finZModEquiv (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun j := (j.val : ZMod p)
  invFun a := ⟨a.val, a.val_lt⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv a := ZMod.natCast_zmod_val a

private lemma stdAddChar_nat_eq_pow (p : ℕ) [NeZero p] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod p) = (ZMod.stdAddChar (1 : ZMod p)) ^ k := by
  have h1 : ZMod.stdAddChar (1 : ZMod p) = Complex.exp (2 * π * I / (p : ℂ)) := by
    have := ZMod.stdAddChar_coe (N := p) 1
    simpa using this
  have hk : ZMod.stdAddChar (k : ZMod p) = Complex.exp (2 * π * I * (k : ℂ) / (p : ℂ)) := by
    have := ZMod.stdAddChar_coe (N := p) (k : ℤ)
    simpa using this
  rw [hk, h1, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma card_sq_eq (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (a : ZMod p) :
    ((Finset.univ.filter (fun x : ZMod p => x * x = a)).card : ℂ) = 1 + quadChar p a := by
  have hp : p.Prime := Fact.out
  by_cases ha : a = 0
  · subst ha
    have hfilt : Finset.univ.filter (fun x : ZMod p => x * x = (0 : ZMod p)) = {0} := by
      ext x
      simp
    rw [hfilt, Finset.card_singleton, Nat.cast_one, quadChar_zero, add_zero]
  · by_cases hsq : IsSquare a
    · rcases hsq with ⟨y, rfl⟩
      have hy0 : y ≠ 0 := fun h => ha (by simp [h])
      have hne : y ≠ -y := by
        intro h
        have h2y : (2 : ZMod p) * y = 0 := by linear_combination h
        rcases mul_eq_zero.mp h2y with h2 | hy
        · have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
          have hle := Nat.le_of_dvd (by norm_num) h2dvd
          omega
        · exact hy0 hy
      have hfilt : Finset.univ.filter (fun x : ZMod p => x * x = y * y) = {y, -y} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          have hfac : (x - y) * (x + y) = 0 := by linear_combination hx
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right; exact eq_neg_of_add_eq_zero_left h2
        · rintro (rfl | rfl) <;> ring
      have hq1 : quadChar p (y * y) = 1 := by
        simp only [quadChar, MulChar.ringHomComp_apply, Int.coe_castRingHom]
        have : quadraticChar (ZMod p) (y * y) = 1 :=
          (quadraticChar_one_iff_isSquare ha).mpr ⟨y, rfl⟩
        rw [this]
        norm_num
      rw [hfilt, Finset.card_pair hne, hq1]
      norm_num
    · have hfilt : Finset.univ.filter (fun x : ZMod p => x * x = a) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hx
        exact hsq ⟨x, hx.symm⟩
      have hqm1 : quadChar p a = -1 := by
        simp only [quadChar, MulChar.ringHomComp_apply, Int.coe_castRingHom]
        have : quadraticChar (ZMod p) a = -1 :=
          (quadraticChar_neg_one_iff_not_isSquare).mpr hsq
        rw [this]
        norm_num
      rw [hfilt, Finset.card_empty, hqm1]
      norm_num

private lemma sum_stdAddChar_sq_eq_gaussSum (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1) :
    ∑ x : ZMod p, ψ (x * x) = gaussSum (quadChar p) ψ := by
  have hsum_add : ∑ a : ZMod p, ψ a = 0 := AddChar.sum_eq_zero_of_ne_one hψ
  calc ∑ x : ZMod p, ψ (x * x)
      = ∑ a : ZMod p, ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x * x = a), ψ (x * x) := by
          rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    _ = ∑ a : ZMod p, ((Finset.univ.filter (fun x : ZMod p => x * x = a)).card : ℂ) * ψ a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
            Finset.sum_const, nsmul_eq_mul]
    _ = ∑ a : ZMod p, (1 + quadChar p a) * ψ a := by
          refine Finset.sum_congr rfl fun a _ => by rw [card_sq_eq p hp4 a]
    _ = (∑ a : ZMod p, ψ a) + ∑ a : ZMod p, quadChar p a * ψ a := by
          simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
    _ = gaussSum (quadChar p) ψ := by
          rw [hsum_add, zero_add, gaussSum]

private lemma gaussSum_quadChar_sq (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    gaussSum (quadChar p) ZMod.stdAddChar ^ 2 = -(p : ℂ) := by
  have hsq := gaussSum_sq (quadChar_ne_one p hp4) (quadChar_isQuadratic p)
    (ZMod.isPrimitive_stdAddChar p)
  rw [quadChar_neg_one p hp4, ZMod.card] at hsq
  simpa using hsq

private lemma gaussSum_quadChar_dichotomy (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    gaussSum (quadChar p) ZMod.stdAddChar = I * (Real.sqrt p : ℂ) ∨
      gaussSum (quadChar p) ZMod.stdAddChar = -(I * (Real.sqrt p : ℂ)) := by
  have hp : p.Prime := Fact.out
  have hsq := gaussSum_quadChar_sq p hp4
  have hfac :
      (gaussSum (quadChar p) ZMod.stdAddChar - I * (Real.sqrt p : ℂ)) *
        (gaussSum (quadChar p) ZMod.stdAddChar + I * (Real.sqrt p : ℂ)) = 0 := by
    have hsqrt : ((Real.sqrt p : ℂ)) ^ 2 = (p : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
    calc (gaussSum (quadChar p) ZMod.stdAddChar - I * (Real.sqrt p : ℂ)) *
            (gaussSum (quadChar p) ZMod.stdAddChar + I * (Real.sqrt p : ℂ))
        = gaussSum (quadChar p) ZMod.stdAddChar ^ 2 - I ^ 2 * ((Real.sqrt p : ℂ)) ^ 2 := by ring
      _ = -(p : ℂ) - (-1) * (p : ℂ) := by rw [hsq, Complex.I_sq, hsqrt]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right; exact eq_neg_of_add_eq_zero_left h2

private lemma sum_add_lt_fin (p : ℕ) :
    2 * ∑ i : Fin p, ∑ j ∈ Finset.Ioi i, (j.val + i.val) = p * (p - 1) ^ 2 := by
  have hsym :
      ∑ i : Fin p, ∑ j ∈ Finset.Ioi i, (j.val + i.val) +
        ∑ i : Fin p, ∑ j ∈ Finset.Iio i, (j.val + i.val) =
        ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, (j.val + i.val) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_union]
    · congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => lt_or_gt_of_ne h |>.symm⟩
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj1 hj2
      exact lt_asymm hj1 hj2
  have heq_low :
      ∑ i : Fin p, ∑ j ∈ Finset.Iio i, (j.val + i.val) =
        ∑ i : Fin p, ∑ j ∈ Finset.Ioi i, (j.val + i.val) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Sigma.ext h.2 (heq_of_eq h.1)
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hy
      exact ⟨⟨y.2, y.1⟩, by simp [hy], rfl⟩
    · intro x _
      exact add_comm _ _
  have herase :
      ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, (j.val + i.val) =
        2 * (p - 1) * ∑ i : Fin p, i.val := by
    have h1 : ∀ i : Fin p,
        ∑ j ∈ Finset.univ.erase i, (j.val + i.val) + 2 * i.val =
          ∑ j : Fin p, (j.val + i.val) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have hsum_all :
        ∑ i : Fin p, ∑ j : Fin p, (j.val + i.val) = 2 * p * ∑ i : Fin p, i.val := by
      have h1 : ∀ i : Fin p, ∑ j : Fin p, (j.val + i.val) = (∑ j : Fin p, j.val) + p * i.val := by
        intro i
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum]
      ring
    have hsum_step :
        (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, (j.val + i.val)) +
          2 * ∑ i : Fin p, i.val = 2 * p * ∑ i : Fin p, i.val := by
      rw [← hsum_all, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => h1 i
    rcases p with _ | p'
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    · have h2 : 2 * (p' + 1) * ∑ i : Fin (p' + 1), i.val =
          2 * p' * ∑ i : Fin (p' + 1), i.val + 2 * ∑ i : Fin (p' + 1), i.val := by ring
      rw [h2] at hsum_step
      simpa only [Nat.add_sub_cancel] using Nat.add_right_cancel hsum_step
  have hsum_fin : 2 * ∑ i : Fin p, i.val = p * (p - 1) := by
    rcases p with _ | p'
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_mul]
    · rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => k), Nat.add_sub_cancel]
      have h2 := Finset.sum_range_id_mul_two (p' + 1)
      have hsub : p' + 1 - 1 = p' := by omega
      rw [hsub] at h2
      linarith
  calc 2 * ∑ i : Fin p, ∑ j ∈ Finset.Ioi i, (j.val + i.val)
      = ∑ i : Fin p, ∑ j ∈ Finset.Ioi i, (j.val + i.val) +
          ∑ i : Fin p, ∑ j ∈ Finset.Iio i, (j.val + i.val) := by rw [heq_low, two_mul]
    _ = 2 * (p - 1) * ∑ i : Fin p, i.val := by rw [hsym, herase]
    _ = (p - 1) * (2 * ∑ i : Fin p, i.val) := by ring
    _ = (p - 1) * (p * (p - 1)) := by rw [hsum_fin]
    _ = p * (p - 1) ^ 2 := by ring

private lemma count_lt_fin (p : ℕ) :
    2 * ∑ i : Fin p, (Finset.Ioi i).card = p * (p - 1) := by
  have hsym :
      ∑ i : Fin p, (Finset.Ioi i).card + ∑ i : Fin p, (Finset.Iio i).card =
        ∑ i : Fin p, (Finset.univ.erase i).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => lt_or_gt_of_ne h |>.symm⟩
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj1 hj2
      exact lt_asymm hj1 hj2
  have heq_low : ∑ i : Fin p, (Finset.Iio i).card = ∑ i : Fin p, (Finset.Ioi i).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Sigma.ext h.2 (heq_of_eq h.1)
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hy
      exact ⟨⟨y.2, y.1⟩, by simp [hy], rfl⟩
    · intro _ _; rfl
  have herase : ∑ i : Fin p, (Finset.univ.erase i).card = p * (p - 1) := by
    simp [Finset.card_erase_of_mem, Finset.card_univ]
  linarith

private lemma vandermonde_phase (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    let ζ : ℂ := ZMod.stdAddChar (1 : ZMod p)
    let W : Matrix (Fin p) (Fin p) ℂ := Matrix.vandermonde (fun j : Fin p => ζ ^ j.val)
    ∃ c : ℝ, 0 < c ∧ W.det = (c : ℂ) * ((-1 : ℂ) ^ (p / 4 + 1) * I) := by
  intro ζ W
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hζ : ζ = Complex.exp (2 * π * I / (p : ℂ)) := by
    have := ZMod.stdAddChar_coe (N := p) 1
    simpa [ζ] using this
  have hdiff : ∀ i j : Fin p, i < j →
      ζ ^ j.val - ζ ^ i.val =
        ((2 * Real.sin (π * ((j.val - i.val : ℕ) : ℝ) / p) : ℝ) : ℂ) *
          (I * Complex.exp (I * π * ((j.val + i.val : ℕ) : ℝ) / p)) := by
    intro i j hij
    have hlt : i.val < j.val := hij
    rw [hζ, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hsin : ((Real.sin (π * ((j.val - i.val : ℕ) : ℝ) / p) : ℝ) : ℂ) =
        (Complex.exp (I * (π * ((j.val - i.val : ℕ) : ℝ) / p : ℂ)) -
          Complex.exp (-I * (π * ((j.val - i.val : ℕ) : ℝ) / p : ℂ))) / (2 * I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hcast : ((π * ((j.val - i.val : ℕ) : ℝ) / p : ℝ) : ℂ) =
          (π * ((j.val - i.val : ℕ) : ℝ) / p : ℂ) := by push_cast; rfl
      rw [hcast]
      have harg1 : -(π * ((j.val - i.val : ℕ) : ℝ) / (p : ℂ)) * I =
          -I * (π * ((j.val - i.val : ℕ) : ℝ) / (p : ℂ)) := by ring
      have harg2 : (π * ((j.val - i.val : ℕ) : ℝ) / (p : ℂ)) * I =
          I * (π * ((j.val - i.val : ℕ) : ℝ) / (p : ℂ)) := by ring
      rw [harg1, harg2]
      have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [h2I]
      ring_nf
      simp [Complex.I_sq]
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, hsin]
    have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hring :
        2 * ((Complex.exp (I * (π * ((j.val - i.val : ℕ) : ℝ) / p : ℂ)) -
          Complex.exp (-I * (π * ((j.val - i.val : ℕ) : ℝ) / p : ℂ))) / (2 * I)) *
          (I * Complex.exp (I * π * ((j.val + i.val : ℕ) : ℝ) / p)) =
        (Complex.exp (I * (π * ((j.val - i.val : ℕ) : ℝ) / p : ℂ)) -
          Complex.exp (-I * (π * ((j.val - i.val : ℕ) : ℝ) / p : ℂ))) *
          Complex.exp (I * π * ((j.val + i.val : ℕ) : ℝ) / p) := by
      field_simp [h2I]
    rw [hring, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    have hsub_c : ((j.val - i.val : ℕ) : ℂ) = (j.val : ℂ) - (i.val : ℂ) := by
      exact_mod_cast Nat.cast_sub hlt.le
    have hadd_c : ((j.val + i.val : ℕ) : ℂ) = (j.val : ℂ) + (i.val : ℂ) := by
      push_cast; rfl
    congr 1
    · congr 1
      simp only [Complex.ofReal_natCast]
      rw [hsub_c, hadd_c]
      field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]
      ring
    · congr 1
      simp only [Complex.ofReal_natCast]
      rw [hsub_c, hadd_c]
      field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]
      ring
  let R : ℝ := ∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
    (2 * Real.sin (π * ((j.val - i.val : ℕ) : ℝ) / p))
  have hR_pos : 0 < R := by
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
    have hij_fin : i < j := Finset.mem_Ioi.mp hj
    have hij : i.val < j.val := hij_fin
    refine mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · have hpos_diff : (0 : ℝ) < ((j.val - i.val : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hij
      positivity
    · have hlt_p : ((j.val - i.val : ℕ) : ℝ) < (p : ℝ) := by
        exact_mod_cast (show j.val - i.val < p by omega)
      rw [mul_div_assoc, mul_lt_iff_lt_one_right Real.pi_pos, div_lt_one hp_pos]
      exact hlt_p
  refine ⟨R, hR_pos, ?_⟩
  rw [Matrix.det_vandermonde]
  have hprod_split :
      ∏ i : Fin p, ∏ j ∈ Finset.Ioi i, (ζ ^ j.val - ζ ^ i.val) =
        (R : ℂ) * ∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
          (I * Complex.exp (I * π * ((j.val + i.val : ℕ) : ℝ) / p)) := by
    simp only [R, Complex.ofReal_prod]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => hdiff i j (Finset.mem_Ioi.mp hj)
  rw [hprod_split]
  congr 1
  have hphase_split :
      ∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
          (I * Complex.exp (I * π * ((j.val + i.val : ℕ) : ℝ) / p)) =
        (∏ i : Fin p, ∏ _j ∈ Finset.Ioi i, (I : ℂ)) *
          ∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
            Complex.exp (I * π * ((j.val + i.val : ℕ) : ℝ) / p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_mul_distrib
  rw [hphase_split]
  have hI_pow :
      (∏ i : Fin p, ∏ _j ∈ Finset.Ioi i, (I : ℂ)) = (-1 : ℂ) ^ (p / 4 + 1) * I := by
    simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    have hcnt := count_lt_fin p
    set m := p / 4
    have hp_eq : p = 4 * m + 3 := by omega
    have hsum_eq : ∑ i : Fin p, (Finset.Ioi i).card = 4 * (2 * m ^ 2 + 2 * m) + 2 * m + 3 := by
      have hp1 : p - 1 = 4 * m + 2 := by omega
      have h1 : p * (p - 1) = 2 * (4 * (2 * m ^ 2 + 2 * m) + 2 * m + 3) := by
        rw [hp1, hp_eq]; ring
      omega
    have hI3 : (I : ℂ) ^ 3 = -I := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq, pow_one]; ring
    rw [hsum_eq, pow_add, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul,
      pow_mul, Complex.I_sq, hI3, pow_succ]
    ring
  have hexp_one :
      (∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
          Complex.exp (I * π * ((j.val + i.val : ℕ) : ℝ) / p)) = 1 := by
    simp_rw [← Complex.exp_sum]
    have hsum_exp :
        ∑ i : Fin p, ∑ j ∈ Finset.Ioi i, (I * π * ((j.val + i.val : ℕ) : ℝ) / (p : ℂ)) =
          ((2 * (2 * (p / 4) + 1) ^ 2 : ℕ) : ℂ) * (π * I) := by
      have hfactor : ∀ i : Fin p,
          ∑ j ∈ Finset.Ioi i, (I * π * ((j.val + i.val : ℕ) : ℝ) / (p : ℂ)) =
            (I * π / (p : ℂ)) * ∑ j ∈ Finset.Ioi i, ((j.val + i.val : ℕ) : ℂ) := by
        intro i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      simp_rw [hfactor, ← Finset.mul_sum]
      have hadd := sum_add_lt_fin p
      set m := p / 4
      have hp_eq : p = 4 * m + 3 := by omega
      have hsum_nat :
          ∑ i : Fin p, ∑ j ∈ Finset.Ioi i, (j.val + i.val) = p * (2 * (2 * m + 1) ^ 2) := by
        have hp1 : p - 1 = 4 * m + 2 := by omega
        have h1 : p * (p - 1) ^ 2 = 2 * (p * (2 * (2 * m + 1) ^ 2)) := by
          rw [hp1, hp_eq]; ring
        omega
      have hsum_c :
          ∑ i : Fin p, ∑ j ∈ Finset.Ioi i, ((j.val + i.val : ℕ) : ℂ) =
            (p : ℂ) * ((2 * (2 * m + 1) ^ 2 : ℕ) : ℂ) := by
        have := congrArg (Nat.cast (R := ℂ)) hsum_nat
        simpa [Nat.cast_sum] using this
      rw [hsum_c]
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      field_simp [hp_ne]
    rw [hsum_exp]
    have hcast :
        ((2 * (2 * (p / 4) + 1) ^ 2 : ℕ) : ℂ) * (π * I) =
          (((2 * (p / 4) + 1) ^ 2 : ℕ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [hcast, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hI_pow, hexp_one, mul_one]

private lemma gaussSum_quadChar_eq_I_mul_sqrt (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    gaussSum (quadChar p) ZMod.stdAddChar = I * (Real.sqrt p : ℂ) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hstd_ne_one : (ZMod.stdAddChar (N := p)) ≠ 1 := by
    have h := (ZMod.isPrimitive_stdAddChar p) (a := (1 : ZMod p)) one_ne_zero
    simpa [AddChar.mulShift_one] using h
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hsqrt_sq : ((Real.sqrt p : ℂ)) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hp_pos.le, Complex.ofReal_natCast]
  set ζ : ℂ := ZMod.stdAddChar (1 : ZMod p)
  let W : Matrix (Fin p) (Fin p) ℂ := Matrix.vandermonde (fun j : Fin p => ζ ^ j.val)
  let U : Matrix (Fin p) (Fin p) ℂ := ((Real.sqrt p : ℂ)⁻¹) • W
  let P : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.of fun i j => if (i.val + j.val) % p = 0 then (1 : ℂ) else 0
  have hW_apply : ∀ i j : Fin p, W i j = ζ ^ (i.val * j.val) := by
    intro i j
    simp [W, Matrix.vandermonde, pow_mul]
  have hWW : W * W = (p : ℂ) • P := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, P, Matrix.of_apply, hW_apply]
    have hsum :
        ∑ k : Fin p, ζ ^ (i.val * k.val) * ζ ^ (k.val * j.val) =
          ∑ k : ZMod p, ZMod.stdAddChar (k * ((i.val + j.val : ℕ) : ZMod p)) := by
      refine Fintype.sum_equiv (finZModEquiv p) _ _ fun k => ?_
      rw [← pow_add, show i.val * k.val + k.val * j.val = k.val * (i.val + j.val) by ring]
      rw [← stdAddChar_nat_eq_pow p (k.val * (i.val + j.val))]
      simp [finZModEquiv, Nat.cast_mul]
    rw [hsum]
    have h0 := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := p))
      (((i.val + j.val : ℕ) : ZMod p)) (ZMod.isPrimitive_stdAddChar p)
    rw [h0, ZMod.card]
    split_ifs with hz hmod hmod
    · simp
    · exfalso
      exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz))
    · exfalso
      exact hz ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hmod))
    · simp
  have hUU : U * U = P := by
    simp only [U, Matrix.smul_mul, Matrix.mul_smul, hWW, smul_smul]
    have h1 : (Real.sqrt p : ℂ)⁻¹ * ((Real.sqrt p : ℂ)⁻¹ * (p : ℂ)) = 1 := by
      rw [← hsqrt_sq]
      field_simp [hsqrt_ne]
    rw [h1, one_smul]
  have hPP : P * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.one_apply]
    let k0 : Fin p := ⟨(p - i.val) % p, Nat.mod_lt _ hp.pos⟩
    have hk0_mod : (i.val + k0.val) % p = 0 := by
      simp only [k0]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · have hlt : p - i.val < p := by omega
        rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le i.isLt.le, Nat.mod_self]
    have huniq : ∀ k : Fin p, (i.val + k.val) % p = 0 ↔ k = k0 := by
      intro k
      constructor
      · intro hk
        have hz1 : ((i.val + k.val : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hk)
        have hz2 : ((i.val + k0.val : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hk0_mod)
        have heq_z : (k.val : ZMod p) = (k0.val : ZMod p) := by
          push_cast at hz1 hz2
          linear_combination hz1 - hz2
        have hv := congrArg ZMod.val heq_z
        rw [ZMod.val_natCast_of_lt k.isLt, ZMod.val_natCast_of_lt k0.isLt] at hv
        exact Fin.ext hv
      · rintro rfl; exact hk0_mod
    rw [Finset.sum_eq_single k0]
    · simp only [hk0_mod, ↓reduceIte, one_mul]
      have hkj : (k0.val + j.val) % p = 0 ↔ i = j := by
        constructor
        · intro h
          have hz1 : ((i.val + k0.val : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hk0_mod)
          have hz2 : ((k0.val + j.val : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
          have heq_z : (i.val : ZMod p) = (j.val : ZMod p) := by
            push_cast at hz1 hz2
            linear_combination hz1 - hz2
          have hv := congrArg ZMod.val heq_z
          rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hv
          exact Fin.ext hv
        · rintro rfl
          rwa [add_comm]
      by_cases hij : i = j
      · simp [hij, hkj.mpr hij]
      · simp [hij, mt hkj.mp hij]
    · intro k _ hk
      have hne : (i.val + k.val) % p ≠ 0 := fun h => hk ((huniq k).mp h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k0) h
  have hUP : U * P = P * U := by
    rw [← hUU, Matrix.mul_assoc]
  have hUPU : U * (P * U) = 1 := by
    rw [← hUP, ← Matrix.mul_assoc, hUU, hPP]
  have hW_tr : W.trace = gaussSum (quadChar p) ZMod.stdAddChar := by
    simp only [Matrix.trace, Matrix.diag_apply, hW_apply]
    have hsum :
        ∑ j : Fin p, ζ ^ (j.val * j.val) = ∑ x : ZMod p, ZMod.stdAddChar (x * x) := by
      refine Fintype.sum_equiv (finZModEquiv p) _ _ fun j => ?_
      rw [← stdAddChar_nat_eq_pow p (j.val * j.val)]
      simp [finZModEquiv, Nat.cast_mul]
    rw [hsum, sum_stdAddChar_sq_eq_gaussSum p hp4 _ hstd_ne_one]
  have hU_tr : U.trace = (Real.sqrt p : ℂ)⁻¹ * gaussSum (quadChar p) ZMod.stdAddChar := by
    simp only [U, Matrix.trace_smul, smul_eq_mul, hW_tr]
  have hP_tr : P.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, P, Matrix.of_apply]
    have h0 : (0 : Fin p) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single (0 : Fin p)]
    · simp
    · intro j _ hj
      have hne : (j.val + j.val) % p ≠ 0 := by
        intro h
        have hd : p ∣ 2 * j.val := by
          rw [two_mul]; exact Nat.dvd_of_mod_eq_zero h
        rcases hp.dvd_mul.mp hd with h2 | hj_dvd
        · have := Nat.le_of_dvd (by norm_num) h2; omega
        · have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hj (Fin.ext h0))
          have := Nat.le_of_dvd hpos hj_dvd
          omega
      simp [hne]
    · intro h; exact absurd h0 h
  have hPW_tr : (P * W).trace = -gaussSum (quadChar p) ZMod.stdAddChar := by
    have hdiag : ∀ j : Fin p,
        (P * W) j j = ZMod.stdAddChar (-(finZModEquiv p j * finZModEquiv p j)) := by
      intro j
      simp only [Matrix.mul_apply, P, Matrix.of_apply, hW_apply]
      let k0 : Fin p := ⟨(p - j.val) % p, Nat.mod_lt _ hp.pos⟩
      have hk0_mod : (j.val + k0.val) % p = 0 := by
        simp only [k0]
        by_cases hj0 : j.val = 0
        · simp [hj0]
        · have hlt : p - j.val < p := by omega
          rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le j.isLt.le, Nat.mod_self]
      have hk0_zmod : (k0.val : ZMod p) = -(j.val : ZMod p) := by
        have hz : ((j.val + k0.val : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hk0_mod)
        push_cast at hz
        exact eq_neg_of_add_eq_zero_right hz
      rw [Finset.sum_eq_single k0]
      · simp only [hk0_mod, ↓reduceIte, one_mul]
        rw [← stdAddChar_nat_eq_pow p (k0.val * j.val), Nat.cast_mul, hk0_zmod, neg_mul]
        rfl
      · intro k _ hk
        have hne : (j.val + k.val) % p ≠ 0 := by
          intro h
          apply hk
          have hz1 : ((j.val + k.val : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
          have hz2 : ((j.val + k0.val : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hk0_mod)
          have heq_z : (k.val : ZMod p) = (k0.val : ZMod p) := by
            push_cast at hz1 hz2
            linear_combination hz1 - hz2
          have hv := congrArg ZMod.val heq_z
          rw [ZMod.val_natCast_of_lt k.isLt, ZMod.val_natCast_of_lt k0.isLt] at hv
          exact Fin.ext hv
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ k0) h
    simp only [Matrix.trace, Matrix.diag_apply, hdiag]
    have hsum :
        ∑ j : Fin p, ZMod.stdAddChar (-(finZModEquiv p j * finZModEquiv p j)) =
          ∑ x : ZMod p, (ZMod.stdAddChar (N := p))⁻¹ (x * x) := by
      refine Fintype.sum_equiv (finZModEquiv p) _ _ fun j => ?_
      simp [AddChar.inv_apply]
    have hinv_ne : (ZMod.stdAddChar (N := p))⁻¹ ≠ 1 := fun h => hstd_ne_one (inv_eq_one.mp h)
    rw [hsum, sum_stdAddChar_sq_eq_gaussSum p hp4 _ hinv_ne]
    have hmul := mul_gaussSum_inv_eq_gaussSum (quadChar p) (ZMod.stdAddChar (N := p))
    rw [quadChar_neg_one p hp4, neg_one_mul] at hmul
    linear_combination -hmul
  have hPU_tr : (P * U).trace = -(Real.sqrt p : ℂ)⁻¹ * gaussSum (quadChar p) ZMod.stdAddChar := by
    simp only [U, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hPW_tr]
    ring
  -- Spectral projections of U for the 4 eigenvalues 1, -1, I, -I
  let lam : Fin 4 → ℂ := ![1, -1, I, -I]
  let invLam : Fin 4 → ℂ := ![1, -1, -I, I]
  have hlam0 : lam 0 = 1 := rfl
  have hlam1 : lam 1 = -1 := rfl
  have hlam2 : lam 2 = I := rfl
  have hlam3 : lam 3 = -I := rfl
  have hinv0 : invLam 0 = 1 := rfl
  have hinv1 : invLam 1 = -1 := rfl
  have hinv2 : invLam 2 = -I := rfl
  have hinv3 : invLam 3 = I := rfl
  have hlam_inv : ∀ k : Fin 4, lam k * invLam k = 1 := by
    intro k; fin_cases k <;> simp [lam, invLam]
  have hinv_pow4 : ∀ k : Fin 4, invLam k ^ 4 = 1 := by
    intro k; fin_cases k <;> simp [invLam] <;> norm_num
  let E : Fin 4 → Matrix (Fin p) (Fin p) ℂ := fun k =>
    (4 : ℂ)⁻¹ • ((1 : Matrix (Fin p) (Fin p) ℂ) + invLam k • U +
      (invLam k ^ 2) • P + (invLam k ^ 3) • (P * U))
  have hUE : ∀ k : Fin 4, U * E k = lam k • E k := by
    intro k
    have hstep :
        U * ((1 : Matrix (Fin p) (Fin p) ℂ) + invLam k • U +
          (invLam k ^ 2) • P + (invLam k ^ 3) • (P * U)) =
        lam k • ((1 : Matrix (Fin p) (Fin p) ℂ) + invLam k • U +
          (invLam k ^ 2) • P + (invLam k ^ 3) • (P * U)) := by
      simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hUU, hUP, hUPU,
        smul_add, smul_smul]
      have h0 : lam k * invLam k = 1 := hlam_inv k
      have h1 : lam k * invLam k ^ 2 = invLam k := by
        rw [sq, ← mul_assoc, h0, one_mul]
      have h2 : lam k * invLam k ^ 3 = invLam k ^ 2 := by
        rw [pow_succ', ← mul_assoc, h0, one_mul]
      have h3 : invLam k ^ 3 = lam k := by
        have := hinv_pow4 k
        calc invLam k ^ 3 = invLam k ^ 3 * (lam k * invLam k) := by rw [h0, mul_one]
          _ = lam k * invLam k ^ 4 := by ring
          _ = lam k := by rw [this, mul_one]
      rw [h0, h1, h2, h3, one_smul]
      abel
    simp only [E, Matrix.mul_smul, smul_comm (4 : ℂ)⁻¹ (lam k), hstep]
  have hE_sum : ∑ k : Fin 4, E k = 1 := by
    rw [Fin.sum_univ_four]
    simp only [E, hinv0, hinv1, hinv2, hinv3]
    have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI3 : (I : ℂ) ^ 3 = -I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hI2]; ring
    have hmI2 : (-I : ℂ) ^ 2 = -1 := by rw [neg_sq, hI2]
    have hmI3 : (-I : ℂ) ^ 3 = I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hmI2]; ring
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      hI2, hI3, hmI2, hmI3]
    ring
  have hEE : ∀ k l : Fin 4, E k * E l = if k = l then E k else 0 := by
    intro k l
    have hP_E : P * E l = (lam l ^ 2) • E l := by
      rw [← hUU, Matrix.mul_assoc, hUE l, Matrix.mul_smul, hUE l, smul_smul, ← sq]
    have hPU_E : (P * U) * E l = (lam l ^ 3) • E l := by
      rw [Matrix.mul_assoc, hUE l, Matrix.mul_smul, hP_E, smul_smul, show lam l * lam l ^ 2 = lam l ^ 3 by ring]
    have hcalc :
        E k * E l =
          ((4 : ℂ)⁻¹ * (1 + invLam k * lam l + invLam k ^ 2 * lam l ^ 2 +
            invLam k ^ 3 * lam l ^ 3)) • E l := by
      conv_lhs => rw [show E k = (4 : ℂ)⁻¹ • (1 + invLam k • U + (invLam k ^ 2) • P +
        (invLam k ^ 3) • (P * U)) from rfl]
      simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hUE l, hP_E, hPU_E,
        smul_smul]
      rw [show E l + (invLam k * lam l) • E l = (1 + invLam k * lam l) • E l by
        rw [add_smul, one_smul], ← add_smul, ← add_smul, smul_smul]
    have hcoeff :
        (4 : ℂ)⁻¹ * (1 + invLam k * lam l + invLam k ^ 2 * lam l ^ 2 +
          invLam k ^ 3 * lam l ^ 3) = if k = l then 1 else 0 := by
      have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
      have hI3 : (I : ℂ) ^ 3 = -I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hI2]; ring
      have hmI2 : (-I : ℂ) ^ 2 = -1 := by rw [neg_sq, hI2]
      have hmI3 : (-I : ℂ) ^ 3 = I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hmI2]; ring
      fin_cases k <;> fin_cases l
      all_goals
        simp [lam, invLam, hI2, hI3, hmI2, hmI3]
        try ring_nf
        try simp [Complex.I_sq]
        try norm_num
        try ring
    rw [hcalc, hcoeff]
    split_ifs with hkl
    · subst hkl; rw [one_smul]
    · rw [zero_smul]
  -- Direct sum decomposition of (Fin p → ℂ) into the 4 eigenspaces
  let V := Fin p → ℂ
  let uLin : V →ₗ[ℂ] V := Matrix.toLin' U
  let eLin : Fin 4 → (V →ₗ[ℂ] V) := fun k => Matrix.toLin' (E k)
  let N : Fin 4 → Submodule ℂ V := fun k => LinearMap.range (eLin k)
  have hInt : DirectSum.IsInternal N := by
    rw [DirectSum.IsInternal]
    constructor
    · intro x y hxy
      have hsub : DirectSum.coeAddMonoidHom N (x - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      suffices h0 : x - y = 0 from sub_eq_zero.mp h0
      apply DirectSum.ext
      intro j
      have hsum0 : ∑ k : Fin 4, (((x - y) k : N k) : V) = 0 := by
        have hcoe : DirectSum.coeAddMonoidHom N (x - y) = ∑ k : Fin 4, (((x - y) k : N k) : V) := by
          rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
          exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
            have hkz : (x - y) k = 0 := DFinsupp.notMem_support_iff.mp hk
            simp [hkz]
        rw [← hcoe, hsub]
      have happ := congrArg (eLin j) hsum0
      rw [map_zero, map_sum] at happ
      have hterm : ∀ k : Fin 4, eLin j (((x - y) k : N k) : V) =
          if j = k then (((x - y) j : N j) : V) else 0 := by
        intro k
        obtain ⟨w, hw⟩ := ((x - y) k).prop
        rw [← hw]
        have hmul_eq : eLin j (eLin k w) = Matrix.mulVec (E j * E k) w := by
          simp only [V, eLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
        rw [hmul_eq, hEE j k]
        split_ifs with hjk
        · subst hjk; exact hw
        · simp
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at happ
      exact Subtype.ext happ
    · intro v
      refine ⟨∑ k : Fin 4, DirectSum.of (fun k => N k) k ⟨eLin k v, ⟨v, rfl⟩⟩, ?_⟩
      simp only [map_sum, DirectSum.coeAddMonoidHom_of]
      have hsum_v : ∑ k : Fin 4, eLin k v = Matrix.mulVec (∑ k : Fin 4, E k) v := by
        simp only [V, eLin, Matrix.toLin'_apply, Matrix.sum_mulVec]
      rw [hsum_v, hE_sum, Matrix.one_mulVec]
  have hu_maps : ∀ k : Fin 4, Set.MapsTo uLin (N k) (N k) := by
    intro k v hv
    rcases hv with ⟨w, rfl⟩
    refine ⟨lam k • w, ?_⟩
    simp only [V, eLin, uLin, Matrix.toLin'_apply]
    rw [Matrix.mulVec_mulVec, hUE k, Matrix.mulVec_smul]
    exact (Matrix.smul_mulVec (lam k) (E k) w).symm
  have hu_restrict : ∀ k : Fin 4, uLin.restrict (hu_maps k) = lam k • LinearMap.id := by
    intro k
    refine LinearMap.ext fun x => Subtype.ext ?_
    rcases x with ⟨v, w, rfl⟩
    change uLin (eLin k w) = lam k • eLin k w
    simp only [V, uLin, eLin, Matrix.toLin'_apply]
    rw [Matrix.mulVec_mulVec, hUE k, Matrix.smul_mulVec]
  let b : (k : Fin 4) → Module.Basis _ ℂ (N k) := fun k => Module.Free.chooseBasis ℂ (N k)
  let B := hInt.collectedBasis b
  have hU_det_eig : U.det = ∏ k : Fin 4, lam k ^ Module.finrank ℂ (N k) := by
    have hdet1 : U.det = LinearMap.det uLin := (LinearMap.det_toLin' U).symm
    have hdiag : LinearMap.toMatrix B B uLin = Matrix.diagonal (fun x => lam x.1) := by
      rw [LinearMap.toMatrix_directSum_collectedBasis_eq_blockDiagonal' hInt hInt b b hu_maps]
      ext ⟨k, a⟩ ⟨l, c⟩
      by_cases hkl : k = l
      · subst hkl
        simp only [Matrix.blockDiagonal'_apply, ↓reduceDIte, cast_eq, hu_restrict,
          map_smul, LinearMap.toMatrix_id, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.diagonal_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and, mul_ite, mul_one, mul_zero]
      · simp only [Matrix.blockDiagonal'_apply, hkl, ↓reduceDIte,
          Matrix.diagonal_apply, Sigma.mk.inj_iff, false_and, ↓reduceIte]
    rw [hdet1, ← LinearMap.det_toMatrix B uLin, hdiag, Matrix.det_diagonal, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Finset.prod_const, Finset.card_univ, Module.finrank_eq_card_basis (b k)]
  have hE_tr_dim : ∀ k : Fin 4, (E k).trace = (Module.finrank ℂ (N k) : ℂ) := by
    intro k
    have hmaps : ∀ j : Fin 4, Set.MapsTo (eLin k) (N j) (N j) := by
      intro j v hv
      rcases hv with ⟨w, rfl⟩
      have hcomp : eLin k (eLin j w) = Matrix.mulVec (if k = j then E k else 0) w := by
        simp only [V, eLin, Matrix.toLin'_apply]
        rw [Matrix.mulVec_mulVec, hEE k j]
      rw [hcomp]
      split_ifs with hkj
      · subst hkj; exact ⟨w, rfl⟩
      · simp
    have htr1 : (E k).trace = LinearMap.trace ℂ V (eLin k) := (Matrix.trace_toLin'_eq (E k)).symm
    rw [htr1, LinearMap.trace_eq_sum_trace_restrict hInt hmaps]
    rw [Finset.sum_eq_single k]
    · have hid : (eLin k).restrict (hmaps k) = LinearMap.id := by
        refine LinearMap.ext fun x => Subtype.ext ?_
        rcases x with ⟨v, w, rfl⟩
        change eLin k (eLin k w) = eLin k w
        simp only [V, eLin, Matrix.toLin'_apply]
        rw [Matrix.mulVec_mulVec, hEE k k, if_pos rfl]
      rw [hid, LinearMap.trace_id]
    · intro j _ hjk
      have hzero : (eLin k).restrict (hmaps j) = 0 := by
        refine LinearMap.ext fun x => Subtype.ext ?_
        rcases x with ⟨v, w, rfl⟩
        change eLin k (eLin j w) = 0
        simp only [V, eLin, Matrix.toLin'_apply]
        rw [Matrix.mulVec_mulVec, hEE k j, if_neg (Ne.symm hjk), Matrix.zero_mulVec]
      rw [hzero, map_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  -- Compute traces of E k explicitly
  set g := gaussSum (quadChar p) ZMod.stdAddChar
  have hE_tr_formula : ∀ k : Fin 4,
      (E k).trace = (4 : ℂ)⁻¹ * ((p : ℂ) + invLam k * ((Real.sqrt p : ℂ)⁻¹ * g) +
        invLam k ^ 2 * 1 + invLam k ^ 3 * (-(Real.sqrt p : ℂ)⁻¹ * g)) := by
    intro k
    simp only [E, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, hU_tr, hP_tr, hPU_tr]
  -- Compare with Vandermonde determinant phase to rule out g = -I * sqrt(p)
  rcases gaussSum_quadChar_dichotomy p hp4 with hpos_g | hneg_g
  · exact hpos_g
  · exfalso
    set m := p / 4
    have hp_eq : p = 4 * m + 3 := by omega
    have hg_div : (Real.sqrt p : ℂ)⁻¹ * g = -I := by
      rw [show g = -(I * (Real.sqrt p : ℂ)) from hneg_g]
      field_simp [hsqrt_ne]
    have hg_div_neg : -(Real.sqrt p : ℂ)⁻¹ * g = I := by
      rw [neg_mul, hg_div, neg_neg]
    have hd0 : Module.finrank ℂ (N 0) = m + 1 := by
      have h := (hE_tr_dim 0).symm.trans (hE_tr_formula 0)
      rw [hg_div, hg_div_neg, hinv0] at h
      have hp_c : (p : ℂ) = 4 * (m : ℂ) + 3 := by exact_mod_cast hp_eq
      have hnat : ((Module.finrank ℂ (N 0) : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by
        rw [h, hp_c]; push_cast; ring
      exact Nat.cast_injective hnat
    have hd1 : Module.finrank ℂ (N 1) = m + 1 := by
      have h := (hE_tr_dim 1).symm.trans (hE_tr_formula 1)
      rw [hg_div, hg_div_neg, hinv1] at h
      have hp_c : (p : ℂ) = 4 * (m : ℂ) + 3 := by exact_mod_cast hp_eq
      have hnat : ((Module.finrank ℂ (N 1) : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by
        rw [h, hp_c]; push_cast; ring
      exact Nat.cast_injective hnat
    have hd2 : Module.finrank ℂ (N 2) = m := by
      have h := (hE_tr_dim 2).symm.trans (hE_tr_formula 2)
      rw [hg_div, hg_div_neg, hinv2] at h
      have hp_c : (p : ℂ) = 4 * (m : ℂ) + 3 := by exact_mod_cast hp_eq
      have hnat : ((Module.finrank ℂ (N 2) : ℕ) : ℂ) = (m : ℂ) := by
        rw [h, hp_c]
        have h1 : (-I : ℂ) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
        have h2 : (-I : ℂ) ^ 3 = I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, h1]; ring
        rw [h1, h2]
        ring_nf
        simp [Complex.I_sq]
      exact Nat.cast_injective hnat
    have hd3 : Module.finrank ℂ (N 3) = m + 1 := by
      have h := (hE_tr_dim 3).symm.trans (hE_tr_formula 3)
      rw [hg_div, hg_div_neg, hinv3] at h
      have hp_c : (p : ℂ) = 4 * (m : ℂ) + 3 := by exact_mod_cast hp_eq
      have hnat : ((Module.finrank ℂ (N 3) : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by
        rw [h, hp_c]
        have h1 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
        have h2 : (I : ℂ) ^ 3 = -I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, h1]; ring
        rw [h1, h2]
        push_cast
        ring_nf
        simp [Complex.I_sq]
        ring
      exact Nat.cast_injective hnat
    have hU_det_neg : U.det = -((-1 : ℂ) ^ (m + 1) * I) := by
      rw [hU_det_eig, Fin.prod_univ_four, hd0, hd1, hd2, hd3, hlam0, hlam1, hlam2, hlam3,
        one_pow, one_mul]
      have hI_cancel : (I : ℂ) ^ m * (-I : ℂ) ^ (m + 1) = -I := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]
        have : (I : ℂ) * (-I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        rw [this, one_pow, one_mul]
      rw [mul_assoc, hI_cancel]
      ring
    obtain ⟨c, hc_pos, hW_det⟩ := vandermonde_phase p hp4
    have hU_det_pos :
        U.det = ((c / (Real.sqrt p) ^ p : ℝ) : ℂ) * ((-1 : ℂ) ^ (m + 1) * I) := by
      simp only [U, Matrix.det_smul, Fintype.card_fin]
      rw [hW_det]
      push_cast
      rw [div_eq_mul_inv, inv_pow]
      ring
    have hphase_ne : (-1 : ℂ) ^ (m + 1) * I ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) Complex.I_ne_zero
    have hceq : ((c / (Real.sqrt p) ^ p : ℝ) : ℂ) = -1 := by
      apply mul_right_cancel₀ hphase_ne
      rw [← hU_det_pos, hU_det_neg]
      ring
    have hc_real : c / (Real.sqrt p) ^ p = -1 := by
      exact_mod_cast hceq
    have hc_gt : 0 < c / (Real.sqrt p) ^ p := div_pos hc_pos (pow_pos hsqrt_pos p)
    linarith

/-! ### Part 4: Abel summation and Dirichlet's L(1, chi) formula -/

private noncomputable def partialSum (p : ℕ) [Fact p.Prime] (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, quadChar p (n : ZMod p)

private lemma partialSum_zero (p : ℕ) [Fact p.Prime] : partialSum p 0 = 0 := by
  simp [partialSum]

private lemma partialSum_succ (p : ℕ) [Fact p.Prime] (N : ℕ) :
    partialSum p (N + 1) = partialSum p N + quadChar p ((N + 1 : ℕ) : ZMod p) := by
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem : N + 1 ∉ Finset.Icc 1 N := by simp
  rw [partialSum, hIcc, Finset.sum_insert hmem, add_comm, partialSum]

private lemma partialSum_add_period (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (N : ℕ) :
    partialSum p (N + p) = partialSum p N := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsplit : Finset.Icc 1 (N + p) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N + p) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (N + p)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [partialSum, hsplit, Finset.sum_union hdisj]
  have hper : ∑ n ∈ Finset.Icc (N + 1) (N + p), quadChar p (n : ZMod p) = 0 := by
    have hbij : ∑ n ∈ Finset.Icc (N + 1) (N + p), quadChar p (n : ZMod p) =
        ∑ a : ZMod p, quadChar p a := by
      refine Finset.sum_bij (fun n _ => (n : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_Icc] at hn₁ hn₂
        have hsub : ((((n₁ : ℤ) - (n₂ : ℤ)) : ℤ) : ZMod p) = 0 := by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]
          exact heq
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
        rcases hsub with ⟨k, hk⟩
        have hsmall : |(n₁ : ℤ) - (n₂ : ℤ)| < p := by
          rw [abs_lt]; constructor <;> omega
        have hk0 : k = 0 := by
          by_contra hk_ne
          have h1 : (p : ℤ) ≤ |(p : ℤ) * k| := by
            rw [abs_mul, abs_of_pos (by exact_mod_cast hp.pos)]
            have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
            nlinarith
          rw [← hk] at h1
          omega
        subst hk0
        simp only [mul_zero] at hk
        omega
      · intro a _
        let r := (a - ((N + 1 : ℕ) : ZMod p)).val
        refine ⟨N + 1 + r, ?_, ?_⟩
        · simp only [Finset.mem_Icc]
          have hr : r < p := ZMod.val_lt _
          omega
        · rw [Nat.cast_add, ZMod.natCast_zmod_val]
          ring
    rw [hbij]
    exact MulChar.sum_eq_zero_of_ne_one (quadChar_ne_one p hp4)
  rw [hper, add_zero, partialSum]

private lemma norm_partialSum_le (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (N : ℕ) :
    ‖partialSum p N‖ ≤ (p : ℝ) := by
  have hp : p.Prime := Fact.out
  have hmod : partialSum p N = partialSum p (N % p) := by
    have hdiv : N = N % p + p * (N / p) := (Nat.mod_add_div N p).symm
    conv_lhs => rw [hdiv]
    generalize N / p = q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← add_assoc, partialSum_add_period p hp4, ih]
  rw [hmod, partialSum]
  calc ‖∑ n ∈ Finset.Icc 1 (N % p), quadChar p (n : ZMod p)‖
      ≤ ∑ n ∈ Finset.Icc 1 (N % p), ‖quadChar p (n : ZMod p)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 (N % p), (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => quadChar_norm_le_one p _
    _ = ((Finset.Icc 1 (N % p)).card : ℝ) := by simp
    _ ≤ (p : ℝ) := by
        have hcard : (Finset.Icc 1 (N % p)).card = N % p := by simp
        rw [hcard]
        exact_mod_cast (Nat.mod_lt N hp.pos).le

private lemma abel_sum_fin (p : ℕ) [Fact p.Prime] (a : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range M, quadChar p ((n + 1 : ℕ) : ZMod p) * (a (n + 1) : ℂ) =
      partialSum p M * (a (M + 1) : ℂ) +
        ∑ n ∈ Finset.range M, partialSum p (n + 1) * (((a (n + 1) - a (n + 2) : ℝ) : ℂ)) := by
  induction M with
  | zero => simp [partialSum_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, partialSum_succ]
    push_cast
    ring

private lemma abel_sum_tsum (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (a : ℕ → ℝ)
    (ha_tend : Tendsto a atTop (𝓝 0))
    (hs1 : Summable (fun n : ℕ => quadChar p ((n + 1 : ℕ) : ZMod p) * (a (n + 1) : ℂ)))
    (hs2 : Summable (fun n : ℕ => partialSum p (n + 1) * (((a (n + 1) - a (n + 2) : ℝ) : ℂ)))) :
    ∑' n : ℕ, quadChar p ((n + 1 : ℕ) : ZMod p) * (a (n + 1) : ℂ) =
      ∑' n : ℕ, partialSum p (n + 1) * (((a (n + 1) - a (n + 2) : ℝ) : ℂ)) := by
  have h1 := hs1.hasSum.tendsto_sum_nat
  have h2 := hs2.hasSum.tendsto_sum_nat
  have hrem : Tendsto (fun M : ℕ => partialSum p M * (a (M + 1) : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun M : ℕ => (p : ℝ) * ‖a (M + 1)‖)
      (fun M => norm_nonneg _) (fun M => ?_) ?_
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (norm_partialSum_le p hp4 M) (norm_nonneg _)
    · have ha' : Tendsto (fun M : ℕ => ‖a (M + 1)‖) atTop (𝓝 0) :=
        (tendsto_zero_iff_norm_tendsto_zero.mp ha_tend).comp (tendsto_add_atTop_nat 1)
      simpa using ha'.const_mul (p : ℝ)
  have hsum : Tendsto
      (fun M : ℕ => partialSum p M * (a (M + 1) : ℂ) +
        ∑ n ∈ Finset.range M, partialSum p (n + 1) * (((a (n + 1) - a (n + 2) : ℝ) : ℂ)))
      atTop (𝓝 (0 + ∑' n : ℕ, partialSum p (n + 1) * (((a (n + 1) - a (n + 2) : ℝ) : ℂ)))) :=
    hrem.add h2
  rw [zero_add] at hsum
  have hcongr : Tendsto
      (fun M : ℕ => ∑ n ∈ Finset.range M, quadChar p ((n + 1 : ℕ) : ZMod p) * (a (n + 1) : ℂ))
      atTop (𝓝 (∑' n : ℕ, partialSum p (n + 1) * (((a (n + 1) - a (n + 2) : ℝ) : ℂ)))) := by
    refine hsum.congr fun M => (abel_sum_fin p a M).symm
  exact tendsto_nhds_unique h1 hcongr

private lemma rpow_sub_le_two_div_sq {x s : ℝ} (hx : 1 ≤ x) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    0 ≤ x ^ (-s) - (x + 1) ^ (-s) ∧ x ^ (-s) - (x + 1) ^ (-s) ≤ 2 / x ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hnonneg : 0 ≤ x ^ (-s) - (x + 1) ^ (-s) := by
    rw [sub_nonneg, Real.rpow_neg hx_pos.le, Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos s)
      (Real.rpow_le_rpow hx_pos.le (by linarith) (by linarith))
  refine ⟨hnonneg, ?_⟩
  have hderiv : ∀ t ∈ Set.Icc x (x + 1),
      HasDerivAt (fun u : ℝ => u ^ (-s)) ((-s) * t ^ (-s - 1)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht.1
    simpa using Real.hasDerivAt_rpow_const (p := -s) (Or.inl ht_pos.ne')
  have hmvt := exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ (-s))
    (fun t => (-s) * t ^ (-s - 1)) (show x < x + 1 by linarith)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
  rcases hmvt with ⟨c, ⟨hxc, _⟩, hslope⟩
  have hc1 : 1 ≤ c := le_trans hx hxc.le
  have hc_pos : 0 < c := by linarith
  have hdiff : x ^ (-s) - (x + 1) ^ (-s) = s * c ^ (-s - 1) := by
    have h1 : (x + 1) ^ (-s) - x ^ (-s) = (-s) * c ^ (-s - 1) := by
      have : x + 1 - x = 1 := by ring
      rw [this, div_one] at hslope
      exact hslope.symm
    linarith
  rw [hdiff]
  have hpow1 : c ^ (-s - 1) ≤ c ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
  have hpow2 : c ^ (-2 : ℝ) ≤ x ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hc_pos.le, Real.rpow_neg hx_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos 2)
      (Real.rpow_le_rpow hx_pos.le hxc.le (by norm_num))
  have hpow3 : x ^ (-2 : ℝ) = 1 / x ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le,
      Real.rpow_natCast, one_div]
  calc s * c ^ (-s - 1) ≤ 2 * (1 / x ^ 2) := by
        have hle : c ^ (-s - 1) ≤ 1 / x ^ 2 := hpow3 ▸ le_trans hpow1 hpow2
        nlinarith [Real.rpow_pos_of_pos hc_pos (-s - 1)]
    _ = 2 / x ^ 2 := by ring

private lemma LFunction_one_eq_abel_tsum (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    DirichletCharacter.LFunction (quadChar p) 1 =
      ∑' n : ℕ, partialSum p (n + 1) * (((1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)) := by
  have hp : p.Prime := Fact.out
  let g_lim : ℕ → ℂ := fun n =>
    partialSum p (n + 1) * (((1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ))
  let F_s : ℝ → ℕ → ℂ := fun s n =>
    partialSum p (n + 1) *
      (((((n + 1 : ℕ) : ℝ) ^ (-s) - ((n + 2 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ))
  let bound : ℕ → ℝ := fun n => (p : ℝ) * (2 / ((n + 1 : ℕ) : ℝ) ^ 2)
  have hbound_sum : Summable bound := by
    have h1 : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)
    have h2 : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mpr h1
    simpa [bound, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2.mul_left ((p : ℝ) * 2)
  have hF_eq_L : ∀ s : ℝ, 1 < s → s ≤ 2 →
      DirichletCharacter.LFunction (quadChar p) (s : ℂ) = ∑' n : ℕ, F_s s n := by
    intro s hs1 hs2
    have hre : 1 < ((s : ℂ)).re := by simpa using hs1
    rw [DirichletCharacter.LFunction_eq_LSeries (quadChar p) hre, LSeries]
    have hterm_zero : LSeries.term (fun n => quadChar p (n : ZMod p)) (s : ℂ) 0 = 0 := by
      simp
    have hshift :
        ∑' n : ℕ, LSeries.term (fun k => quadChar p (k : ZMod p)) (s : ℂ) n =
          ∑' n : ℕ, quadChar p ((n + 1 : ℕ) : ZMod p) * (((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ)) := by
      have hs_ls : LSeriesSummable (fun k => quadChar p (k : ZMod p)) (s : ℂ) :=
        ZMod.LSeriesSummable_of_one_lt_re (quadChar p) hre
      rw [hs_ls.tsum_eq_zero_add, hterm_zero, zero_add]
      refine tsum_congr fun n => ?_
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv]
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      congr 1
      rw [← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        Complex.ofReal_cpow hn_pos.le]
    rw [hshift]
    have hs1_sum : Summable (fun n : ℕ =>
        quadChar p ((n + 1 : ℕ) : ZMod p) * (((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ))) := by
      have hs_ls := ZMod.LSeriesSummable_of_one_lt_re (quadChar p) hre
      have hs_shift := (summable_nat_add_iff 1).mpr hs_ls
      refine hs_shift.congr fun n => ?_
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv]
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      congr 1
      rw [← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        Complex.ofReal_cpow hn_pos.le]
    have hs2_sum : Summable (F_s s) := by
      refine Summable.of_norm_bounded hbound_sum fun n => ?_
      simp only [F_s, bound, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hx1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hb := rpow_sub_le_two_div_sq hx1 hs1.le hs2
      have hcast2 : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast2, abs_of_nonneg hb.1]
      exact mul_le_mul (norm_partialSum_le p hp4 (n + 1)) hb.2 hb.1 (Nat.cast_nonneg p)
    have ha_tend : Tendsto (fun k : ℕ => (k : ℝ) ^ (-s)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < s by linarith)).comp tendsto_natCast_atTop_atTop
    exact abel_sum_tsum p hp4 (fun k : ℕ => (k : ℝ) ^ (-s)) ha_tend hs1_sum hs2_sum
  have htend_F : Tendsto (fun s : ℝ => ∑' n : ℕ, F_s s n) (𝓝[>] (1 : ℝ)) (𝓝 (∑' n : ℕ, g_lim n)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum ?_ ?_
    · intro n
      have h1 : Tendsto (fun s : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-s)) (𝓝[>] (1 : ℝ))
          (𝓝 (((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)))) := by
        have hc : Continuous (fun s : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-s)) :=
          continuous_const.rpow continuous_neg (fun _ => Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun s : ℝ => ((n + 2 : ℕ) : ℝ) ^ (-s)) (𝓝[>] (1 : ℝ))
          (𝓝 (((n + 2 : ℕ) : ℝ) ^ (-(1 : ℝ)))) := by
        have hc : Continuous (fun s : ℝ => ((n + 2 : ℕ) : ℝ) ^ (-s)) :=
          continuous_const.rpow continuous_neg (fun _ => Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))))
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hsub := h1.sub h2
      rw [Real.rpow_neg_one, Real.rpow_neg_one, ← one_div, ← one_div] at hsub
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hsub).const_mul _
    · filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs n
      simp only [F_s, bound, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hx1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hb := rpow_sub_le_two_div_sq hx1 hs.1.le hs.2.le
      have hcast2 : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast2, abs_of_nonneg hb.1]
      exact mul_le_mul (norm_partialSum_le p hp4 (n + 1)) hb.2 hb.1 (Nat.cast_nonneg p)
  have htend_L : Tendsto (fun s : ℝ => DirichletCharacter.LFunction (quadChar p) (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction (quadChar p) 1)) := by
    have hcont : Continuous (fun x : ℝ => DirichletCharacter.LFunction (quadChar p) (x : ℂ)) :=
      (DirichletCharacter.differentiable_LFunction (quadChar_ne_one p hp4)).continuous.comp
        Complex.continuous_ofReal
    have ht := (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa only [Complex.ofReal_one] using ht
  have htend_L' : Tendsto (fun s : ℝ => DirichletCharacter.LFunction (quadChar p) (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (∑' n : ℕ, g_lim n)) := by
    refine htend_F.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs
    exact (hF_eq_L s hs.1 hs.2.le).symm
  exact tendsto_nhds_unique htend_L htend_L'

private lemma boundA_summable (p : ℕ) :
    Summable (fun n : ℕ => (p : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) := by
  have h1 : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)
  have h2 : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).mpr h1
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (h2.mul_left (p : ℝ))
  · have hle : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.succ_pos n)) (by exact_mod_cast Nat.le_succ (n + 1))
    exact mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr hle)
  · have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (n + 1))
    have hdiff : 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) =
        1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
      have : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
      field_simp [hn1.ne', hn2.ne']
      linarith
    rw [hdiff]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg p)
    refine one_div_le_one_div_of_le (pow_pos hn1 2) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ (n + 1)) hn1.le

private lemma tendsto_A_part (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    Tendsto
      (fun r : ℝ => ∑' n : ℕ, partialSum p (n + 1) *
        (((r ^ (n + 1) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) : ℝ) : ℂ)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∑' n : ℕ, partialSum p (n + 1) *
        (((1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)))) := by
  refine tendsto_tsum_of_dominated_convergence (boundA_summable p) ?_ ?_
  · intro n
    have hp_pow : Tendsto (fun r : ℝ => r ^ (n + 1)) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) ^ (n + 1))) :=
      (continuous_pow (n + 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [one_pow] at hp_pow
    have hmul := hp_pow.mul_const (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))
    rw [one_mul] at hmul
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hmul).const_mul _
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hdiff_nn : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.succ_pos n))
        (by exact_mod_cast Nat.le_succ (n + 1)))
    have hr_nn : 0 ≤ r ^ (n + 1) := pow_nonneg hr.1.le _
    have hr_le : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
    rw [abs_of_nonneg (mul_nonneg hr_nn hdiff_nn)]
    calc ‖partialSum p (n + 1)‖ * (r ^ (n + 1) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)))
        ≤ (p : ℝ) * (1 * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) :=
          mul_le_mul (norm_partialSum_le p hp4 (n + 1))
            (mul_le_mul_of_nonneg_right hr_le hdiff_nn) (mul_nonneg hr_nn hdiff_nn) (Nat.cast_nonneg p)
      _ = (p : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by ring

private lemma tendsto_B_part (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    Tendsto
      (fun r : ℝ => ∑' n : ℕ, partialSum p (n + 1) *
        ((((1 - r) * (r ^ (n + 1) / ((n + 2 : ℕ) : ℝ)) : ℝ) : ℂ)))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlog_tend : Tendsto (fun r : ℝ => (p : ℝ) * ((1 - r) * (-Real.log (1 - r))))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hsub : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun r : ℝ => 1 - r) := continuous_const.sub continuous_id
        have ht := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        simpa only [sub_self] using ht
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact sub_pos.mpr (Set.mem_Iio.mp hr)
    have h0 := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp hsub
    have h0' : Tendsto (fun r : ℝ => (p : ℝ) * (-(Real.log (1 - r) * (1 - r) ^ (1 : ℝ))))
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using (h0.neg.const_mul (p : ℝ))
    refine h0'.congr fun r => ?_
    rw [Real.rpow_one]
    ring
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlog_tend
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
  have hr0 : 0 < r := by linarith [hr.1]
  have hr_abs : |r| < 1 := by rw [abs_of_pos hr0]; exact hr.2
  have hlog_sum : HasSum (fun n : ℕ => r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - r)) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one hr_abs
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hsum_tail : Summable (fun n : ℕ => r ^ (n + 1) / ((n + 2 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_geometric_of_lt_one hr0.le hr.2)
    have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
    calc r ^ (n + 1) / ((n + 2 : ℕ) : ℝ) ≤ r ^ (n + 1) / 1 :=
          div_le_div_of_nonneg_left (pow_nonneg hr0.le _) zero_lt_one h1
      _ = r ^ (n + 1) := div_one _
      _ ≤ r ^ n := by rw [pow_succ]; nlinarith [pow_nonneg hr0.le n, hr.2]
  have htail_le : ∑' n : ℕ, r ^ (n + 1) / ((n + 2 : ℕ) : ℝ) ≤ -Real.log (1 - r) := by
    rw [← hlog_sum.tsum_eq]
    refine hsum_tail.tsum_le_tsum (fun n => ?_) hlog_sum.summable
    exact div_le_div_of_nonneg_left (pow_nonneg hr0.le _)
      (Nat.cast_pos.mpr (Nat.succ_pos n)) (by exact_mod_cast Nat.le_succ (n + 1))
  have hB_bound_sum : Summable (fun n : ℕ => (p : ℝ) * ((1 - r) * (r ^ (n + 1) / ((n + 2 : ℕ) : ℝ)))) :=
    (hsum_tail.mul_left (1 - r)).mul_left (p : ℝ)
  have hpt : ∀ n : ℕ,
      ‖partialSum p (n + 1) * ((((1 - r) * (r ^ (n + 1) / ((n + 2 : ℕ) : ℝ)) : ℝ) : ℂ))‖ ≤
        (p : ℝ) * ((1 - r) * (r ^ (n + 1) / ((n + 2 : ℕ) : ℝ))) := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnn : 0 ≤ (1 - r) * (r ^ (n + 1) / ((n + 2 : ℕ) : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hr.2.le) (div_nonneg (pow_nonneg hr0.le _) (Nat.cast_nonneg _))
    rw [abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (norm_partialSum_le p hp4 (n + 1)) hnn
  have hnorm_sum : Summable (fun n : ℕ =>
      ‖partialSum p (n + 1) * ((((1 - r) * (r ^ (n + 1) / ((n + 2 : ℕ) : ℝ)) : ℝ) : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hB_bound_sum
  have hnorm_le :
      ‖∑' n : ℕ, partialSum p (n + 1) * ((((1 - r) * (r ^ (n + 1) / ((n + 2 : ℕ) : ℝ)) : ℝ) : ℂ))‖ ≤
        ∑' n : ℕ, (p : ℝ) * ((1 - r) * (r ^ (n + 1) / ((n + 2 : ℕ) : ℝ))) :=
    le_trans (norm_tsum_le_tsum_norm hnorm_sum) (hnorm_sum.tsum_le_tsum hpt hB_bound_sum)
  refine le_trans hnorm_le ?_
  simp_rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left htail_le (sub_nonneg.mpr hr.2.le)) (Nat.cast_nonneg p)

private lemma tendsto_powerSeries_to_LFunction_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    Tendsto (fun r : ℝ => ∑' n : ℕ,
        quadChar p ((n + 1 : ℕ) : ZMod p) * (((r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)))
      (𝓝[<] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction (quadChar p) 1)) := by
  rw [LFunction_one_eq_abel_tsum p hp4]
  have hAB := (tendsto_A_part p hp4).add (tendsto_B_part p hp4)
  rw [add_zero] at hAB
  refine hAB.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have hsumA : Summable (fun n : ℕ => partialSum p (n + 1) *
      (((r ^ (n + 1) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) : ℝ) : ℂ))) := by
    refine Summable.of_norm_bounded (boundA_summable p) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hdiff_nn : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.succ_pos n))
        (by exact_mod_cast Nat.le_succ (n + 1)))
    have hr_nn : 0 ≤ r ^ (n + 1) := pow_nonneg hr.1.le _
    rw [abs_of_nonneg (mul_nonneg hr_nn hdiff_nn)]
    calc ‖partialSum p (n + 1)‖ * (r ^ (n + 1) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)))
        ≤ (p : ℝ) * (1 * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) :=
          mul_le_mul (norm_partialSum_le p hp4 (n + 1))
            (mul_le_mul_of_nonneg_right (pow_le_one₀ hr.1.le hr.2.le) hdiff_nn)
            (mul_nonneg hr_nn hdiff_nn) (Nat.cast_nonneg p)
      _ = (p : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by ring
  have hsumB : Summable (fun n : ℕ => partialSum p (n + 1) *
      ((((1 - r) * (r ^ (n + 1) / ((n + 2 : ℕ) : ℝ)) : ℝ) : ℂ))) := by
    have hgeom := summable_geometric_of_lt_one hr.1.le hr.2
    refine Summable.of_norm_bounded (hgeom.mul_left ((p : ℝ) * (1 - r))) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnn : 0 ≤ (1 - r) * (r ^ (n + 1) / ((n + 2 : ℕ) : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hr.2.le) (div_nonneg (pow_nonneg hr.1.le _) (Nat.cast_nonneg _))
    rw [abs_of_nonneg hnn]
    have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
    have hle1 : r ^ (n + 1) / ((n + 2 : ℕ) : ℝ) ≤ r ^ n := by
      calc r ^ (n + 1) / ((n + 2 : ℕ) : ℝ) ≤ r ^ (n + 1) / 1 :=
            div_le_div_of_nonneg_left (pow_nonneg hr.1.le _) zero_lt_one h1
        _ = r ^ (n + 1) := div_one _
        _ ≤ r ^ n := by rw [pow_succ]; nlinarith [pow_nonneg hr.1.le n, hr.2]
    calc ‖partialSum p (n + 1)‖ * ((1 - r) * (r ^ (n + 1) / ((n + 2 : ℕ) : ℝ)))
        ≤ (p : ℝ) * ((1 - r) * r ^ n) :=
          mul_le_mul (norm_partialSum_le p hp4 (n + 1))
            (mul_le_mul_of_nonneg_left hle1 (sub_nonneg.mpr hr.2.le)) hnn (Nat.cast_nonneg p)
      _ = (p : ℝ) * (1 - r) * r ^ n := by ring
  rw [← hsumA.tsum_add hsumB]
  have hsplit_eq : ∀ n : ℕ,
      partialSum p (n + 1) * (((r ^ (n + 1) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) : ℝ) : ℂ)) +
      partialSum p (n + 1) * ((((1 - r) * (r ^ (n + 1) / ((n + 2 : ℕ) : ℝ)) : ℝ) : ℂ)) =
      partialSum p (n + 1) *
        (((r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) - r ^ (n + 2) / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)) := by
    intro n
    rw [← mul_add, ← Complex.ofReal_add]
    congr 2
    rw [pow_succ]
    ring
  simp_rw [hsplit_eq]
  have hsum_lhs : Summable (fun n : ℕ =>
      quadChar p ((n + 1 : ℕ) : ZMod p) * (((r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))) := by
    have hgeom := summable_geometric_of_lt_one hr.1.le hr.2
    refine Summable.of_norm_bounded hgeom fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (pow_nonneg hr.1.le _) (Nat.cast_nonneg _))]
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    calc ‖quadChar p ((n + 1 : ℕ) : ZMod p)‖ * (r ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
        ≤ 1 * (r ^ (n + 1) / 1) :=
          mul_le_mul (quadChar_norm_le_one p _)
            (div_le_div_of_nonneg_left (pow_nonneg hr.1.le _) zero_lt_one h1)
            (div_nonneg (pow_nonneg hr.1.le _) (Nat.cast_nonneg _)) zero_le_one
      _ = r ^ (n + 1) := by ring
      _ ≤ r ^ n := by rw [pow_succ]; nlinarith [pow_nonneg hr.1.le n, hr.2]
  have ha_tend : Tendsto (fun k : ℕ => r ^ k / (k : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k : ℕ => r ^ k) (fun k => norm_nonneg _) (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hr.1.le _) (Nat.cast_nonneg _))]
    rcases k with _ | k
    · simp
    · exact div_le_self (pow_nonneg hr.1.le _) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  have hsum_rhs : Summable (fun n : ℕ => partialSum p (n + 1) *
      (((r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) - r ^ (n + 2) / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ))) :=
    (hsumA.add hsumB).congr hsplit_eq
  exact (abel_sum_tsum p hp4 (fun k : ℕ => r ^ k / (k : ℝ)) ha_tend hsum_lhs hsum_rhs).symm

private lemma quadChar_mul_gaussSum (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (n : ℕ) :
    quadChar p (n : ZMod p) * gaussSum (quadChar p) ZMod.stdAddChar =
      ∑ a ∈ Finset.Ico 1 p, quadChar p (a : ZMod p) * (ZMod.stdAddChar (a : ZMod p)) ^ n := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hrhs_zmod :
      ∑ a ∈ Finset.Ico 1 p, quadChar p (a : ZMod p) * (ZMod.stdAddChar (a : ZMod p)) ^ n =
        ∑ a : ZMod p, quadChar p a * ZMod.stdAddChar ((n : ZMod p) * a) := by
    have h0 : ∑ a : ZMod p, quadChar p a * ZMod.stdAddChar ((n : ZMod p) * a) =
        ∑ a : Fin p, quadChar p (a.val : ZMod p) * (ZMod.stdAddChar (a.val : ZMod p)) ^ n := by
      refine (Fintype.sum_equiv (finZModEquiv p) _ _ fun a => ?_).symm
      congr 1
      rw [stdAddChar_nat_eq_pow p a.val, ← pow_mul, mul_comm a.val n,
        ← stdAddChar_nat_eq_pow p (n * a.val)]
      simp [finZModEquiv, Nat.cast_mul]
    rw [h0, Fin.sum_univ_eq_sum_range (fun k => quadChar p (k : ZMod p) * (ZMod.stdAddChar (k : ZMod p)) ^ n)]
    have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; have := hp.pos; omega
    have h0mem : 0 ∉ Finset.Ico 1 p := by simp
    rw [hrange, Finset.sum_insert h0mem]
    simp [quadChar_zero]
  rw [hrhs_zmod]
  by_cases hn : (n : ZMod p) = 0
  · rw [hn, quadChar_zero, zero_mul]
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
    exact (MulChar.sum_eq_zero_of_ne_one (quadChar_ne_one p hp4)).symm
  · have hu : IsUnit (n : ZMod p) := IsUnit.mk0 _ hn
    rcases hu with ⟨u, hu_eq⟩
    rw [← hu_eq]
    have hshift := gaussSum_mulShift_eq (quadChar p) (ZMod.stdAddChar (N := p)) u
    have hinv : (quadChar p)⁻¹ (u : ZMod p) = quadChar p (u : ZMod p) := by
      rw [(quadChar_isQuadratic p).inv]
    rw [← hinv, ← hshift, gaussSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [AddChar.mulShift_apply, mul_comm]

private lemma arg_one_sub_stdAddChar (p : ℕ) [Fact p.Prime] {a : ℕ} (ha1 : 1 ≤ a) (hap : a < p) :
    (1 - ZMod.stdAddChar (a : ZMod p)) ∈ Complex.slitPlane ∧
      (-Complex.log (1 - ZMod.stdAddChar (a : ZMod p))).im =
        π / 2 - π * (a : ℝ) / (p : ℝ) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hap_r : (a : ℝ) < p := by exact_mod_cast hap
  have hθ_pos : 0 < π * (a : ℝ) / p := by positivity
  have hθ_lt : π * (a : ℝ) / p < π := by
    rw [mul_div_assoc, mul_lt_iff_lt_one_right Real.pi_pos, div_lt_one hp_pos]
    exact hap_r
  have hsin_pos : 0 < 2 * Real.sin (π * (a : ℝ) / p) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hstd : ZMod.stdAddChar (a : ZMod p) = Complex.exp (2 * π * I * (a : ℂ) / (p : ℂ)) := by
    have := ZMod.stdAddChar_coe (N := p) (a : ℤ)
    simpa using this
  have hfactor :
      1 - ZMod.stdAddChar (a : ZMod p) =
        ((2 * Real.sin (π * (a : ℝ) / p) : ℝ) : ℂ) *
          Complex.exp (((π * (a : ℝ) / p - π / 2 : ℝ) : ℂ) * I) := by
    rw [hstd]
    have hsin : ((Real.sin (π * (a : ℝ) / p) : ℝ) : ℂ) =
        (Complex.exp (I * (π * (a : ℂ) / (p : ℂ))) -
          Complex.exp (-I * (π * (a : ℂ) / (p : ℂ)))) / (2 * I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hcast : ((π * (a : ℝ) / p : ℝ) : ℂ) = π * (a : ℂ) / (p : ℂ) := by push_cast; rfl
      rw [hcast]
      have h1 : -(π * (a : ℂ) / (p : ℂ)) * I = -I * (π * (a : ℂ) / (p : ℂ)) := by ring
      have h2 : (π * (a : ℂ) / (p : ℂ)) * I = I * (π * (a : ℂ) / (p : ℂ)) := by ring
      rw [h1, h2]
      have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [h2I]
      ring_nf
      simp [Complex.I_sq]
    have hexp_half :
        Complex.exp (((π * (a : ℝ) / p - π / 2 : ℝ) : ℂ) * I) =
          (-I) * Complex.exp (I * (π * (a : ℂ) / (p : ℂ))) := by
      have hcast : (((π * (a : ℝ) / p - π / 2 : ℝ) : ℂ) * I) =
          I * (π * (a : ℂ) / (p : ℂ)) + (-(π : ℂ) / 2 * I) := by push_cast; ring
      rw [hcast, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I]
      ring
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, hsin, hexp_half]
    have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hring :
        2 * ((Complex.exp (I * (π * (a : ℂ) / (p : ℂ))) -
          Complex.exp (-I * (π * (a : ℂ) / (p : ℂ)))) / (2 * I)) *
          ((-I) * Complex.exp (I * (π * (a : ℂ) / (p : ℂ)))) =
        (Complex.exp (-I * (π * (a : ℂ) / (p : ℂ))) -
          Complex.exp (I * (π * (a : ℂ) / (p : ℂ)))) *
          Complex.exp (I * (π * (a : ℂ) / (p : ℂ))) := by
      field_simp [h2I]
      ring
    rw [hring, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : -I * (π * (a : ℂ) / (p : ℂ)) + I * (π * (a : ℂ) / (p : ℂ)) = 0 := by ring
    have h2 : I * (π * (a : ℂ) / (p : ℂ)) + I * (π * (a : ℂ) / (p : ℂ)) =
        2 * π * I * (a : ℂ) / (p : ℂ) := by ring
    rw [h0, h2, Complex.exp_zero]
  have hre_pos : 0 < (1 - ZMod.stdAddChar (a : ZMod p)).re := by
    rw [hfactor, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    refine mul_pos hsin_pos (Real.cos_pos_of_mem_Ioo ?_)
    constructor <;> linarith
  refine ⟨Or.inl hre_pos, ?_⟩
  rw [Complex.neg_im, Complex.log_im, hfactor, Complex.arg_real_mul _ hsin_pos,
    Complex.arg_exp_mul_I]
  have hmod : toIocMod Real.two_pi_pos (-π) (π * (a : ℝ) / p - π / 2) =
      π * (a : ℝ) / p - π / 2 := by
    refine toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨?_, ?_⟩ <;> linarith [Real.pi_pos]
  rw [hmod]
  ring

private lemma powerSeries_log_eq (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    gaussSum (quadChar p) ZMod.stdAddChar *
        (∑' n : ℕ, quadChar p ((n + 1 : ℕ) : ZMod p) *
          (((r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))) =
      ∑ a ∈ Finset.Ico 1 p, quadChar p (a : ZMod p) *
        (-Complex.log (1 - (r : ℂ) * ZMod.stdAddChar (a : ZMod p))) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  set g := gaussSum (quadChar p) ZMod.stdAddChar
  rw [← tsum_mul_left]
  have hterm : ∀ n : ℕ,
      g * (quadChar p ((n + 1 : ℕ) : ZMod p) * (((r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))) =
        ∑ a ∈ Finset.Ico 1 p, quadChar p (a : ZMod p) *
          (((r : ℂ) * ZMod.stdAddChar (a : ZMod p)) ^ (n + 1) / ((n : ℂ) + 1)) := by
    intro n
    rw [← mul_assoc, mul_comm g, quadChar_mul_gaussSum p hp4 (n + 1), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
      Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [hterm]
  have hnorm_lt : ∀ a : ℕ, ‖(r : ℂ) * ZMod.stdAddChar (a : ZMod p)‖ < 1 := by
    intro a
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
    exact hr1
  have hs_each : ∀ a ∈ Finset.Ico 1 p,
      Summable (fun n : ℕ => quadChar p (a : ZMod p) *
        (((r : ℂ) * ZMod.stdAddChar (a : ZMod p)) ^ (n + 1) / ((n : ℂ) + 1))) := by
    intro a _
    exact (Complex.hasSum_taylorSeries_neg_log' (hnorm_lt a)).summable.mul_left _
  rw [Summable.tsum_finsetSum hs_each]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_mul_left, (Complex.hasSum_taylorSeries_neg_log' (hnorm_lt a)).tsum_eq]

private lemma legendre_weighted_sum_neg (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∑ a ∈ Finset.Ico 1 p, (a : ℤ) * legendreSym p a < 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hL_pos := LFunction_quadChar_one_pos p hp4
  have hg_val := gaussSum_quadChar_eq_I_mul_sqrt p hp4
  set g := gaussSum (quadChar p) ZMod.stdAddChar
  have htend_lhs :
      Tendsto (fun r : ℝ => g * (∑' n : ℕ, quadChar p ((n + 1 : ℕ) : ZMod p) *
          (((r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))))
        (𝓝[<] (1 : ℝ)) (𝓝 (g * DirichletCharacter.LFunction (quadChar p) 1)) :=
    (tendsto_powerSeries_to_LFunction_one p hp4).const_mul g
  have htend_rhs :
      Tendsto (fun r : ℝ => ∑ a ∈ Finset.Ico 1 p, quadChar p (a : ZMod p) *
          (-Complex.log (1 - (r : ℂ) * ZMod.stdAddChar (a : ZMod p))))
        (𝓝[<] (1 : ℝ))
        (𝓝 (∑ a ∈ Finset.Ico 1 p, quadChar p (a : ZMod p) *
          (-Complex.log (1 - ZMod.stdAddChar (a : ZMod p))))) := by
    refine tendsto_finsetSum _ fun a ha => ?_
    simp only [Finset.mem_Ico] at ha
    have hslit := (arg_one_sub_stdAddChar p ha.1 ha.2).1
    have harg_tend : Tendsto (fun r : ℝ => 1 - (r : ℂ) * ZMod.stdAddChar (a : ZMod p))
        (𝓝[<] (1 : ℝ)) (𝓝 (1 - ZMod.stdAddChar (a : ZMod p))) := by
      have hc : Continuous (fun r : ℝ => 1 - (r : ℂ) * ZMod.stdAddChar (a : ZMod p)) :=
        continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
      have ht := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa only [Complex.ofReal_one, one_mul] using ht
    exact (((continuousAt_clog hslit).tendsto.comp harg_tend).neg).const_mul _
  have htend_lhs' :
      Tendsto (fun r : ℝ => g * (∑' n : ℕ, quadChar p ((n + 1 : ℕ) : ZMod p) *
          (((r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))))
        (𝓝[<] (1 : ℝ))
        (𝓝 (∑ a ∈ Finset.Ico 1 p, quadChar p (a : ZMod p) *
          (-Complex.log (1 - ZMod.stdAddChar (a : ZMod p))))) := by
    refine htend_rhs.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact (powerSeries_log_eq p hp4 hr.1 hr.2).symm
  have hmain_eq :
      g * DirichletCharacter.LFunction (quadChar p) 1 =
        ∑ a ∈ Finset.Ico 1 p, quadChar p (a : ZMod p) *
          (-Complex.log (1 - ZMod.stdAddChar (a : ZMod p))) :=
    tendsto_nhds_unique htend_lhs htend_lhs'
  have him_eq := congrArg Complex.im hmain_eq
  have hlhs_im : (g * DirichletCharacter.LFunction (quadChar p) 1).im =
      Real.sqrt p * (DirichletCharacter.LFunction (quadChar p) 1).re := by
    rw [show g = I * (Real.sqrt p : ℂ) from hg_val]
    simp [hL_pos.1]
  have hrhs_im :
      (∑ a ∈ Finset.Ico 1 p, quadChar p (a : ZMod p) *
          (-Complex.log (1 - ZMod.stdAddChar (a : ZMod p)))).im =
        -(π / (p : ℝ)) * ∑ a ∈ Finset.Ico 1 p, (a : ℝ) * (legendreSym p (a : ℤ) : ℝ) := by
    rw [Complex.im_sum]
    have hterm_im : ∀ a ∈ Finset.Ico 1 p,
        (quadChar p (a : ZMod p) * (-Complex.log (1 - ZMod.stdAddChar (a : ZMod p)))).im =
          (legendreSym p (a : ℤ) : ℝ) * (π / 2 - π * (a : ℝ) / (p : ℝ)) := by
      intro a ha
      simp only [Finset.mem_Ico] at ha
      rw [Complex.mul_im, quadChar_im_zero, zero_mul, add_zero, quadChar_apply_nat,
        (arg_one_sub_stdAddChar p ha.1 ha.2).2]
      simp
    rw [Finset.sum_congr rfl hterm_im]
    have hsum_chi : ∑ a ∈ Finset.Ico 1 p, (legendreSym p (a : ℤ) : ℝ) = 0 := by
      have h0 := MulChar.sum_eq_zero_of_ne_one (quadChar_ne_one p hp4)
      have h1 : ∑ a : ZMod p, quadChar p a =
          ∑ a ∈ Finset.Ico 1 p, ((legendreSym p (a : ℤ) : ℝ) : ℂ) := by
        have hfin : ∑ a : ZMod p, quadChar p a =
            ∑ a : Fin p, quadChar p (a.val : ZMod p) :=
          (Fintype.sum_equiv (finZModEquiv p) _ _ (fun _ => rfl)).symm
        rw [hfin, Fin.sum_univ_eq_sum_range (fun k => quadChar p (k : ZMod p))]
        have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          have := hp.pos; omega
        have h0mem : 0 ∉ Finset.Ico 1 p := by simp
        rw [hrange, Finset.sum_insert h0mem]
        simp only [Nat.cast_zero, quadChar_zero, zero_add]
        refine Finset.sum_congr rfl fun a _ => by rw [quadChar_apply_nat]; simp
      rw [h1, ← Complex.ofReal_sum] at h0
      exact Complex.ofReal_eq_zero.mp h0
    have hexpand :
        ∑ a ∈ Finset.Ico 1 p, (legendreSym p (a : ℤ) : ℝ) * (π / 2 - π * (a : ℝ) / (p : ℝ)) =
          (π / 2) * (∑ a ∈ Finset.Ico 1 p, (legendreSym p (a : ℤ) : ℝ)) -
            (π / (p : ℝ)) * ∑ a ∈ Finset.Ico 1 p, (a : ℝ) * (legendreSym p (a : ℤ) : ℝ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ => by ring
    rw [hexpand, hsum_chi, mul_zero, zero_sub, neg_mul]
  rw [hlhs_im, hrhs_im] at him_eq
  have hprod_pos : 0 < Real.sqrt p * (DirichletCharacter.LFunction (quadChar p) 1).re :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)) hL_pos.2
  have hpi_pos : 0 < π / (p : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr hp.pos)
  have hsum_real_neg : ∑ a ∈ Finset.Ico 1 p, (a : ℝ) * (legendreSym p (a : ℤ) : ℝ) < 0 := by
    nlinarith
  have hcast : ((∑ a ∈ Finset.Ico 1 p, (a : ℤ) * legendreSym p (a : ℤ) : ℤ) : ℝ) < 0 := by
    simpa [Int.cast_sum] using hsum_real_neg
  exact_mod_cast hcast

end OMA.P_mo_515251

theorem OMA.solution : type_of% @OMA.S_mo_515251.main := by
  intro p hp hp4
  have : Fact p.Prime := ⟨hp⟩
  have hid := OMA.P_mo_515251.floor_sum_identity p hp4
  have hneg := OMA.P_mo_515251.legendre_weighted_sum_neg p hp4
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  nlinarith
