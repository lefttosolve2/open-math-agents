import OMAStatements.S_mo_266630

open Filter OMA.S_mo_266630
open scoped Topology

private def pellPoint : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := pellPoint n
    (3 * p.1 + 4 * p.2, 2 * p.1 + 3 * p.2)

private lemma pell_forms (n : ℕ) :
    minusForm 2 (pellPoint n) = (3 - 2 * Real.sqrt 2)^n ∧
    plusForm 2 (pellPoint n) = (3 + 2 * Real.sqrt 2)^n := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  induction n with
  | zero => norm_num [minusForm, plusForm, pellPoint]
  | succ n ih =>
    have hm : minusForm 2 (pellPoint (n+1)) =
        minusForm 2 (pellPoint n) * (3 - 2 * Real.sqrt 2) := by
      simp only [minusForm, pellPoint, Nat.cast_ofNat, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      linear_combination -2 * ((pellPoint n).2 : ℝ) * hs
    have hp : plusForm 2 (pellPoint (n+1)) =
        plusForm 2 (pellPoint n) * (3 + 2 * Real.sqrt 2) := by
      simp only [plusForm, pellPoint, Nat.cast_ofNat, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      linear_combination -2 * ((pellPoint n).2 : ℝ) * hs
    rw [pow_succ, pow_succ, hm, hp, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_266630.main := by
  constructor
  · intro d B T p q hd hB hT hp hq hpq
    let a : ℤ := p.1 - q.1
    let b : ℤ := p.2 - q.2
    let s := Real.sqrt (d : ℝ)
    have hs : s^2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
    have hir : Irrational s := irrational_sqrt_natCast_iff.mpr hd
    let u : ℝ := a - s*b
    let v : ℝ := a + s*b
    have hab : ¬ (a = 0 ∧ b = 0) := by
      rintro ⟨ha, hb⟩
      exact hpq (Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb))
    have hmul : u*v = ((a^2 - (d : ℤ)*b^2 : ℤ) : ℝ) := by
      push_cast
      dsimp [u, v]
      linear_combination -(b : ℝ)^2 * hs
    have hu0 : u ≠ 0 := by
      intro h
      have h' : (a : ℝ) = s*b := sub_eq_zero.mp h
      by_cases hb : b = 0
      · simp [hb] at h'
        exact hab ⟨h', hb⟩
      · exact hir.ne_rational a b ((eq_div_iff (by exact_mod_cast hb)).mpr h'.symm)
    have hv0 : v ≠ 0 := by
      intro h
      have h' : -(a : ℝ) = s*b := by dsimp [v] at h; linarith
      by_cases hb : b = 0
      · simp [hb] at h'
        exact hab ⟨h', hb⟩
      · apply hir.ne_rational (-a) b
        push_cast
        exact (eq_div_iff (by exact_mod_cast hb)).mpr h'.symm
    have hn : (1 : ℝ) ≤ |u*v| := by
      rw [hmul]
      have hn' : a^2 - (d:ℤ)*b^2 ≠ 0 := by
        intro hz
        exact mul_ne_zero hu0 hv0 (by simp [hmul, hz])
      have hpos : (0:ℤ) < |a^2 - (d:ℤ)*b^2| := abs_pos.mpr hn'
      exact_mod_cast (show (1:ℤ) ≤ |a^2 - (d:ℤ)*b^2| by omega)
    have hu : |u| < 2 * Real.sqrt B / T := by
      have he : u = minusForm d p - minusForm d q := by
        dsimp [u, a, b, s, minusForm]; push_cast; ring
      rw [he]
      have hl := abs_sub_le (minusForm d p) 0 (minusForm d q)
      simp only [sub_zero, zero_sub, abs_neg] at hl
      rw [show 2 * Real.sqrt B / T = Real.sqrt B / T + Real.sqrt B / T by ring]
      exact hl.trans_lt (add_lt_add hp.2.1 hq.2.1)
    let M := max |(p.1 : ℝ) - q.1| |(p.2 : ℝ) - q.2|
    have hv : |v| ≤ (1 + s)*M := by
      dsimp [v]
      push_cast [a, b]
      calc
        _ ≤ |(p.1 : ℝ) - q.1| + |s*((p.2 : ℝ) - q.2)| := abs_add_le ..
        _ ≤ M + s*M := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _))
        _ = _ := by ring
    have hstep := mul_lt_mul_of_pos_right hu (abs_pos.mpr hv0)
    rw [abs_mul] at hn
    have hB' : 0 < Real.sqrt B := Real.sqrt_pos.mpr (by linarith)
    have hT' : 0 < T := by linarith
    have hbound : T < (2 * Real.sqrt B) * ((1+s)*M) := by
      have h := (hn.trans_lt hstep).trans_le
        (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * Real.sqrt B / T))
      have h' := (lt_div_iff₀ hT').mp (by rwa [div_mul_eq_mul_div] at h)
      simpa using h'
    apply (div_lt_iff₀ (by positivity)).mpr
    change T < M * (2 * Real.sqrt B * (1+s))
    convert hbound using 1
    ring
  · intro ε he
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hslo := Real.one_lt_sqrt_two
    have hshi : Real.sqrt 2 < 3/2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    let a : ℝ := 3 - 2 * Real.sqrt 2
    let b : ℝ := 3 + 2 * Real.sqrt 2
    have ha : 0 < a := by dsimp [a]; linarith
    have ha' : a < 1 := by dsimp [a]; linarith
    have hb : 1 < b := by dsimp [b]; linarith
    have hab : a*b = 1 := by dsimp [a,b]; linear_combination -4*hs
    have hsmall : ∀ᶠ n : ℕ in atTop, a^n < min (2/3 : ℝ) (ε/2) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').eventually_lt_const (lt_min (by norm_num) (by positivity))
    have hbig : ∀ᶠ n : ℕ in atTop, 6 < b^n :=
      (tendsto_pow_atTop_atTop_of_one_lt hb).eventually_gt_atTop 6
    obtain ⟨n, ⟨hn₀, hn₁⟩, hm₀, hm₁⟩ :=
      ((hsmall.and hbig).and ((tendsto_add_atTop_nat 1).eventually (hsmall.and hbig))).exists
    have hadm (k : ℕ) (hk₀ : a^k < min (2/3 : ℝ) (ε/2)) (hk₁ : 6 < b^k) :
        admissible 2 4 3 (pellPoint k) := by
      obtain ⟨hf, hg⟩ := pell_forms k
      have hnorm : ((pellPoint k).1 : ℝ)^2 - (2:ℝ)*((pellPoint k).2 : ℝ)^2 = 1 := calc
        _ = minusForm 2 (pellPoint k) * plusForm 2 (pellPoint k) := by
          simp only [minusForm, plusForm, Nat.cast_ofNat]
          linear_combination ((pellPoint k).2 : ℝ)^2 * hs
        _ = 1 := by rw [hf, hg, ← mul_pow, hab, one_pow]
      refine ⟨?_, ?_, ?_⟩
      · norm_num [hnorm]
      · rw [hf, abs_of_nonneg (pow_nonneg ha.le _), show Real.sqrt 4 = 2 by norm_num]
        exact hk₀.trans_le (min_le_left _ _)
      · rw [hg, abs_of_nonneg (pow_nonneg (by linarith) _), show Real.sqrt 4 = 2 by norm_num]
        norm_num
        exact hk₁
    refine ⟨pellPoint n, pellPoint (n+1), ?_, hadm n hn₀ hn₁, hadm (n+1) hm₀ hm₁, ?_⟩
    · intro h
      have hh := congrArg (plusForm 2) h
      rw [(pell_forms n).2, (pell_forms (n+1)).2, pow_succ] at hh
      exact (ne_of_lt (lt_mul_of_one_lt_right (pow_pos (by linarith) _) hb)) hh
    · rw [(pell_forms n).1, (pell_forms (n+1)).1]
      have hm := hm₀.trans_le (min_le_right _ _)
      have hn := hn₀.trans_le (min_le_right _ _)
      exact abs_lt.mpr ⟨by linarith [pow_pos ha n], by linarith [pow_pos ha (n+1)]⟩
