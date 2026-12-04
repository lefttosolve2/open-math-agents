import OMAStatements.S_mo_175836

open Finset

private theorem rationalGap (u v : ℚ) (K : ℕ) (hK : 0 < K)
    (hu : u.den ≤ K) (hv : v.den ≤ K) (hne : u ≠ v) :
    1 / (K : ℚ)^2 ≤ |u - v| := by
  let w := u - v
  have hw : w ≠ 0 := sub_ne_zero.mpr hne
  have hwn : w.num ≠ 0 := by
    intro h
    apply hw
    rw [← Rat.num_div_den w, h]
    simp
  have ha : (1 : ℤ) ≤ |w.num| := by
    have := abs_pos.mpr hwn
    omega
  have hden : w.den ≤ K^2 := by
    rw [pow_two]
    exact (Nat.le_of_dvd (by positivity) (Rat.sub_den_dvd u v)).trans (Nat.mul_le_mul hu hv)
  have hp : 0 < (w.den : ℚ) := by exact_mod_cast w.pos
  have hq : 0 < (K : ℚ)^2 := by positivity
  change _ ≤ |w|
  rw [← Rat.num_div_den w, abs_div, abs_of_pos hp]
  apply (div_le_div_iff₀ hq hp).mpr
  have ha' : (1 : ℚ) ≤ |(w.num : ℚ)| := by exact_mod_cast ha
  have hd' : (w.den : ℚ) ≤ (K : ℚ)^2 := by exact_mod_cast hden
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_175836.main := by
  intro n q K m x hq hm _ ⟨M, hM, hMK, hd⟩ a ha
  let Q : ℚ := (q : ℚ)^m
  let b : Fin n → ℚ := fun i => (a i : ℚ) / Q
  have hp : 0 < Q := by dsimp [Q]; positivity
  have hK : 0 < K := hM.trans_le hMK
  have hm' : 2 * (K : ℚ)^2 < Q := by dsimp [Q]; exact_mod_cast hm
  have hx (i : Fin n) : b i ≤ x i ∧ x i < b i + 1 / Q := by
    have h1 := Int.floor_le (Q * x i)
    have h2 := Int.lt_floor_add_one (Q * x i)
    rw [← ha i] at h1 h2
    constructor
    · exact (div_le_iff₀ hp).mpr (by rwa [mul_comm])
    · change x i < (a i : ℚ) / Q + 1 / Q
      rw [← add_div, lt_div_iff₀ hp, mul_comm]
      exact h2
  have hden (i : Fin n) : (x i).den ≤ K := (Nat.le_of_dvd hM (hd i)).trans hMK
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · have ha' : |b i - x i| < 1 / Q := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hx i).1)]
      linarith [(hx i).2]
    have hsmall : (1 : ℚ) / Q ≤ 1 / (2 * ((x i).den : ℚ)^2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : ((x i).den : ℚ) ≤ K := by exact_mod_cast hden i
      nlinarith [sq_nonneg ((K : ℚ) - (x i).den)]
    have hreal : |(b i : ℝ) - (x i : ℝ)| < 1 / (2 * ((x i).den : ℝ)^2) := by
      have hcast := (Rat.cast_lt (K := ℝ)).mpr (ha'.trans_le hsmall)
      simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
        Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] using hcast
    obtain ⟨j, hj⟩ := Real.exists_rat_eq_convergent hreal
    exact ⟨j, hj.symm⟩
  · intro r hr hb₁ hb₂
    by_contra! hne
    have hgap := rationalGap r (x i) K hK hr (hden i) hne
    have hclose : |r - x i| < 1 / Q := by
      rw [abs_lt]
      constructor <;> linarith [(hx i).1, (hx i).2]
    have hsmall : (1 : ℚ) / Q ≤ 1 / (K : ℚ)^2 := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    exact (hclose.trans_le hsmall).not_ge hgap
  · let N := univ.lcm (fun i : Fin n => (x i).den)
    have hdiv : N ∣ M := lcm_dvd (fun i _ => hd i)
    have hNp : 0 < N := Nat.pos_of_ne_zero (fun hn => hM.ne' (by simpa [hn] using hdiv))
    exact ⟨hNp, (Nat.le_of_dvd hM hdiv).trans hMK,
      fun i => dvd_lcm (mem_univ i), fun T hT => lcm_dvd (fun i _ => hT i)⟩
