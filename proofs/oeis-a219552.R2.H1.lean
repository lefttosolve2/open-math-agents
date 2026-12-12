import OMAReductions.R_oeis_a219552_R2

/-!
Proof of `OMA.R_oeis_a219552_R2.H1`: exact necessary and sufficient Diophantine
characterization of all positive two-step merge targets `z` with
`f (f x) = z = f (f (x + 1))`.
-/

namespace MergeStep

open OMA.S_oeis_a219552 (f)

private def rem (x : ℕ) : ℕ := x - Nat.sqrt x ^ 2

private theorem decomp (x : ℕ) : x = Nat.sqrt x ^ 2 + rem x := by
  unfold rem
  have h := Nat.sqrt_le x
  rw [← sq] at h
  omega

private theorem f_eq (x : ℕ) : f x = Nat.sqrt x * rem x := rfl

private theorem f_zero : f 0 = 0 := by
  unfold f
  simp

private theorem step_sq (a c : ℕ) (h : c ≤ 2 * a) :
    f (a ^ 2 + c) = a * c ∧ rem (a ^ 2 + c) = c := by
  have hr : Nat.sqrt (a ^ 2 + c) = a := by
    symm
    apply Nat.eq_sqrt'.mpr
    constructor
    · omega
    · rw [show (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 by ring]
      omega
  rw [f_eq]
  unfold rem
  rw [hr, Nat.add_sub_cancel_left]
  exact ⟨rfl, rfl⟩

private theorem rem_le_two_sqrt (y : ℕ) : rem y ≤ 2 * Nat.sqrt y := by
  have hd := decomp y
  have hlt := Nat.lt_succ_sqrt' y
  rw [Nat.succ_eq_add_one] at hlt
  have hsq : (Nat.sqrt y + 1) ^ 2 = Nat.sqrt y ^ 2 + 2 * Nat.sqrt y + 1 := by ring
  rw [hsq] at hlt
  omega

private def rootOf (u v g t : ℕ) : ℕ :=
  (v - u) * (g ^ 2 * (v + u) - t)

private def startOf (u v q g t : ℕ) : ℕ :=
  (rootOf u v g t) ^ 2 + q

private theorem t_lt_of_master {u v q g t : ℕ}
    (hu : 0 < u) (huv : u < v) (hq : 0 < q) (hg : 0 < g)
    (hmast : (q + 1) * v * t + g ^ 2 * (q + 1) * u ^ 2 = q * u * t + g ^ 2 * q * v ^ 2) :
    t < g ^ 2 * (v + u) := by
  have hmZ : ((q : ℤ) + 1) * v * t + (g : ℤ) ^ 2 * ((q : ℤ) + 1) * (u : ℤ) ^ 2 =
      (q : ℤ) * u * t + (g : ℤ) ^ 2 * q * (v : ℤ) ^ 2 := by
    exact_mod_cast hmast
  have hid : (((q : ℤ) + 1) * v - (q : ℤ) * u) * ((g : ℤ) ^ 2 * ((v : ℤ) + u) - t) =
      (g : ℤ) ^ 2 * ((u : ℤ) ^ 2 + (u : ℤ) * v + (v : ℤ) ^ 2) := by
    linear_combination -hmZ
  have huvZ : (u : ℤ) < v := by exact_mod_cast huv
  have huZ : (0 : ℤ) < u := by exact_mod_cast hu
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  have hA : (0 : ℤ) < ((q : ℤ) + 1) * v - (q : ℤ) * u := by nlinarith only [huvZ, hqZ]
  have hR : (0 : ℤ) < (g : ℤ) ^ 2 * ((u : ℤ) ^ 2 + (u : ℤ) * v + (v : ℤ) ^ 2) := by
    have : (0 : ℤ) < v := huZ.trans huvZ
    positivity
  have hdiff : (0 : ℤ) < (g : ℤ) ^ 2 * ((v : ℤ) + u) - t := by
    by_contra hle
    push Not at hle
    have : (((q : ℤ) + 1) * v - (q : ℤ) * u) * ((g : ℤ) ^ 2 * ((v : ℤ) + u) - t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hA) hle
    linarith
  have htZ : (t : ℤ) < (g : ℤ) ^ 2 * ((v : ℤ) + u) := by linarith
  exact_mod_cast htZ

private theorem merge_of_params {u v q g t : ℕ}
    (hu : 0 < u) (huv : u < v) (hq : 0 < q) (hg : 0 < g) (ht : 0 < t)
    (hmast : (q + 1) * v * t + g ^ 2 * (q + 1) * u ^ 2 = q * u * t + g ^ 2 * q * v ^ 2)
    (hbin : t * v ≤ 2 * g * u)
    (hout : q + 1 ≤ 2 * rootOf u v g t) :
    f (f (startOf u v q g t)) = g * t * u * v ∧
    f (f (startOf u v q g t + 1)) = g * t * u * v ∧
    0 < g * t * u * v := by
  have ht_lt : t < g ^ 2 * (v + u) := t_lt_of_master hu huv hq hg hmast
  set m := rootOf u v g t with hm_def
  have hmZ_eq : (m : ℤ) = ((v : ℤ) - u) * ((g : ℤ) ^ 2 * ((v : ℤ) + u) - t) := by
    rw [hm_def, rootOf]
    have h1 : u ≤ v := le_of_lt huv
    have h2 : t ≤ g ^ 2 * (v + u) := le_of_lt ht_lt
    zify [h1, h2]
  have hmZ_mast : ((q : ℤ) + 1) * v * t + (g : ℤ) ^ 2 * ((q : ℤ) + 1) * (u : ℤ) ^ 2 =
      (q : ℤ) * u * t + (g : ℤ) ^ 2 * q * (v : ℤ) ^ 2 := by
    exact_mod_cast hmast
  have hmqZ : (m : ℤ) * q = ((g : ℤ) * u) ^ 2 + (t : ℤ) * v := by
    rw [hmZ_eq]
    linear_combination -hmZ_mast
  have hmq : m * q = (g * u) ^ 2 + t * v := by exact_mod_cast hmqZ
  have hmq1Z : (m : ℤ) * ((q : ℤ) + 1) = ((g : ℤ) * v) ^ 2 + (t : ℤ) * u := by
    calc (m : ℤ) * ((q : ℤ) + 1) = (m : ℤ) * q + m := by ring
      _ = ((g : ℤ) * u) ^ 2 + (t : ℤ) * v + ((v : ℤ) - u) * ((g : ℤ) ^ 2 * ((v : ℤ) + u) - t) := by
        rw [hmqZ, hmZ_eq]
      _ = ((g : ℤ) * v) ^ 2 + (t : ℤ) * u := by ring
  have hmq1 : m * (q + 1) = (g * v) ^ 2 + t * u := by exact_mod_cast hmq1Z
  have hf1 : f (startOf u v q g t) = m * q := (step_sq m q (by omega)).1
  have hstart1 : startOf u v q g t + 1 = m ^ 2 + (q + 1) := by
    unfold startOf
    rw [← hm_def]
    omega
  have hf2 : f (startOf u v q g t + 1) = m * (q + 1) := by
    rw [hstart1]
    exact (step_sq m (q + 1) hout).1
  have hbin1 : t * v ≤ 2 * (g * u) := by linarith
  have hbin2 : t * u ≤ 2 * (g * v) := by
    have htu : t * u ≤ t * v := Nat.mul_le_mul_left t (le_of_lt huv)
    have hguv : 2 * (g * u) ≤ 2 * (g * v) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left g (le_of_lt huv))
    exact htu.trans (hbin1.trans hguv)
  have hff1 : f (m * q) = g * t * u * v := by
    rw [hmq, (step_sq (g * u) (t * v) hbin1).1]
    ring
  have hff2 : f (m * (q + 1)) = g * t * u * v := by
    rw [hmq1, (step_sq (g * v) (t * u) hbin2).1]
    ring
  have hv_pos : 0 < v := hu.trans huv
  have hzpos : 0 < g * t * u * v := by positivity
  exact ⟨by rw [hf1, hff1], by rw [hf2, hff2], hzpos⟩

private theorem params_of_merge {x : ℕ} (hpos : 0 < f (f x)) (hmerge : f (f (x + 1)) = f (f x)) :
    ∃ u v q g t : ℕ,
      Nat.Coprime u v ∧ 0 < u ∧ u < v ∧ 0 < q ∧ 0 < g ∧ 0 < t ∧
      (q + 1) * v * t + g ^ 2 * (q + 1) * u ^ 2 = q * u * t + g ^ 2 * q * v ^ 2 ∧
      t * v ≤ 2 * g * u ∧
      q + 1 ≤ 2 * rootOf u v g t ∧
      f (f x) = g * t * u * v := by
  have hfx : 0 < f x := by
    rcases Nat.eq_zero_or_pos (f x) with h0 | h0
    · rw [h0, f_zero] at hpos; omega
    · exact h0
  have hdx := decomp x
  have hlt := Nat.lt_succ_sqrt' x
  rw [f_eq] at hfx
  have hm_pos : 0 < Nat.sqrt x := Nat.pos_of_ne_zero (by intro h0; rw [h0] at hfx; simp at hfx)
  have hq_pos : 0 < rem x := Nat.pos_of_ne_zero (by intro h0; rw [h0] at hfx; simp at hfx)
  have hroot : rem x < 2 * Nat.sqrt x := by
    by_contra hbig
    push Not at hbig
    have hsq : x + 1 = (Nat.sqrt x + 1) ^ 2 := by
      rw [Nat.succ_eq_add_one] at hlt
      have hexp : (Nat.sqrt x + 1) ^ 2 = Nat.sqrt x ^ 2 + 2 * Nat.sqrt x + 1 := by ring
      omega
    have hf0 : f (x + 1) = 0 := by
      rw [f_eq, hsq]
      have hrem0 := (step_sq (Nat.sqrt x + 1) 0 (by omega)).2
      simp only [add_zero] at hrem0
      rw [hrem0, mul_zero]
    rw [hf0, f_zero] at hmerge
    omega
  have hx1 : x + 1 = Nat.sqrt x ^ 2 + (rem x + 1) := by omega
  obtain ⟨hfx1, _⟩ := step_sq (Nat.sqrt x) (rem x + 1) (by omega)
  rw [← hx1] at hfx1
  set m := Nat.sqrt x
  set q := rem x
  set k1 := Nat.sqrt (f x)
  set r1 := rem (f x)
  set k2 := Nat.sqrt (f (x + 1))
  set r2 := rem (f (x + 1))
  have hy1_eq : m * q = k1 ^ 2 + r1 := by
    rw [← f_eq x]
    exact decomp (f x)
  have hy2_eq : m * (q + 1) = k2 ^ 2 + r2 := by
    rw [← hfx1]
    exact decomp (f (x + 1))
  have hr1_le : r1 ≤ 2 * k1 := rem_le_two_sqrt (f x)
  have hr2_le : r2 ≤ 2 * k2 := rem_le_two_sqrt (f (x + 1))
  have hz1_eq : f (f x) = k1 * r1 := f_eq (f x)
  have hz2_eq : f (f x) = k2 * r2 := by
    rw [← hmerge]
    exact f_eq (f (x + 1))
  have hk1_pos : 0 < k1 := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hz1_eq; omega)
  have hr1_pos : 0 < r1 := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hz1_eq; omega)
  have hk2_pos : 0 < k2 := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hz2_eq; omega)
  have hr2_pos : 0 < r2 := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hz2_eq; omega)
  have hk_lt : k1 < k2 := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have hr_eq : r1 = r2 := by
        rw [← heq] at hz1_eq
        exact Nat.eq_of_mul_eq_mul_left hk2_pos (hz1_eq.symm.trans hz2_eq)
      rw [← heq, hr_eq] at hy1_eq
      nlinarith only [hy1_eq, hy2_eq, hm_pos]
    · have hsq : (k2 + 1) ^ 2 ≤ k1 ^ 2 := Nat.pow_le_pow_left hgt 2
      nlinarith only [hy1_eq, hy2_eq, hr2_le, hsq, hm_pos]
  set g := Nat.gcd k1 k2 with hg_def
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left k1 k2
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right k1 k2
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (by
    intro h0; rw [← hg_def, h0, zero_mul] at hu; omega)
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (by
    intro h0; rw [h0, mul_zero] at hu; omega)
  have huv : u < v := by
    by_contra hvu
    push Not at hvu
    have : g * v ≤ g * u := Nat.mul_le_mul_left g hvu
    rw [← hg_def] at hu hv
    omega
  have hcop : Nat.Coprime u v := by
    rw [Nat.Coprime]
    set d := Nat.gcd u v with hd_def
    have hd1 : g * d ∣ k1 := by
      rw [hu, ← hg_def]; exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_left u v)
    have hd2 : g * d ∣ k2 := by
      rw [hv, ← hg_def]; exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_right u v)
    have hdg : g * d ∣ g := by rw [hg_def]; exact Nat.dvd_gcd hd1 hd2
    have hle : g * d ≤ g := Nat.le_of_dvd hg_pos hdg
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (by
      intro h0
      obtain ⟨w, hw⟩ := Nat.gcd_dvd_left u v
      rw [← hd_def, h0, zero_mul] at hw
      omega)
    nlinarith only [hle, hg_pos, hd_pos]
  rw [← hg_def] at hu hv
  have hur_eq : u * r1 = v * r2 := by
    have hmul : g * (u * r1) = g * (v * r2) := by
      calc g * (u * r1) = (g * u) * r1 := by ring
        _ = k1 * r1 := by rw [← hu]
        _ = k2 * r2 := hz1_eq.symm.trans hz2_eq
        _ = (g * v) * r2 := by rw [hv]
        _ = g * (v * r2) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hv_dvd : v ∣ r1 :=
    (hcop.symm).dvd_of_dvd_mul_left ⟨r2, hur_eq⟩
  obtain ⟨t, ht1⟩ := hv_dvd
  have ht1' : r1 = t * v := by rw [ht1]; ring
  have ht_pos : 0 < t := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at ht1'; omega)
  have ht2' : r2 = t * u := by
    have : v * r2 = v * (t * u) := by rw [← hur_eq, ht1']; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < v) this
  have hy1' : m * q = (g * u) ^ 2 + t * v := by rw [hy1_eq, hu, ht1']
  have hy2' : m * (q + 1) = (g * v) ^ 2 + t * u := by rw [hy2_eq, hv, ht2']
  have hy1Z : (m : ℤ) * q = ((g : ℤ) * u) ^ 2 + (t : ℤ) * v := by exact_mod_cast hy1'
  have hy2Z : (m : ℤ) * ((q : ℤ) + 1) = ((g : ℤ) * v) ^ 2 + (t : ℤ) * u := by exact_mod_cast hy2'
  have hmastZ : ((q : ℤ) + 1) * v * t + (g : ℤ) ^ 2 * ((q : ℤ) + 1) * (u : ℤ) ^ 2 =
      (q : ℤ) * u * t + (g : ℤ) ^ 2 * q * (v : ℤ) ^ 2 := by
    linear_combination -((q : ℤ) + 1) * hy1Z + (q : ℤ) * hy2Z
  have hmast : (q + 1) * v * t + g ^ 2 * (q + 1) * u ^ 2 = q * u * t + g ^ 2 * q * v ^ 2 := by
    exact_mod_cast hmastZ
  have hmZ_diff : (m : ℤ) = ((v : ℤ) - u) * ((g : ℤ) ^ 2 * ((v : ℤ) + u) - t) := by
    linear_combination hy2Z - hy1Z
  have ht_lt : t < g ^ 2 * (v + u) := t_lt_of_master hu_pos huv hq_pos hg_pos hmast
  have hm_root : m = rootOf u v g t := by
    have h1 : u ≤ v := le_of_lt huv
    have h2 : t ≤ g ^ 2 * (v + u) := le_of_lt ht_lt
    have hrZ : (rootOf u v g t : ℤ) = ((v : ℤ) - u) * ((g : ℤ) ^ 2 * ((v : ℤ) + u) - t) := by
      unfold rootOf; zify [h1, h2]
    exact_mod_cast hmZ_diff.trans hrZ.symm
  have hbin : t * v ≤ 2 * g * u := by
    rw [ht1', hu] at hr1_le; linarith
  have hout : q + 1 ≤ 2 * rootOf u v g t := by
    rw [← hm_root]; omega
  refine ⟨u, v, q, g, t, hcop, hu_pos, huv, hq_pos, hg_pos, ht_pos, hmast, hbin, hout, ?_⟩
  rw [hz1_eq, hu, ht1']
  ring

theorem h1_proof : OMA.R_oeis_a219552_R2.H1 := by
  intro z
  constructor
  · rintro ⟨hz, x, hx1, hx2⟩
    obtain ⟨u, v, q, g, t, hcop, hu, huv, hq, hg, ht, hmast, hbin, hout, hzx⟩ :=
      params_of_merge (hx1.symm ▸ hz) (hx2.trans hx1.symm)
    exact ⟨u, v, q, g, t, hcop, hu, huv, hq, hg, ht, hmast, hbin, hout, hx1.symm.trans hzx⟩
  · rintro ⟨u, v, q, g, t, _, hu, huv, hq, hg, ht, hmast, hbin, hout, rfl⟩
    obtain ⟨h1, h2, hpos⟩ := merge_of_params hu huv hq hg ht hmast hbin hout
    exact ⟨hpos, startOf u v q g t, h1, h2⟩

end MergeStep

theorem OMA.solution : OMA.R_oeis_a219552_R2.H1 :=
  MergeStep.h1_proof
