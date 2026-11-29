import OMAStatements.S_mo_157383

open Finset

private lemma falling_succ (x : ℂ) (n : ℕ) :
    OMA.S_mo_157383.falling x (n + 1) = OMA.S_mo_157383.falling x n * (x - (n : ℂ)) := by
  simp [OMA.S_mo_157383.falling, Finset.prod_range_succ]

private lemma coeff_eq (x : ℂ) (hx : ∀ k : ℕ, x ≠ (k : ℂ)) (n k : ℕ) (hk : k ≤ n) :
    ∑ m ∈ Icc k n,
        OMA.S_mo_157383.falling x m / (m.factorial : ℂ) * (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k) =
      OMA.S_mo_157383.falling x (n + 1) / (n.factorial : ℂ) *
        (n.choose k : ℂ) * (-1 : ℂ) ^ (n - k) / (x - (k : ℂ)) := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Icc_self, sum_singleton, Nat.choose_self, Nat.cast_one, Nat.factorial_zero,
      Nat.sub_self, pow_zero, mul_one, OMA.S_mo_157383.falling, range_zero, prod_empty,
      zero_add, prod_range_one, Nat.cast_zero, div_one]
    have hx0 : x - 0 ≠ 0 := by simpa using hx 0
    field_simp
  | succ n ih =>
    by_cases hkn : k = n + 1
    · subst hkn
      simp only [Icc_self, sum_singleton, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
        mul_one, falling_succ]
      have hxne : x - ((n + 1 : ℕ) : ℂ) ≠ 0 := sub_ne_zero.mpr (hx (n + 1))
      have hfac : ((n + 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
      field_simp
    · have hle : k ≤ n := by omega
      have hsplit : Icc k (n + 1) = insert (n + 1) (Icc k n) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      have hnot : n + 1 ∉ Icc k n := by simp
      rw [hsplit, sum_insert hnot, ih hle]
      have hch : (n.choose k : ℂ) * ((n + 1 : ℕ) : ℂ) =
          ((n + 1).choose k : ℂ) * ((n + 1 - k : ℕ) : ℂ) := by
        exact_mod_cast (Nat.choose_mul_succ_eq n k)
      have hfac_n1 : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hxk : x - (k : ℂ) ≠ 0 := sub_ne_zero.mpr (hx k)
      have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hp1 : (-1 : ℂ) ^ (n + 1 - k) = -((-1 : ℂ) ^ (n - k)) := by
        rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
        ring
      have hfalling1 : OMA.S_mo_157383.falling x (n + 2) =
          OMA.S_mo_157383.falling x (n + 1) * (x - ((n + 1 : ℕ) : ℂ)) :=
        falling_succ x (n + 1)
      have hsubk : ((n + 1 - k : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) - (k : ℂ) := by
        have : k ≤ n + 1 := by omega
        rw [Nat.cast_sub this]
      rw [hfalling1, hfac_n1, hp1]
      field_simp
      rw [mul_comm ((n + 1 : ℕ) : ℂ) (n.choose k : ℂ), hch, hsubk]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_157383.main := by
  intro f x hx n
  have h1 : ∀ g : ℕ → ℂ, OMA.S_mo_157383.newton x g n = OMA.S_mo_157383.rationalSum x g n := by
    intro g
    unfold OMA.S_mo_157383.newton OMA.S_mo_157383.rationalSum
    have hswap :
        ∑ m ∈ range (n + 1), OMA.S_mo_157383.falling x m / (m.factorial : ℂ) *
            ∑ k ∈ range (m + 1), (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k) * g k =
          ∑ k ∈ range (n + 1), g k *
            ∑ m ∈ Icc k n, OMA.S_mo_157383.falling x m / (m.factorial : ℂ) *
              (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k) := by
      calc
        ∑ m ∈ range (n + 1), OMA.S_mo_157383.falling x m / (m.factorial : ℂ) *
            ∑ k ∈ range (m + 1), (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k) * g k
          = ∑ m ∈ range (n + 1), ∑ k ∈ range (n + 1),
              if k ≤ m then OMA.S_mo_157383.falling x m / (m.factorial : ℂ) *
                (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k) * g k else 0 := by
            refine sum_congr rfl fun m hm => ?_
            rw [mul_sum, ← sum_filter]
            have hfm : (range (n + 1)).filter (· ≤ m) = range (m + 1) := by
              have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
              ext k; simp only [mem_filter, mem_range]; omega
            rw [hfm]
            refine sum_congr rfl fun k _ => ?_
            ring
        _ = ∑ k ∈ range (n + 1), ∑ m ∈ range (n + 1),
              if k ≤ m then OMA.S_mo_157383.falling x m / (m.factorial : ℂ) *
                (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k) * g k else 0 := sum_comm
        _ = ∑ k ∈ range (n + 1), g k *
              ∑ m ∈ Icc k n, OMA.S_mo_157383.falling x m / (m.factorial : ℂ) *
                (m.choose k : ℂ) * (-1 : ℂ) ^ (m - k) := by
            refine sum_congr rfl fun k _ => ?_
            rw [← sum_filter, mul_sum]
            have hfk : (range (n + 1)).filter (k ≤ ·) = Icc k n := by
              ext m; simp only [mem_filter, mem_range, mem_Icc]; omega
            rw [hfk]
            refine sum_congr rfl fun m _ => ?_
            ring
    rw [hswap, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [coeff_eq x hx n k hkn, falling_succ]
    ring
  refine ⟨h1 f, ?_⟩
  have h1_const : OMA.S_mo_157383.rationalSum x (fun _ => 1) n = 1 := by
    rw [← h1 (fun _ => 1)]
    unfold OMA.S_mo_157383.newton
    rw [sum_range_succ']
    have hzero : ∀ m ∈ range n,
        OMA.S_mo_157383.falling x (m + 1) / ((m + 1).factorial : ℂ) *
          ∑ k ∈ range (m + 2), ((m + 1).choose k : ℂ) * (-1 : ℂ) ^ (m + 1 - k) * 1 = 0 := by
      intro m _
      have halt : ∑ k ∈ range (m + 2), ((m + 1).choose k : ℂ) * (-1 : ℂ) ^ (m + 1 - k) * 1 = 0 := by
        have ha := add_pow (1 : ℂ) (-1 : ℂ) (m + 1)
        simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero m), one_pow, one_mul] at ha
        trans ∑ k ∈ range (m + 2), (-1 : ℂ) ^ (m + 1 - k) * ((m + 1).choose k : ℂ)
        · refine sum_congr rfl fun k _ => by ring
        · exact ha.symm
      rw [halt, mul_zero]
    rw [sum_eq_zero hzero, zero_add]
    simp [OMA.S_mo_157383.falling]
  unfold OMA.S_mo_157383.barycentric
  have hscale : ∀ g : ℕ → ℂ,
      (OMA.S_mo_157383.falling x (n + 1) * (-1 : ℂ) ^ n) *
        (∑ k ∈ range (n + 1), OMA.S_mo_157383.baryWeight x n k * g k) =
      OMA.S_mo_157383.rationalSum x g n := by
    intro g
    unfold OMA.S_mo_157383.rationalSum OMA.S_mo_157383.baryWeight
    rw [mul_sum, mul_sum, falling_succ]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hxk : x - (k : ℂ) ≠ 0 := sub_ne_zero.mpr (hx k)
    have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfnk : ((n - k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
        (n.factorial : ℂ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn)
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (n - k) := by
      rw [← pow_add]
      have hparity : (-1 : ℂ) ^ (n + k) = (-1 : ℂ) ^ (n - k) * ((-1 : ℂ) ^ 2) ^ k := by
        rw [← pow_mul, ← pow_add, show n - k + 2 * k = n + k by omega]
      rw [hparity]
      norm_num
    field_simp
    calc
      OMA.S_mo_157383.falling x n * (x - (n : ℂ)) * (-1 : ℂ) ^ n * (-1 : ℂ) ^ k * g k *
          (n.factorial : ℂ)
        = OMA.S_mo_157383.falling x n * (x - (n : ℂ)) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ k) * g k *
            (n.factorial : ℂ) := by ring
      _ = OMA.S_mo_157383.falling x n * (x - (n : ℂ)) * (-1 : ℂ) ^ (n - k) * g k *
            ((n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ)) := by
          rw [hsign, hch]
      _ = OMA.S_mo_157383.falling x n * (x - (n : ℂ)) * (k.factorial : ℂ) *
            ((n - k).factorial : ℂ) * g k * (n.choose k : ℂ) * (-1 : ℂ) ^ (n - k) := by ring
  have hden := hscale (fun _ => 1)
  simp only [mul_one] at hden
  rw [h1_const] at hden
  have hden_ne : ∑ k ∈ range (n + 1), OMA.S_mo_157383.baryWeight x n k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hden
    exact one_ne_zero hden.symm
  have hnum := hscale f
  rw [eq_div_iff hden_ne]
  have hfac_ne : OMA.S_mo_157383.falling x (n + 1) * (-1 : ℂ) ^ n ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hden
    exact one_ne_zero hden.symm
  apply mul_left_cancel₀ hfac_ne
  calc
    (OMA.S_mo_157383.falling x (n + 1) * (-1 : ℂ) ^ n) *
        (OMA.S_mo_157383.rationalSum x f n * ∑ k ∈ range (n + 1), OMA.S_mo_157383.baryWeight x n k)
      = OMA.S_mo_157383.rationalSum x f n *
          ((OMA.S_mo_157383.falling x (n + 1) * (-1 : ℂ) ^ n) *
            ∑ k ∈ range (n + 1), OMA.S_mo_157383.baryWeight x n k) := by ring
    _ = OMA.S_mo_157383.rationalSum x f n := by rw [hden, mul_one]
    _ = (OMA.S_mo_157383.falling x (n + 1) * (-1 : ℂ) ^ n) *
          ∑ k ∈ range (n + 1), OMA.S_mo_157383.baryWeight x n k * f k := hnum.symm
