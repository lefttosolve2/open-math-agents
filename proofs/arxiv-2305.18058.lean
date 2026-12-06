import OMAStatements.S_arxiv_2305_18058

private lemma succ_mul_choose (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k' =>
      have h0 : Nat.choose 1 (k' + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  | succ n' ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [Nat.choose_succ_succ (n' + 1) (k' + 1)]
      have ih1 := ih k'
      have ih2 := ih (k' + 1)
      have hch : (n' + 1).choose (k' + 1) = n'.choose k' + n'.choose (k' + 1) :=
        Nat.choose_succ_succ n' k'
      calc (k' + 1 + 1) * ((n' + 1).choose (k' + 1) + (n' + 1).choose (k' + 1 + 1))
          = (k' + 1) * (n' + 1).choose (k' + 1) + (n' + 1).choose (k' + 1)
            + (k' + 1 + 1) * (n' + 1).choose (k' + 1 + 1) := by ring
        _ = (n' + 1) * n'.choose k' + (n' + 1).choose (k' + 1) + (n' + 1) * n'.choose (k' + 1) := by
            rw [ih1, ih2]
        _ = (n' + 1) * (n'.choose k' + n'.choose (k' + 1)) + (n' + 1).choose (k' + 1) := by ring
        _ = (n' + 1) * (n' + 1).choose (k' + 1) + (n' + 1).choose (k' + 1) := by rw [← hch]
        _ = (n' + 1 + 1) * (n' + 1).choose (k' + 1) := by ring

private lemma sum_range_choose_odd (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, (2 * n - 1).choose k = 2 ^ (2 * n - 2) := by
  have htot : ∑ k ∈ Finset.range (2 * n), (2 * n - 1).choose k = 2 ^ (2 * n - 1) := by
    have h1 : 2 * n = (2 * n - 1) + 1 := by omega
    nth_rw 1 [h1]
    exact Nat.sum_range_choose (2 * n - 1)
  have hsplit : ∑ k ∈ Finset.range (2 * n), (2 * n - 1).choose k =
      2 * ∑ k ∈ Finset.range n, (2 * n - 1).choose k := by
    have h2 : Finset.range (2 * n) = Finset.range (n + n) := by congr 1; omega
    rw [h2, Finset.sum_range_add]
    have href : ∑ x ∈ Finset.range n, (2 * n - 1).choose (n + x) =
        ∑ k ∈ Finset.range n, (2 * n - 1).choose k := by
      rw [← Finset.sum_range_reflect (fun x => (2 * n - 1).choose (n + x)) n]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have heq : n + (n - 1 - k) = 2 * n - 1 - k := by omega
      rw [heq, Nat.choose_symm (by omega)]
    rw [href]
    ring
  have hpow : 2 ^ (2 * n - 1) = 2 * 2 ^ (2 * n - 2) := by
    have h3 : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    rw [h3, pow_succ']
  omega

private lemma two_mul_sum_range_choose_even (g : ℕ) :
    2 * ∑ k ∈ Finset.range g, (2 * g).choose k + (2 * g).choose g = 2 ^ (2 * g) := by
  have htot : ∑ k ∈ Finset.range (2 * g + 1), (2 * g).choose k = 2 ^ (2 * g) :=
    Nat.sum_range_choose (2 * g)
  have hsplit : ∑ k ∈ Finset.range (2 * g + 1), (2 * g).choose k =
      2 * ∑ k ∈ Finset.range g, (2 * g).choose k + (2 * g).choose g := by
    have h1 : 2 * g + 1 = (g + 1) + g := by omega
    conv_lhs =>
      arg 1
      rw [h1]
    rw [Finset.sum_range_add, Finset.sum_range_succ]
    have href : ∑ x ∈ Finset.range g, (2 * g).choose (g + 1 + x) =
        ∑ k ∈ Finset.range g, (2 * g).choose k := by
      rw [← Finset.sum_range_reflect (fun x => (2 * g).choose (g + 1 + x)) g]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have heq : g + 1 + (g - 1 - k) = 2 * g - k := by omega
      rw [heq, Nat.choose_symm (by omega)]
    rw [href]
    omega
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_18058.main := by
  intro g hg
  let S0 : ℤ := ∑ t ∈ Finset.range (g + 1), ((2 * g + 1).choose t : ℤ)
  let S1 : ℤ := ∑ t ∈ Finset.range (g + 1), (t : ℤ) * ((2 * g + 1).choose t : ℤ)
  let S2 : ℤ := ∑ t ∈ Finset.range (g + 1), (t : ℤ) * ((t : ℤ) - 1) * ((2 * g + 1).choose t : ℤ)
  have hpow4 : (2 ^ (2 * g) : ℕ) = 4 * 4 ^ (g - 1) := by
    have h5 : 2 * g = 2 + 2 * (g - 1) := by omega
    rw [h5, pow_add, pow_mul]
    norm_num
  have hS0 : S0 = 4 * (4 ^ (g - 1) : ℤ) := by
    have h := sum_range_choose_odd (g + 1) (by omega)
    have h2 : 2 * (g + 1) - 1 = 2 * g + 1 := by omega
    have h3 : 2 * (g + 1) - 2 = 2 * g := by omega
    rw [h2, h3] at h
    have hz : S0 = ((2 ^ (2 * g) : ℕ) : ℤ) := by
      dsimp only [S0]
      exact_mod_cast h
    rw [hz]
    exact_mod_cast hpow4
  let C : ℤ := ((2 * g).choose g : ℤ)
  have hS1 : 2 * S1 = (2 * (g : ℤ) + 1) * (4 * (4 ^ (g - 1) : ℤ) - C) := by
    have hsum1 : ∑ t ∈ Finset.range (g + 1), t * (2 * g + 1).choose t =
        (2 * g + 1) * ∑ k ∈ Finset.range g, (2 * g).choose k := by
      have hs : ∑ t ∈ Finset.range (g + 1), t * (2 * g + 1).choose t =
          ∑ k ∈ Finset.range g, (k + 1) * (2 * g + 1).choose (k + 1) := by
        rw [Finset.sum_range_succ']
        simp
      rw [hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact succ_mul_choose (2 * g) k
    have hsum1z : S1 = (2 * (g : ℤ) + 1) * ∑ k ∈ Finset.range g, ((2 * g).choose k : ℤ) := by
      dsimp only [S1]
      exact_mod_cast hsum1
    have hev := two_mul_sum_range_choose_even g
    have hevz : 2 * ∑ k ∈ Finset.range g, ((2 * g).choose k : ℤ) + C = ((2 ^ (2 * g) : ℕ) : ℤ) := by
      dsimp only [C]
      exact_mod_cast hev
    have h4 : ((2 ^ (2 * g) : ℕ) : ℤ) = 4 * (4 ^ (g - 1) : ℤ) := by
      exact_mod_cast hpow4
    have hdiff : 2 * ∑ k ∈ Finset.range g, ((2 * g).choose k : ℤ) = 4 * (4 ^ (g - 1) : ℤ) - C := by
      linarith
    calc 2 * S1
        = (2 * (g : ℤ) + 1) * (2 * ∑ k ∈ Finset.range g, ((2 * g).choose k : ℤ)) := by
            rw [hsum1z]; ring
      _ = (2 * (g : ℤ) + 1) * (4 * (4 ^ (g - 1) : ℤ) - C) := by rw [hdiff]
  have hS2 : 2 * S2 = (2 * (g : ℤ) + 1) * (2 * (g : ℤ)) * (2 * (4 ^ (g - 1) : ℤ) - C) := by
    have hsum2 : ∑ t ∈ Finset.range (g + 1), t * (t - 1) * (2 * g + 1).choose t =
        (2 * g + 1) * (2 * g) * ∑ k ∈ Finset.range (g - 1), (2 * g - 1).choose k := by
      have h0 : g + 1 = 2 + (g - 1) := by omega
      conv_lhs =>
        arg 1
        rw [h0]
      rw [Finset.sum_range_add]
      have hfirst : ∑ x ∈ Finset.range 2, x * (x - 1) * (2 * g + 1).choose x = 0 := by
        simp [Finset.sum_range_succ]
      rw [hfirst, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 := succ_mul_choose (2 * g) (k + 1)
      have h2 := succ_mul_choose (2 * g - 1) k
      have h3 : (2 * g - 1) + 1 = 2 * g := by omega
      rw [h3] at h2
      calc (2 + k) * (2 + k - 1) * (2 * g + 1).choose (2 + k)
          = (k + 1) * ((k + 2) * (2 * g + 1).choose (k + 2)) := by
              have hsub : 2 + k - 1 = k + 1 := by omega
              rw [hsub]; ring
        _ = (k + 1) * ((2 * g + 1) * (2 * g).choose (k + 1)) := by rw [h1]
        _ = (2 * g + 1) * ((k + 1) * (2 * g).choose (k + 1)) := by ring
        _ = (2 * g + 1) * (2 * g * (2 * g - 1).choose k) := by rw [h2]
        _ = (2 * g + 1) * (2 * g) * (2 * g - 1).choose k := by ring
    have hsum2z : S2 = (2 * (g : ℤ) + 1) * (2 * (g : ℤ)) *
        ∑ k ∈ Finset.range (g - 1), ((2 * g - 1).choose k : ℤ) := by
      have hS2nat : S2 = ((∑ t ∈ Finset.range (g + 1), t * (t - 1) * (2 * g + 1).choose t : ℕ) : ℤ) := by
        dsimp only [S2]
        push_cast
        refine Finset.sum_congr rfl fun t _ => ?_
        cases t with
        | zero => simp
        | succ t' =>
          have hs : t' + 1 - 1 = t' := by omega
          rw [hs]
          push_cast
          ring
      rw [hS2nat, hsum2]
      push_cast
      ring
    have hodd := sum_range_choose_odd g hg
    have hsplit : ∑ k ∈ Finset.range g, (2 * g - 1).choose k =
        ∑ k ∈ Finset.range (g - 1), (2 * g - 1).choose k + (2 * g - 1).choose (g - 1) := by
      have h1 : g = (g - 1) + 1 := by omega
      conv_lhs =>
        arg 1
        rw [h1]
      rw [Finset.sum_range_succ]
    have hmid : g * (2 * g).choose g = (2 * g) * (2 * g - 1).choose (g - 1) := by
      have h := succ_mul_choose (2 * g - 1) (g - 1)
      have h1 : (2 * g - 1) + 1 = 2 * g := by omega
      have h2 : (g - 1) + 1 = g := by omega
      rw [h1, h2] at h
      exact h
    have hmid2 : (2 * g).choose g = 2 * (2 * g - 1).choose (g - 1) := by
      have h : g * (2 * g).choose g = g * (2 * (2 * g - 1).choose (g - 1)) := by
        rw [hmid]; ring
      exact Nat.eq_of_mul_eq_mul_left hg h
    have hpow : 2 ^ (2 * g - 2) = 4 ^ (g - 1) := by
      have h1 : 2 * g - 2 = 2 * (g - 1) := by omega
      rw [h1, pow_mul]
      norm_num
    have hdiffz : 2 * ∑ k ∈ Finset.range (g - 1), ((2 * g - 1).choose k : ℤ) =
        2 * (4 ^ (g - 1) : ℤ) - C := by
      have hnat : 2 * ∑ k ∈ Finset.range (g - 1), (2 * g - 1).choose k + (2 * g).choose g =
          2 * 4 ^ (g - 1) := by
        omega
      have hz : 2 * ∑ k ∈ Finset.range (g - 1), ((2 * g - 1).choose k : ℤ) + C =
          2 * (4 ^ (g - 1) : ℤ) := by
        dsimp only [C]
        exact_mod_cast hnat
      linarith
    rw [hsum2z]
    calc 2 * ((2 * (g : ℤ) + 1) * (2 * (g : ℤ)) * ∑ k ∈ Finset.range (g - 1), ((2 * g - 1).choose k : ℤ))
        = (2 * (g : ℤ) + 1) * (2 * (g : ℤ)) * (2 * ∑ k ∈ Finset.range (g - 1), ((2 * g - 1).choose k : ℤ)) := by ring
      _ = (2 * (g : ℤ) + 1) * (2 * (g : ℤ)) * (2 * (4 ^ (g - 1) : ℤ) - C) := by rw [hdiffz]
  have hLHS : 2 * ((∑ t ∈ Finset.range g, (g + 1 - t).choose 2 * (2 * g + 1).choose t : ℕ) : ℤ) =
      S2 - 2 * (g : ℤ) * S1 + (g : ℤ) * ((g : ℤ) + 1) * S0 := by
    have hnat : 2 * ∑ t ∈ Finset.range g, (g + 1 - t).choose 2 * (2 * g + 1).choose t =
        ∑ t ∈ Finset.range (g + 1), (g + 1 - t) * (g - t) * (2 * g + 1).choose t := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, mul_zero, zero_mul, Nat.add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hc2 : 2 * (g + 1 - t).choose 2 = (g + 1 - t) * (g - t) := by
        have h := Nat.choose_two_right (g + 1 - t)
        have hsub : (g + 1 - t) - 1 = g - t := by omega
        rw [h, hsub]
        have heven : 2 ∣ (g + 1 - t) * (g - t) := by
          rcases Nat.even_or_odd (g + 1 - t) with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨k * (g - t), by rw [hk]; ring⟩
          · have hsub2 : g - t = 2 * k := by omega
            exact ⟨(g + 1 - t) * k, by rw [hsub2]; ring⟩
        exact Nat.mul_div_cancel' heven
      calc 2 * ((g + 1 - t).choose 2 * (2 * g + 1).choose t)
          = (2 * (g + 1 - t).choose 2) * (2 * g + 1).choose t := by ring
        _ = (g + 1 - t) * (g - t) * (2 * g + 1).choose t := by rw [hc2]
    have hnat_z : 2 * ((∑ t ∈ Finset.range g, (g + 1 - t).choose 2 * (2 * g + 1).choose t : ℕ) : ℤ) =
        ∑ t ∈ Finset.range (g + 1), (((g + 1 - t : ℕ) : ℤ) * ((g - t : ℕ) : ℤ) * ((2 * g + 1).choose t : ℤ)) := by
      exact_mod_cast hnat
    rw [hnat_z]
    have hpoly : ∑ t ∈ Finset.range (g + 1), (((g + 1 - t : ℕ) : ℤ) * ((g - t : ℕ) : ℤ) * ((2 * g + 1).choose t : ℤ)) =
        ∑ t ∈ Finset.range (g + 1),
          ((t : ℤ) * ((t : ℤ) - 1) * ((2 * g + 1).choose t : ℤ)
          - 2 * (g : ℤ) * ((t : ℤ) * ((2 * g + 1).choose t : ℤ))
          + (g : ℤ) * ((g : ℤ) + 1) * ((2 * g + 1).choose t : ℤ)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      have h1 : ((g + 1 - t : ℕ) : ℤ) = (g : ℤ) + 1 - t := by omega
      have h2 : ((g - t : ℕ) : ℤ) = (g : ℤ) - t := by omega
      rw [h1, h2]
      ring
    have hS0' : ∑ t ∈ Finset.range (g + 1), (g : ℤ) * ((g : ℤ) + 1) * ((2 * g + 1).choose t : ℤ) =
        (g : ℤ) * ((g : ℤ) + 1) * S0 := by
      dsimp only [S0]
      rw [Finset.mul_sum]
    have hS1' : ∑ t ∈ Finset.range (g + 1), 2 * (g : ℤ) * ((t : ℤ) * ((2 * g + 1).choose t : ℤ)) =
        2 * (g : ℤ) * S1 := by
      dsimp only [S1]
      rw [Finset.mul_sum]
    rw [hpoly, Finset.sum_add_distrib, Finset.sum_sub_distrib, hS1', hS0']
  have hfinal : 4 * ((∑ t ∈ Finset.range g, (g + 1 - t).choose 2 * (2 * g + 1).choose t : ℕ) : ℤ) =
      4 * ((g * 4 ^ (g - 1) : ℕ) : ℤ) := by
    calc 4 * ((∑ t ∈ Finset.range g, (g + 1 - t).choose 2 * (2 * g + 1).choose t : ℕ) : ℤ)
        = 2 * (S2 - 2 * (g : ℤ) * S1 + (g : ℤ) * ((g : ℤ) + 1) * S0) := by linarith
      _ = (2 * S2) - 2 * (g : ℤ) * (2 * S1) + 2 * (g : ℤ) * ((g : ℤ) + 1) * S0 := by ring
      _ = (2 * (g : ℤ) + 1) * (2 * (g : ℤ)) * (2 * (4 ^ (g - 1) : ℤ) - C)
          - 2 * (g : ℤ) * ((2 * (g : ℤ) + 1) * (4 * (4 ^ (g - 1) : ℤ) - C))
          + 2 * (g : ℤ) * ((g : ℤ) + 1) * (4 * (4 ^ (g - 1) : ℤ)) := by rw [hS2, hS1, hS0]
      _ = 4 * ((g : ℤ) * (4 ^ (g - 1) : ℤ)) := by ring
      _ = 4 * ((g * 4 ^ (g - 1) : ℕ) : ℤ) := by push_cast; ring
  have hfinal2 : ((∑ t ∈ Finset.range g, (g + 1 - t).choose 2 * (2 * g + 1).choose t : ℕ) : ℤ) =
      ((g * 4 ^ (g - 1) : ℕ) : ℤ) := by linarith
  exact_mod_cast hfinal2
