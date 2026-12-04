import OMAStatements.S_arxiv_2607_20765

open OMA.S_arxiv_2607_20765

private def weight (s : ZMod 3) : ℤ := if s = 0 then 2 else -1

private def compressed (a : ZMod 333 → ℤ) (r : ZMod 3) : ℤ :=
  ∑ i ∈ Finset.univ with reduce i = r, a i

private theorem compressed_symm (a : ZMod 333 → ℤ) (u : (ZMod 333)ˣ)
    (h : reduce (u : ZMod 333) = 2) (ha : ∀ i, a ((u : ZMod 333) * i) = a i) :
    compressed a 1 = compressed a 2 := by
  unfold compressed
  simp only [Finset.sum_filter]
  apply Fintype.sum_equiv (Units.mulLeft u)
  intro i
  change (if reduce i = 1 then a i else 0) =
    (if reduce ((u : ZMod 333) * i) = 2 then a ((u : ZMod 333) * i) else 0)
  rw [map_mul, h, ha]
  have he : 2 * reduce i = 2 ↔ reduce i = 1 := by
    have ht : (2 : ZMod 3) ≠ 0 := by decide
    exact ⟨fun hi => mul_left_cancel₀ ht (hi.trans (mul_one _).symm),
      fun hi => by rw [hi, mul_one]⟩
  simp only [he]

private theorem sum_mod_three (f : ZMod 3 → ℤ) : (∑ s, f s) = f 0 + f 1 + f 2 := by
  rw [← Fintype.sum_equiv (ZMod.finEquiv 3).toEquiv
    (fun i => f (ZMod.finEquiv 3 i)) f (fun _ => rfl), Fin.sum_univ_three]
  rfl

private theorem compressed_energy (a : ZMod 333 → ℤ)
    (h : compressed a 1 = compressed a 2) :
    ∑ s : ZMod 333, autocorrelation a s * weight (reduce s) =
      2 * (compressed a 0 - compressed a 1) ^ 2 := by
  classical
  have hsum (i : ZMod 333) :
      (∑ j : ZMod 333, a i * a j * weight (reduce j - reduce i)) =
        ∑ v : ZMod 3, a i * compressed a v * weight (v - reduce i) := by
    rw [← Finset.sum_fiberwise Finset.univ reduce
      (fun j => a i * a j * weight (reduce j - reduce i))]
    apply Finset.sum_congr rfl
    intro v _
    rw [compressed, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  calc
    _ = ∑ i : ZMod 333, ∑ s : ZMod 333, a i * a (i + s) * weight (reduce s) := by
      simp only [autocorrelation, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ i : ZMod 333, ∑ j : ZMod 333, a i * a j * weight (reduce j - reduce i) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Fintype.sum_equiv (Equiv.addLeft i)
      intro s
      change _ = a i * a (i + s) * weight (reduce (i + s) - reduce i)
      rw [map_add, add_sub_cancel_left]
    _ = ∑ i : ZMod 333, ∑ v : ZMod 3, a i * compressed a v * weight (v - reduce i) :=
      Finset.sum_congr rfl (fun i _ => hsum i)
    _ = ∑ v : ZMod 3, ∑ r : ZMod 3,
        compressed a r * compressed a v * weight (v - r) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_fiberwise Finset.univ reduce
        (fun i => a i * compressed a v * weight (v - reduce i))]
      apply Finset.sum_congr rfl
      intro r _
      rw [show compressed a r = ∑ i ∈ Finset.univ with reduce i = r, a i from rfl,
        Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := by
      simp only [sum_mod_three]
      rw [← h]
      have h00 : weight ((0 : ZMod 3) - 0) = 2 := by decide
      have h01 : weight ((0 : ZMod 3) - 1) = -1 := by decide
      have h02 : weight ((0 : ZMod 3) - 2) = -1 := by decide
      have h10 : weight ((1 : ZMod 3) - 0) = -1 := by decide
      have h11 : weight ((1 : ZMod 3) - 1) = 2 := by decide
      have h12 : weight ((1 : ZMod 3) - 2) = -1 := by decide
      have h20 : weight ((2 : ZMod 3) - 0) = -1 := by decide
      have h21 : weight ((2 : ZMod 3) - 1) = -1 := by decide
      have h22 : weight ((2 : ZMod 3) - 2) = 2 := by decide
      rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
      ring

private theorem no_two_squares (x y : ℤ) : x ^ 2 + y ^ 2 ≠ 668 := by
  intro h
  let : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  have hm : (x : ZMod 167) ^ 2 + (y : ZMod 167) ^ 2 = 0 := by
    exact_mod_cast (show ((x ^ 2 + y ^ 2 : ℤ) : ZMod 167) = 0 by rw [h]; decide)
  have hy : (y : ZMod 167) = 0 := by
    by_contra hne
    have he := eq_neg_of_add_eq_zero_left hm
    exact (by decide : ¬ 167 % 4 ≠ 3) (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hne he)
  have hx : (x : ZMod 167) = 0 := by simpa [hy] using hm
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 167).mp hx
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 167).mp hy
  have hd : (167 : ℤ) ^ 2 ∣ 668 := ⟨m ^ 2 + n ^ 2, by rw [← h, hm, hn]; ring⟩
  exact (by decide : ¬ (167 : ℤ) ^ 2 ∣ 668) hd

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_20765.main := by
  intro a b u hsign hpair hmul
  by_contra h
  have htwo : reduce (u : ZMod 333) = 2 := by
    have h0 : reduce (u : ZMod 333) ≠ 0 := ((u.isUnit.map reduce).ne_zero)
    generalize he : reduce (u : ZMod 333) = v at *
    fin_cases v
    · exact (h0 rfl).elim
    · exact (h rfl).elim
    · rfl
  have ha0 : autocorrelation a 0 = 333 := by
    unfold autocorrelation
    simp only [add_zero]
    have hs (i : ZMod 333) : a i * a i = 1 := by rcases (hsign i).1 with h | h <;> norm_num [h]
    simp [hs, ZMod.card]
  have hb0 : autocorrelation b 0 = 333 := by
    unfold autocorrelation
    simp only [add_zero]
    have hs (i : ZMod 333) : b i * b i = 1 := by rcases (hsign i).2 with h | h <;> norm_num [h]
    simp [hs, ZMod.card]
  have hweights : (∑ s : ZMod 333, weight (reduce s)) = 0 := by
    have shift (i : ZMod 333) :
        (∑ s : ZMod 333, weight (reduce s + reduce i)) =
          ∑ s : ZMod 333, weight (reduce s) := by
      apply Fintype.sum_equiv (Equiv.addLeft i)
      intro s
      change _ = weight (reduce (i + s))
      rw [map_add, add_comm]
    have shift1 := shift 1
    have shift2 := shift 2
    rw [map_one] at shift1
    rw [map_ofNat] at shift2
    have hz : (∑ s : ZMod 333, (weight (reduce s) + weight (reduce s + 1) +
        weight (reduce s + 2))) = 0 := by
      have hz' (r : ZMod 3) : weight r + weight (r + 1) + weight (r + 2) = 0 := by
        fin_cases r <;> decide
      simp only [hz', Finset.sum_const_zero]
    simp only [Finset.sum_add_distrib, shift1, shift2] at hz
    linarith
  have hcombined : (∑ s : ZMod 333, (autocorrelation a s + autocorrelation b s) *
      weight (reduce s)) = 1336 := by
    calc
      _ = ∑ s : ZMod 333, ((if s = 0 then 1336 else 0) + (-2) * weight (reduce s)) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : s = 0
        · subst s
          norm_num [ha0, hb0, weight]
        · simp [hs, hpair s hs]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hweights]; simp
  simp only [add_mul, Finset.sum_add_distrib] at hcombined
  rw [compressed_energy a (compressed_symm a u htwo fun i => (hmul i).1),
    compressed_energy b (compressed_symm b u htwo fun i => (hmul i).2)] at hcombined
  exact no_two_squares (compressed a 0 - compressed a 1) (compressed b 0 - compressed b 1)
    (by linarith)
