import OMAStatements.S_mo_442038

-- Credit: @marcusbuffett

open scoped BigOperators

private lemma dyadic {ι : Type*} [DecidableEq ι] (e : ι → ℕ) (D : ℕ)
    (S : Finset ι) (he : ∀ j ∈ S, e j ≤ D) (acc : ℕ) (ha : 0 < acc)
    (hs : acc + ∑ j ∈ S, 2 ^ e j = 2 ^ D) : 2 ^ D ≤ acc * 2 ^ S.card := by
  induction S using Finset.strongInductionOn generalizing acc with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simpa using hs.ge
    · obtain ⟨j, hj, hmin⟩ := S.exists_min_image e hn
      have hd : 2 ^ e j ∣ acc := (Nat.dvd_add_left
        (Finset.dvd_sum fun k hk => Nat.pow_dvd_pow 2 (hmin k hk))).mp (hs ▸ Nat.pow_dvd_pow 2 (he j hj))
      have hle := Nat.le_of_dvd ha hd
      have hsp : acc + 2 ^ e j + ∑ k ∈ S.erase j, 2 ^ e k = 2 ^ D := by
        have := Finset.sum_erase_add S (2 ^ e ·) hj; omega
      have hb := ih (S.erase j) (Finset.erase_ssubset hj)
        (fun k hk => he k (Finset.mem_of_mem_erase hk)) (acc + 2 ^ e j) (by omega) hsp
      have hc := Finset.card_erase_add_one hj
      calc 2 ^ D ≤ (acc + 2 ^ e j) * 2 ^ (S.erase j).card := hb
        _ ≤ acc * 2 * 2 ^ (S.erase j).card := Nat.mul_le_mul_right _ (by omega)
        _ = acc * 2 ^ S.card := by rw [← hc, pow_succ]; ring

theorem OMA.solution : type_of% @OMA.S_mo_442038.main := by
  intro n hn a b
  let P : Polynomial ℤ := ∑ i, Polynomial.X ^ a i * (1 - Polynomial.X) ^ b i
  have hev (x : ℝ) : (P.map (Int.castRingHom ℝ)).eval x = ∑ i, x ^ a i * (1 - x) ^ b i := by
    simp [P, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine ⟨fun h => ⟨fun i => ?_, ?_⟩, fun ⟨_, h⟩ θ => ?_⟩
  · have hsc : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 ∧ Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    let d k := a k + b k
    have hhalf : ∑ k, (1 / 2 : ℝ) ^ d k = 1 := by
      simpa only [d, pow_mul, hsc.1, hsc.2, ← pow_add] using h (Real.pi / 4)
    obtain ⟨j, hj, hmax⟩ := Finset.univ.exists_max_image d ⟨i, Finset.mem_univ i⟩
    let D := d j; let e k := D - d k
    have hsum : ∑ k, (2 : ℕ) ^ e k = 2 ^ D := by
      have hs := congrArg (· * (2 : ℝ) ^ D) hhalf
      rw [Finset.sum_mul, one_mul] at hs
      have ht (k : Fin n) : (1 / 2 : ℝ) ^ d k * 2 ^ D = (2 : ℕ) ^ e k := by
        have hde : D = d k + e k := (Nat.add_sub_of_le (hmax k (Finset.mem_univ k))).symm
        rw [hde, pow_add (2 : ℝ), ← mul_assoc, ← mul_pow]; norm_num
      simp only [ht] at hs; exact_mod_cast hs
    have hsp : 1 + ∑ k ∈ Finset.univ.erase j, (2 : ℕ) ^ e k = 2 ^ D := by
      have hh := Finset.sum_erase_add Finset.univ (fun k => (2 : ℕ) ^ e k) hj
      rw [add_comm] at hh; simpa [e, D] using hh.trans hsum
    have hb := dyadic e D (Finset.univ.erase j) (fun _ _ => Nat.sub_le _ _) 1 one_pos hsp
    rw [one_mul, Finset.card_erase_of_mem hj, Finset.card_univ, Fintype.card_fin] at hb
    have hD := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb
    have := hmax i (Finset.mem_univ i); dsimp [D, d] at hD this; omega
  · refine Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective ?_
    rw [Polynomial.map_one]
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono fun x hx => ?_)
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.1
    let θ := Real.arcsin (Real.sqrt x)
    have hs : Real.sin θ ^ 2 = x := by
      rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg x]) (by nlinarith [Real.sqrt_nonneg x, hx.2]), hsq]
    have hc : Real.cos θ ^ 2 = 1 - x := by linarith [Real.sin_sq_add_cos_sq θ]
    change (P.map _).eval x = _; rw [hev, Polynomial.eval_one]
    simpa only [pow_mul, hs, hc] using h θ
  · have hv := hev (Real.sin θ ^ 2)
    change P = 1 at h; rw [h, Polynomial.map_one, Polynomial.eval_one] at hv
    simpa only [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ], pow_mul] using hv.symm
