import OMAStatements.S_arxiv_2610_15234
open OMA.S_arxiv_2610_15234
namespace OMABinomialLocal

lemma split (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    ∃ k t : ℕ, m = p ^ k * t ∧ ¬ p ∣ t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : p ∣ m
    · obtain ⟨t, ht⟩ := h
      have htpos : 0 < t := by
        by_contra! h
        have : t = 0 := by omega
        simp [this] at ht
        omega
      have htlt : t < m := by
        rw [ht]
        have := hp.one_lt
        nlinarith
      obtain ⟨k, u, hu, hpu⟩ := ih t htlt htpos
      exact ⟨k + 1, u, by rw [ht, hu, pow_succ]; ac_rfl, hpu⟩
    · exact ⟨0, m, by simp, h⟩

lemma residue (p k b : ℕ) (hp : p.Prime) (hb : ¬ p ∣ b) (u : ℤ) :
    ∃ c : ℕ, (u : ZMod (p ^ k)) = (b : ZMod (p ^ k)) * (c : ZMod (p ^ k)) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hc : b.Coprime (p ^ k) := hp.coprime_pow_of_not_dvd hb
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime b (p ^ k)).mpr hc
  let z : ZMod (p ^ k) := (↑v⁻¹ : ZMod (p ^ k)) * (u : ZMod (p ^ k))
  refine ⟨z.val, ?_⟩
  rw [ZMod.natCast_zmod_val, ← hv]
  simp [z, ← mul_assoc]

lemma asc_product (a : ℚ) (n : ℕ) :
    (ascPochhammer ℚ n).eval a = ∏ i ∈ Finset.range n, (a + (i : ℚ)) := by
  induction n with
  | zero => simp [ascPochhammer]
  | succ n ih =>
    rw [ascPochhammer_succ_right, Finset.prod_range_succ, Polynomial.eval_mul, ih]
    simp

lemma choose_product (a : ℚ) (n : ℕ) :
    Ring.choose a n * (n.factorial : ℚ) = ∏ i ∈ Finset.range n, (a - (i : ℚ)) := by
  rw [Ring.choose, Ring.multichoose, ← nsmul_eq_mul', BinomialRing.factorial_nsmul_multichoose,
    Polynomial.ascPochhammer_smeval_eq_eval, asc_product,
    ← Finset.prod_range_reflect (fun i : ℕ => a - (i : ℚ)) n]
  apply Finset.prod_congr rfl
  intro i hi
  have hh : n - 1 - i + (i + 1) = n := by
    have := Finset.mem_range.mp hi
    omega
  have hq : ((n - 1 - i : ℕ) : ℚ) + ((i : ℚ) + 1) = (n : ℚ) := by
    exact_mod_cast hh
  linarith

lemma product_rat (b : ℕ) (u : ℤ) (n : ℕ) (hb : b ≠ 0) :
    ((↑(∏ i ∈ Finset.range n, (u - (b : ℤ) * (i : ℤ)))) : ℚ) =
      (b : ℚ) ^ n * ∏ i ∈ Finset.range n, ((u : ℚ) / b - (i : ℚ)) := by
  calc
    _ = ∏ i ∈ Finset.range n, ((b : ℚ) * ((u : ℚ) / b - (i : ℚ))) := by
      push_cast
      apply Finset.prod_congr rfl
      intro i hi
      have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
      field_simp
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

lemma product_dvd (p k t b n : ℕ) (u : ℤ) (hp : p.Prime) (hb : ¬ p ∣ b)
    (hf : n.factorial = p ^ k * t) :
    ((p ^ k : ℕ) : ℤ) ∣ ∏ i ∈ Finset.range n, (u - (b : ℤ) * (i : ℤ)) := by
  obtain ⟨c, hc⟩ := residue p k b hp hb u
  have hcprod : (∏ i ∈ Finset.range n, ((c : ℤ) - (i : ℤ))) =
      ((c.choose n * n.factorial : ℕ) : ℤ) := by
    apply (Int.cast_injective (α := ℚ))
    push_cast
    rw [← Ring.choose_natCast, choose_product]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  calc
    _ = ∏ i ∈ Finset.range n, ((b : ZMod (p ^ k)) * ((c : ZMod (p ^ k)) - i)) := by
      push_cast
      apply Finset.prod_congr rfl
      intro i hi
      rw [hc]
      ring
    _ = (b : ZMod (p ^ k)) ^ n *
        ((↑(∏ i ∈ Finset.range n, ((c : ℤ) - (i : ℤ)))) : ZMod (p ^ k)) := by
      push_cast
      rw [Finset.prod_mul_distrib]
      simp
    _ = 0 := by
      rw [hcprod, Int.cast_natCast, Nat.cast_mul, hf, Nat.cast_mul, ZMod.natCast_self]
      simp


lemma den_dvd_of_mul_eq {q : ℚ} {d : ℕ} {w : ℤ} (h : q * (d : ℚ) = (w : ℚ)) :
    q.den ∣ d := by
  have hn : (q.den : ℚ) ≠ 0 := by positivity
  have he : (q.num : ℚ) * (d : ℚ) = (w : ℚ) * (q.den : ℚ) := by
    calc
      _ = ((q.num : ℚ) / (q.den : ℚ) * (d : ℚ)) * (q.den : ℚ) := by
        field_simp
      _ = _ := by rw [Rat.num_div_den, h]
  have hi : q.num * (d : ℤ) = w * (q.den : ℤ) := by exact_mod_cast he
  have ha := congrArg Int.natAbs hi
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
  apply q.reduced.symm.dvd_of_dvd_mul_left
  rw [ha]
  exact dvd_mul_left _ _

end OMABinomialLocal

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15234.main := by
  intro p hp a n ha
  have hp' : p.Prime := hp.out
  obtain ⟨k, t, hf, ht⟩ := OMABinomialLocal.split p n.factorial hp' (Nat.factorial_pos n)
  obtain ⟨w, hw⟩ := OMABinomialLocal.product_dvd p k t a.den n a.num hp' ha hf
  have he := OMABinomialLocal.product_rat a.den a.num n (by positivity)
  rw [hw, Int.cast_mul, Int.cast_natCast, Rat.num_div_den, ← OMABinomialLocal.choose_product] at he
  have hfq : (n.factorial : ℚ) = ((p ^ k : ℕ) : ℚ) * (t : ℚ) := by exact_mod_cast hf
  rw [hfq] at he
  have hpk : ((p ^ k : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast pow_ne_zero k hp'.ne_zero
  have hm : Ring.choose a n * (↑(a.den ^ n * t) : ℚ) = (w : ℚ) := by
    apply mul_left_cancel₀ hpk
    push_cast at he ⊢
    linear_combination -he
  intro hd
  apply hp'.not_dvd_mul (fun h => ha (hp'.dvd_of_dvd_pow h)) ht
  exact hd.trans (OMABinomialLocal.den_dvd_of_mul_eq hm)
