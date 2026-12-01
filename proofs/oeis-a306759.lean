import OMAStatements.S_oeis_a306759

open OMA.S_oeis_a306759

private theorem ofDigits_replicate (b d m : ℕ) :
    Nat.ofDigits b (List.replicate m d) = d * repunit b m := by
  induction m with
  | zero => simp [repunit]
  | succ m ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih]
    unfold repunit
    rw [Finset.sum_range_succ']
    simp only [pow_succ, pow_zero, ← Finset.sum_mul]
    ring

private theorem repunit_of_prime (p b : ℕ) (hp : p.Prime)
    (h : IsBrazilianInBase p b) : ∃ m, 2 < m ∧ p = repunit b m := by
  rcases h with ⟨hb, hbp, he⟩
  have hne : Nat.digits b p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero
  cases hd : Nat.digits b p with
  | nil => exact (hne hd).elim
  | cons d ds =>
    let m := (Nat.digits b p).length
    have hmem : d ∈ Nat.digits b p := by simp [hd]
    have hr : Nat.digits b p = List.replicate m d :=
      List.eq_replicate_length.mpr (fun i hi => he i hi d hmem)
    have hval := Nat.ofDigits_digits b p
    rw [hr, ofDigits_replicate] at hval
    have hdlt := Nat.digits_lt_base hb hmem
    have hone : d = 1 := (hp.eq_one_or_self_of_dvd d ⟨repunit b m, hval.symm⟩).resolve_right (by omega)
    have hpval : p = repunit b m := by simpa [hone] using hval.symm
    refine ⟨m, ?_, hpval⟩
    by_contra! hm
    interval_cases m <;> simp [repunit, Finset.sum_range_succ] at hpval <;> omega

private theorem rep_bound (a k : ℕ) :
    (a + 2)^2 * 2^k ≤ repunit (a + 2) (k + 3) := by
  calc
    (a + 2)^2 * 2^k ≤ (a + 2)^2 * (a + 2)^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (a + 2)^(k + 2) := by rw [Nat.add_comm k 2, pow_add]
    _ ≤ repunit (a + 2) (k + 3) := by
      unfold repunit
      exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

private noncomputable def majorant (q : ℕ × ℕ) : ℝ :=
  1 / ((q.1 + 2 : ℕ) : ℝ)^2 * (1 / 2)^q.2

private theorem majorant_summable : Summable majorant := by
  let A : ℕ → ℝ := fun a => 1 / ((a + 2 : ℕ) : ℝ)^2
  let B : ℕ → ℝ := fun k => (1 / 2 : ℝ)^k
  have hA : Summable A :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^2) 2).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
  have hB : Summable B := summable_geometric_of_norm_lt_one (by norm_num)
  change Summable (fun q : ℕ × ℕ => A q.1 * B q.2)
  have hn : 0 ≤ (fun q : ℕ × ℕ => A q.1 * B q.2) := by
    intro q
    dsimp [A, B]
    positivity
  apply (summable_prod_of_nonneg hn).2
  exact ⟨fun a => hB.mul_left (A a), by simpa only [tsum_mul_left] using hA.mul_right (∑' k, B k)⟩

private theorem term_summable : Summable reciprocalTerm := by
  classical
  have hex : ∀ p : {p : ℕ // IsBrazilianPrime p},
      ∃ q : ℕ × ℕ, (p : ℕ) = repunit (q.1 + 2) (q.2 + 3) := by
    intro p
    rcases p.property.2 with ⟨b, m, hb, hm, he⟩
    refine ⟨(b - 2, m - 3), ?_⟩
    dsimp
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ b), Nat.sub_add_cancel (by omega : 3 ≤ m)]
  choose f hf using hex
  have hfinj : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    rw [hf p, hf q, h]
  have hsub : Summable (reciprocalTerm ∘ (Subtype.val : {p : ℕ // IsBrazilianPrime p} → ℕ)) := by
    apply (majorant_summable.comp_injective hfinj).of_nonneg_of_le
    · intro p
      simp only [Function.comp_apply, reciprocalTerm, if_pos p.property]
      positivity
    · intro p
      simp only [Function.comp_apply, reciprocalTerm, if_pos p.property, majorant, div_pow, one_pow, div_mul_div_comm, one_mul]
      apply one_div_le_one_div_of_le (by positivity)
      have hle : ((f p).1 + 2)^2 * 2^(f p).2 ≤ (p : ℕ) := by
        rw [hf p]
        exact rep_bound (f p).1 (f p).2
      exact_mod_cast hle
  apply (Function.Injective.summable_iff (f := reciprocalTerm) Subtype.val_injective ?_).mp hsub
  intro p hp
  have hn : ¬ IsBrazilianPrime p := fun h => hp ⟨⟨p, h⟩, rfl⟩
  simp [reciprocalTerm, hn]

private theorem hg31 : IsBrazilianPrime 31 := by
  exact ⟨by norm_num, 2, 5, by decide, by decide, by decide⟩

private theorem hg8191 : IsBrazilianPrime 8191 := by
  exact ⟨by norm_num, 90, 3, by decide, by decide, by decide⟩

private theorem bigger_first (H : GoormaghtighConjecture) {p b c : ℕ}
    (hp : p.Prime) (hcb : c < b) (hb : IsBrazilianInBase p b) (hc : IsBrazilianInBase p c) :
    p = 31 ∨ p = 8191 := by
  obtain ⟨m, hm, hem⟩ := repunit_of_prime p b hp hb
  obtain ⟨n, hn, hen⟩ := repunit_of_prime p c hp hc
  rcases H b c m n hc.1 hcb hm hn (hem.symm.trans hen) with h | h
  · rcases h with ⟨rfl, _, rfl, _⟩
    exact Or.inl (hem.trans (by decide))
  · rcases h with ⟨rfl, _, rfl, _⟩
    exact Or.inr (hem.trans (by decide))

theorem OMA.solution : type_of% @OMA.S_oeis_a306759.main := by
  classical
  have d1 : Nat.digits 5 31 = List.replicate 3 1 := by decide
  have d2 : Nat.digits 2 31 = List.replicate 5 1 := by decide
  have d3 : Nat.digits 90 8191 = List.replicate 3 1 := by decide
  have d4 : Nat.digits 2 8191 = List.replicate 13 1 := by decide
  constructor
  · intro H
    refine ⟨?_, d1, d2, d3, d4⟩
    intro p
    constructor
    · rintro ⟨hp, b, c, hbc, hb, hc⟩
      rcases lt_or_gt_of_ne hbc with h | h
      · exact bigger_first H hp h hc hb
      · exact bigger_first H hp h hb hc
    · rintro (rfl | rfl)
      · refine ⟨hg31.1, 5, 2, by decide, ?_, ?_⟩ <;>
          norm_num [IsBrazilianInBase, d1, d2, List.mem_replicate]
      · refine ⟨hg8191.1, 90, 2, by decide, ?_, ?_⟩ <;>
          norm_num [IsBrazilianInBase, d3, d4, List.mem_replicate]
  · let f : ℕ → ℝ := fun p => if p = 31 then 0 else reciprocalTerm p
    have hn (p : ℕ) : 0 ≤ reciprocalTerm p := by unfold reciprocalTerm; split <;> positivity
    have hf : Summable f := by
      apply term_summable.of_nonneg_of_le <;> intro p <;> by_cases h : p = 31 <;> simp [f, h, hn]
    have h31 : reciprocalTerm 31 = 1 / 31 := by simp [reciprocalTerm, hg31]
    have h8191 : f 8191 = 1 / 8191 := by norm_num [f, reciprocalTerm, hg8191]
    unfold brazilianPrimeConstant
    change _ = _ + _ + _
    rw [term_summable.tsum_eq_add_tsum_ite 31]
    change reciprocalTerm 31 + (∑' p, f p) = _
    rw [hf.tsum_eq_add_tsum_ite 8191, h31, h8191, ← add_assoc]
    congr 1
    apply tsum_congr
    intro p
    by_cases h : p = 31 <;> by_cases h' : p = 8191 <;> simp [f, h, h']
