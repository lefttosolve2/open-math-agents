import OMAStatements.S_arxiv_2007_08819

open OMA.S_arxiv_2007_08819

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08819.main := by
  intro n k hn hk x hx
  obtain ⟨m, hm⟩ := hn
  have hsub : n - 1 = 2 * m := by omega
  have ht : (∑ i ∈ Finset.range n, i) * 2 = (n * m) * 2 := by
    rw [Finset.sum_range_id_mul_two, hsub]
    ring
  have ht' : (∑ i ∈ Finset.range n, i) = n * m := by omega
  have htri : (∑ i ∈ Finset.range n, (i : ℤ)) = (n : ℤ) * (m : ℤ) := by
    simpa only [Nat.cast_sum, Nat.cast_mul] using congrArg (fun a : ℕ => (a : ℤ)) ht'
  let d : ℤ := (n : ℤ)^k
  obtain ⟨b, hb⟩ := hx
  change x - 1 = d * b at hb
  have hx' : x = 1 + d * b := by linarith
  have hpow : ∀ i : ℕ, ∃ c : ℤ, x^i = 1 + (i : ℤ)*d*b + d*d*c := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨(i : ℤ)*b*b + c*x, ?_⟩
      rw [pow_succ, hc, Nat.cast_succ, hx']
      ring
  choose c hc using hpow
  have hsum : (∑ i ∈ Finset.range n, x^i) =
      (n : ℤ) + ((n : ℤ)*(m : ℤ))*d*b + d*d*(∑ i ∈ Finset.range n, c i) := by
    calc
      _ = ∑ i ∈ Finset.range n, (1 + (i : ℤ)*d*b + d*d*c i) :=
        Finset.sum_congr rfl (fun i _ => hc i)
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, htri]
  have hd : (n : ℤ) ∣ d := by
    change (n : ℤ) ∣ (n : ℤ)^k
    simpa only [pow_one] using (pow_dvd_pow (n : ℤ) (show 1 ≤ k by omega))
  obtain ⟨e, he⟩ := hd
  let t : ℤ := (m : ℤ)*b + e*(∑ i ∈ Finset.range n, c i)
  have hs : (∑ i ∈ Finset.range n, x^i) = (n : ℤ)*(1+d*t) := by
    rw [hsum]
    dsimp [t]
    rw [he]
    ring
  refine ⟨t, hs, ?_⟩
  change x^n - 1 = (n : ℤ)*(x-1)*(1+d*t)
  rw [← geom_sum_mul x n, hs]
  ring
