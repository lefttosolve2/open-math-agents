import FormalConjectures.ErdosProblems.«1000»

section
open Filter Finset Erdos1000
open Real (exp)

private lemma ex (B : ℝ) : ∃ n, B ≤ ∑ p ∈ (range n).filter Nat.Prime, (p : ℝ)⁻¹ :=
  let ⟨n, h⟩ := (((not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => Set.indicator_nonneg (fun _ _ => by positivity) n).1 not_summable_one_div_on_primes).eventually_ge_atTop B).exists
  ⟨n, by simpa [Set.indicator_apply, sum_filter] using h⟩

private noncomputable def P (M r : ℕ) : Finset ℕ := (range (ex (8 * (r + 1) * (M + 1))).choose).filter Nat.Prime

private noncomputable def st : ℕ → ℕ
  | 0 => 1
  | r + 1 => st r * ∏ p ∈ P (st r) r, p + st r + 1

private def A : Set ℕ := {x | ∃ r, ∃ S ⊆ P (st r) r, x = st r * ∏ p ∈ S, p}
private noncomputable instance : DecidablePred (· ∈ A) := Classical.decPred _
private noncomputable def sa : ℕ → ℕ := Nat.nth (· ∈ A)

private lemma pr {M r S} (h : S ⊆ P M r) : ∀ p ∈ S, p.Prime := fun _ hp => (mem_filter.1 (h hp)).2
private lemma key {M r S} (h : S ⊆ P M r) : 0 < ∏ p ∈ S, p ∧ ∏ p ∈ S, p ≤ ∏ p ∈ P M r, p :=
  ⟨prod_pos fun p hp => (pr h p hp).pos, prod_le_prod_of_subset_of_one_le' h fun _ hp _ => (mem_filter.1 hp).2.one_le⟩

private lemma sg : ∀ r, r < st r | 0 => by simp [st] | r + 1 => by have := sg r; simp only [st]; omega
private lemma sm : Monotone st := monotone_nat_of_le_succ fun r => by simp only [st]; omega
private lemma hi : (Set.ofPred (· ∈ A)).Infinite := Set.infinite_of_forall_exists_gt fun a => ⟨st a, ⟨a, ∅, empty_subset _, by simp⟩, sg a⟩
private lemma sc {x} (h : x ∈ A) : sa (Nat.count (· ∈ A) x) = x := Nat.nth_count h
private lemma cs k : Nat.count (· ∈ A) (sa k) = k := Nat.count_nth_of_infinite hi k

private lemma uq {r s S} (h : S ⊆ P (st s) s) (h1 : st r ≤ st s * ∏ p ∈ S, p) (h2 : st s * ∏ p ∈ S, p < st (r + 1)) : s = r := by
  have := Nat.mul_le_mul_left (st s) (key h).2
  rcases lt_trichotomy s r with c | c | c
  · have := sm (show s + 1 ≤ r from c); simp only [st] at this; omega
  · exact c
  · have := sm (show r + 1 ≤ s from c); have := Nat.le_mul_of_pos_right (st s) (key h).1; omega

private lemma rt {r k S} (hS : S ⊆ P (st r) r) (hk : sa k = st r * ∏ p ∈ S, p) : (phiSeq sa k : ℝ) / sa k ≤ 2 * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  have hp := pr hS; have he := (key hS).1; have hM := Nat.zero_lt_of_lt (sg r)
  have h1 : phiSeq sa k ≤ #{m ∈ Ico 1 (1 + st r * ∏ p ∈ S, p) | (∏ p ∈ S, p).Coprime m} := by
    unfold phiSeq; rw [hk]; refine card_le_card fun m => ?_; simp only [mem_filter, mem_Icc, mem_Ico]
    refine fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, by omega⟩, Nat.coprime_of_dvd fun q hq hqe hqm => ?_⟩
    have hqS : q ∈ S := by rw [← Nat.primeFactors_prod hp]; exact Nat.mem_primeFactors.2 ⟨hq, hqe, he.ne'⟩
    have hy : st r * ∏ p ∈ S.erase q, p ∈ A := ⟨r, _, (erase_subset q S).trans hS, rfl⟩
    have hxy : st r * ∏ p ∈ S, p = q * (st r * ∏ p ∈ S.erase q, p) := by rw [← mul_prod_erase S (fun p => p) hqS]; ring
    have hck := cs k; rw [hk] at hck
    apply h3 _ (by rw [← hck]; refine Nat.count_strict_mono hy ?_; rw [hxy]; nlinarith [hq.two_le, Nat.mul_pos hM (key ((erase_subset q S).trans hS)).1])
    rw [sc hy, Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hM he)), hxy]
    exact Nat.mul_dvd_mul_right (Nat.dvd_gcd hqm (dvd_mul_right _ _)) _
  have h2 := Nat.Ico_filter_coprime_le 1 (st r * ∏ p ∈ S, p) he.ne'; rw [Nat.mul_div_cancel _ he] at h2
  have ht : (Nat.totient (∏ p ∈ S, p) : ℝ) = (∏ p ∈ S, p : ℕ) * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (∏ p ∈ S, p))
    rw [Nat.primeFactors_prod hp] at this; push_cast at this ⊢; exact this
  have h3 : (phiSeq sa k : ℝ) ≤ Nat.totient (∏ p ∈ S, p) * (st r + 1) := by exact_mod_cast h1.trans h2
  have h4 : (0 : ℝ) ≤ (∏ p ∈ S, p : ℕ) * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by rw [← ht]; positivity
  have h5 : (1 : ℝ) ≤ st r := by exact_mod_cast hM
  rw [ht] at h3; rw [hk, div_le_iff₀ (by exact_mod_cast Nat.mul_pos hM he)]; push_cast at *; nlinarith [mul_le_mul_of_nonneg_left h5 h4]

private lemma bk (r : ℕ) : ∃ N ≥ r, phiAvg sa N ≤ 1 / (r + 1) := by
  let Q := P (st r) r; let c := Nat.count (· ∈ A)
  have hT S (h : S ∈ Q.powerset) : st r * ∏ p ∈ S, p ∈ A := ⟨r, S, mem_powerset.1 h, rfl⟩
  have hc : #Q.powerset ≤ #(range (c (st (r + 1)))) :=
    card_le_card_of_injOn _ (fun S h => mem_range.2 (Nat.count_strict_mono (hT S h) (by have := Nat.mul_le_mul_left (st r) (key (mem_powerset.1 h)).2; simp only [st]; omega)))
      fun S1 h1 S2 h2 h => by
        have := congrArg sa h; rw [sc (hT S1 h1), sc (hT S2 h2)] at this
        rw [← Nat.primeFactors_prod (pr (mem_powerset.1 h1)), ← Nat.primeFactors_prod (pr (mem_powerset.1 h2)), Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt (sg r)) this]
  rw [card_powerset, card_range] at hc
  have hsum : ∑ k ∈ range (c (st (r + 1))), (phiSeq sa k : ℝ) / sa k ≤ st r + 2 * ∑ S ∈ Q.powerset, ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    rw [← sum_range_add_sum_Ico _ (Nat.count_monotone _ (sm r.le_succ)), mul_sum]
    refine add_le_add ((sum_le_card_nsmul _ _ 1 fun k _ => div_le_one_of_le₀ (by exact_mod_cast (card_filter_le _ _).trans (by simp)) (by positivity)).trans (by simpa using Nat.count_le (· ∈ A))) ?_
    refine (sum_le_sum_of_subset_of_nonneg (t := Q.powerset.image fun S => c (st r * ∏ p ∈ S, p)) ?_ fun _ _ _ => by positivity).trans
      ((sum_image_le_of_nonneg fun _ _ => by positivity).trans (sum_le_sum fun S h => rt (mem_powerset.1 h) (sc (hT S h))))
    intro k hk; rw [mem_Ico] at hk; obtain ⟨s, S, hS, hx⟩ := Nat.nth_mem_of_infinite hi k
    obtain rfl := uq hS (hx ▸ (Nat.count_le_iff_le_nth hi).1 hk.1) (hx ▸ (Nat.lt_nth_iff_count_lt hi).1 hk.2)
    exact mem_image.2 ⟨S, mem_powerset.2 hS, hx ▸ cs k⟩
  let σ := ∑ p ∈ Q, (p : ℝ)⁻¹
  have hE : ∑ S ∈ Q.powerset, ∏ p ∈ S, (1 - (p : ℝ)⁻¹) ≤ 2 ^ #Q * exp (-(σ / 2)) := by
    have := prod_add (fun p : ℕ => 1 - (p : ℝ)⁻¹) 1 Q; simp only [Pi.one_apply, prod_const_one, mul_one] at this
    calc _ = ∏ p ∈ Q, (1 - (p : ℝ)⁻¹ + 1) := this.symm
      _ ≤ ∏ p ∈ Q, (2 * exp (-((p : ℝ)⁻¹ / 2))) := prod_le_prod (fun p _ => by linarith [Nat.cast_inv_le_one (α := ℝ) p]) fun p _ => by linarith [Real.add_one_le_exp (-((p : ℝ)⁻¹ / 2))]
      _ = _ := by rw [prod_mul_distrib, prod_const, ← Real.exp_sum, sum_neg_distrib, sum_div]
  have hσ : 8 * ((r : ℝ) + 1) * ((st r : ℝ) + 1) ≤ σ := (ex _).choose_spec
  have hK : σ ≤ #Q := by simpa using sum_le_card_nsmul Q (fun p : ℕ => (p : ℝ)⁻¹) 1 fun p _ => Nat.cast_inv_le_one p
  have h2 : (#Q : ℝ) < 2 ^ #Q := by exact_mod_cast Nat.lt_two_pow_self
  have hc' : (2 : ℝ) ^ #Q ≤ c (st (r + 1)) := by exact_mod_cast hc
  have hX : exp (-(σ / 2)) * exp (σ / 2) = 1 := by rw [← Real.exp_add]; simp
  have hX1 := Real.add_one_le_exp (σ / 2); have hX0 := Real.exp_pos (-(σ / 2))
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg; have hs : (0 : ℝ) ≤ st r := (st r).cast_nonneg
  have hXr : exp (-(σ / 2)) * (r + 1) ≤ 1 / 4 := by nlinarith [mul_le_mul_of_nonneg_left hX1 hX0.le]
  refine ⟨c (st (r + 1)), by exact_mod_cast (by nlinarith : (r : ℝ) < c (st (r + 1))).le, ?_⟩
  unfold phiAvg; rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE two_pos.le))) (by positivity : (0 : ℝ) ≤ r + 1),
    mul_le_mul_of_nonneg_left hXr (by positivity : (0 : ℝ) ≤ 2 ^ #Q)]

theorem OMA.solution : type_of% @Erdos1000.erdos_1000.variants.liminf_eq_zero := by
  have h0 N : 0 ≤ phiAvg sa N := by unfold phiAvg; positivity
  refine ⟨sa, Nat.nth_strictMono hi, ?_, le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun r =>
    liminf_le_of_frequently_le (frequently_atTop.2 fun a => let ⟨N, hN, h⟩ := bk (max r a); ⟨N, by omega, h.trans (by gcongr; exact_mod_cast le_max_left r a)⟩) (isBoundedUnder_of ⟨0, h0⟩))
    (by rw [liminf_eq]; exact Real.sSup_nonneg' ⟨0, Eventually.of_forall h0, le_rfl⟩)⟩
  obtain ⟨r, S, h, e⟩ := Nat.nth_mem_of_infinite hi 0; rw [sa, e]; exact Nat.mul_pos (Nat.zero_lt_of_lt (sg r)) (key h).1

end
