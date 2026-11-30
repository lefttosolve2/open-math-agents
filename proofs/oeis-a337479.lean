import OMAStatements.S_oeis_a337479
/- Apache-2.0. OEIS A337479: Antti Karttunen; conjecture: Peter Munn (2020);
   statement: Sudharsan Rajendiran. Formal proof: Hermes. -/
namespace OMA.S_oeis_a337479
open Filter Finset
private theorem smul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : shift (a*b) = shift a * shift b := by
  unfold shift
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)
private theorem sp {p : ℕ} (hp : p.Prime) : shift p = nextPrime p := by
  simp [shift,hp.factorization,Finsupp.prod_single_index]
private theorem snpos (n : ℕ) : 0 < shift n := by
  unfold shift Finsupp.prod
  exact Finset.prod_pos fun p _ => pow_pos (Nat.prime_nth_prime _).pos _
private theorem nxt (i : ℕ) : nextPrime (Nat.nth Nat.Prime i) = Nat.nth Nat.Prime (i+1) := by
  unfold nextPrime Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime _), Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
private noncomputable def q (i : ℕ) := Nat.nth Nat.Prime i
private theorem unboundedProduct (k : ℕ) (C : ℝ) : ∃ r : ℕ, C ≤ ∏ i ∈ range r, (1 + 1 / (q (i+k) : ℝ)) := by
  let e : ℕ ≃ Nat.Primes := Equiv.ofBijective (fun i => ⟨q i, Nat.prime_nth_prime i⟩)
    ⟨fun i j h => (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective (congrArg Subtype.val h),
     fun p => ⟨Nat.count Nat.Prime p.val, Subtype.ext (Nat.nth_count p.property)⟩⟩
  have hns : ¬ Summable (fun i : ℕ => 1 / (q (i+k) : ℝ)) := by
    intro h
    exact Nat.Primes.not_summable_one_div (e.summable_iff.mp ((summable_nat_add_iff k).mp h))
  have ht := not_not.mp (mt (summable_iff_not_tendsto_nat_atTop_of_nonneg (f := fun i : ℕ => 1 / (q (i+k) : ℝ)) (fun _ => by positivity)).mpr hns)
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp ht C)
  refine ⟨r, (hr r le_rfl).trans ?_⟩
  suffices ∀ n, 1 + ∑ i ∈ range n, (1 / (q (i+k) : ℝ)) ≤ ∏ i ∈ range n, (1 + 1 / (q (i+k) : ℝ)) by linarith [this r]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, prod_range_succ]
    have hs : 0 ≤ ∑ i ∈ range n, (1 / (q (i+k) : ℝ)) := by positivity
    have hv : 0 ≤ 1 / (q (n+k) : ℝ) := by positivity
    nlinarith [mul_nonneg hv hs, mul_le_mul_of_nonneg_right ih hv]
open Finset
private noncomputable def A (n : ℕ) : ℝ := (ArithmeticFunction.sigma 1 n : ℝ) / n
private theorem aSum (n : ℕ) (hn : n ≠ 0) : A n = ∑ d ∈ n.divisors, (1 / (d:ℝ)) := by
  unfold A
  simp only [ArithmeticFunction.sigma_apply, pow_one, Nat.cast_sum, Finset.sum_div]
  rw [← Nat.sum_div_divisors n (fun d => (d:ℝ) / n)]
  apply sum_congr rfl
  intro d hd
  have hdp := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity)]
  field_simp
private theorem aStrict {d n : ℕ} (hd : d ∣ n) (hlt : d < n) : A d < A n := by
  have hn : n ≠ 0 := by omega
  have hd0 := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
  rw [aSum d (by omega), aSum n hn]
  have hsub : insert n d.divisors ⊆ n.divisors := Finset.insert_subset (Nat.mem_divisors_self _ hn) (Nat.divisors_subset_of_dvd hn hd)
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => 1 / (k:ℝ)) hsub (fun _ _ _ => by positivity)
  have hnot : n ∉ d.divisors := fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hd0 (Nat.dvd_of_mem_divisors h))
  rw [sum_insert hnot] at hle
  have : 0 < 1 / (n:ℝ) := by positivity
  linarith
private theorem aMul {a b : ℕ} (hc : a.Coprime b) : A (a*b) = A a * A b := by
  simp [A, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, div_mul_div_comm]
private theorem aPrime {p : ℕ} (hp : p.Prime) : A p = 1 + 1 / (p:ℝ) := by
  have := hp.pos
  simp [A, ArithmeticFunction.sigma_apply, hp.divisors, Ne.symm hp.ne_one]
  field_simp <;> ring
private theorem extractTerm {n : ℕ} (hn : 0 < n) (hc : Cond n) : ∃ t, IsTerm t ∧ t ∣ n := by
  classical
  let h : ∃ d : ℕ, d ∣ n ∧ Cond d := ⟨n, dvd_refl _, hc⟩
  obtain ⟨hd, hc'⟩ := Nat.find_spec h
  exact ⟨Nat.find h, ⟨Nat.pos_of_dvd_of_pos hd hn, hc', fun d hdt hlt c =>
    (Nat.find_min h hlt) ⟨hdt.trans hd, c⟩⟩, hd⟩
private theorem shDvd {a b : ℕ} (hb : b ≠ 0) (hd : a ∣ b) : shift a ∣ shift b := by
  obtain ⟨k, rfl⟩ := hd
  rw [smul (by grind) (by grind)]
  exact dvd_mul_right ..
private theorem shLt {a b : ℕ} (hd : a ∣ b) (hl : a < b) : shift a < shift b := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 1 := by grind
  have ha : a ≠ 0 := by grind
  have hk0 : k ≠ 0 := by grind
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd hk
  have h := Nat.le_of_dvd (snpos k) (shDvd hk0 hpk)
  rw [sp hp] at h
  have h2 := (Nat.prime_nth_prime (Nat.primeCounting p)).two_le
  change Nat.nth Nat.Prime _ ≤ shift k at h
  rw [smul ha hk0]
  nlinarith [snpos a]
private noncomputable def F (n : ℕ) := A (shift n)
private theorem condF {n : ℕ} : Cond n ↔ 2 ≤ F n := by
  unfold Cond F A
  rw [le_div_iff₀ (by exact_mod_cast snpos n)]
  norm_cast
private theorem fPos (n : ℕ) : 0 < F n := by
  unfold F
  rw [aSum _ (snpos _).ne']
  exact sum_pos' (fun _ _ => by positivity) ⟨1, Nat.one_mem_divisors.mpr (snpos _).ne', by norm_num⟩
private theorem fLt {a b : ℕ} (hd : a ∣ b) (hl : a < b) : F a < F b :=
  aStrict (shDvd (by omega) hd) (shLt hd hl)
private noncomputable def Q (k r : ℕ) := ∏ i ∈ range r, q (i+k)
private noncomputable def P (k r : ℕ) := ∏ i ∈ range r, (1 + 1 / (q (i+k+1) : ℝ))
private theorem qp (i : ℕ) : (q i).Prime := Nat.prime_nth_prime _
private theorem qPos (k r : ℕ) : 0 < Q k r := Finset.prod_pos fun _ _ => (qp _).pos
private theorem shiftQ (k r : ℕ) : shift (Q k r) = Q (k+1) r := by
  induction r with
  | zero => simp [Q,shift]
  | succ r ih =>
    have step (j : ℕ) : Q j (r+1) = Q j r * q (r+j) := prod_range_succ ..
    rw [step,step]
    rw [smul (qPos k r).ne' (qp _).ne_zero, ih, sp (qp _)]
    simp [q,nxt,Nat.add_assoc]
private theorem qND {k r : ℕ} : ¬ q (r+k) ∣ Q k r := by
  intro h
  obtain ⟨i,hi,hd⟩ := ((Nat.prime_iff.mp (qp _)).dvd_finset_prod_iff _).mp h
  have he := ((qp _).dvd_iff_eq (qp _).ne_one).mp hd
  have hh := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he
  simp only [mem_range] at hi
  omega
private theorem tailFormula {d k : ℕ} (hd : d ≠ 0) (hk : shift d ≤ k) (r : ℕ) : F (d * Q k r) = F d * P k r := by
  induction r with
  | zero => simp [Q,P]
  | succ r ih =>
    let p := q (r+k+1)
    have hp : p.Prime := qp _
    have hnd : ¬p ∣ shift d := by
      intro h
      have := Nat.le_of_dvd (snpos d) h
      have := Nat.add_two_le_nth_prime (r+k+1)
      change Nat.nth Nat.Prime _ ≤ _ at ‹p ≤ shift d›
      omega
    have hcop : (shift (d * Q k r)).Coprime p := by
      rw [smul hd (qPos ..).ne', shiftQ]
      apply Nat.Coprime.symm
      rw [hp.coprime_iff_not_dvd, hp.dvd_mul]
      exact not_or_intro hnd (by simpa [p,Nat.add_assoc] using (qND (k := k+1) (r := r)))
    have hstep : Q k (r+1) = Q k r * q (r+k) := prod_range_succ ..
    rw [hstep, ← mul_assoc]
    unfold F at ih ⊢
    rw [smul (Nat.mul_ne_zero hd (qPos ..).ne') (qp _).ne_zero, sp (qp _), show nextPrime (q (r+k)) = p from nxt _, aMul hcop, aPrime hp, ih]
    simp [P,p,mul_assoc, prod_range_succ]
private theorem finish (n : ℕ) (hn : 0 < n) : (∃ t, IsTerm t ∧ t ∣ n) ∨ Set.Infinite {t : ℕ | IsTerm t ∧ n ∣ t} := by
  classical
  by_cases hc : Cond n
  · exact Or.inl (extractTerm hn hc)
  right
  apply Set.infinite_of_forall_exists_gt
  intro B
  let D (d : ℕ) := ⌈F d / (F n - F d)⌉₊
  let k := B + shift n + n.divisors.sup D + 1
  have hk : shift n ≤ k := by dsimp [k]; omega
  have hex : ∃ r, 2 ≤ F n * P k r := by
    obtain ⟨r, hr⟩ := unboundedProduct (k+1) (2 / F n)
    refine ⟨r, ?_⟩
    apply (div_le_iff₀' (fPos n)).mp
    simpa [P,Nat.add_assoc] using hr
  let r := Nat.find hex
  have hr : 2 ≤ F n * P k r := Nat.find_spec hex
  have hcond : Cond (n * Q k r) := condF.mpr (by rwa [tailFormula hn.ne' hk])
  obtain ⟨t,ht,htd⟩ := extractTerm (Nat.mul_pos hn (qPos ..)) hcond
  obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp htd
  have hap := Nat.pos_of_dvd_of_pos ha hn
  have hbp := Nat.pos_of_dvd_of_pos hb (qPos ..)
  have hat : a = n := by
    by_contra hh
    have halt : a < n := lt_of_le_of_ne (Nat.le_of_dvd hn ha) hh
    have hgap := fLt ha halt
    have hal : shift a ≤ k := (Nat.le_of_dvd (snpos n) (shDvd hn.ne' ha)).trans hk
    have hd : t ∣ a * Q k r := hab ▸ Nat.mul_dvd_mul_left a hb
    have hbig : 2 ≤ F (a * Q k r) := (condF.mp ht.2.1).trans (by
      rcases (Nat.le_of_dvd (Nat.mul_pos hap (qPos ..)) hd).eq_or_lt with e|l
      · rw [e]
      · exact (fLt hd l).le)
    rw [tailFormula hap.ne' hal] at hbig
    have hr0 : r ≠ 0 := by
      intro e
      rw [e] at hr
      exact hc (condF.mpr (by simpa [P] using hr))
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    have hprev : F n * P k j < 2 := lt_of_not_ge (Nat.find_min hex (show j < r by omega))
    let p := q (j+k+1)
    have hpi : D a < p := by
      have := Finset.le_sup (f := D) (Nat.mem_divisors.mpr ⟨ha,hn.ne'⟩)
      have := Nat.add_two_le_nth_prime (j+k+1)
      dsimp [p,q,k] at * <;> omega
    have hratio : F a / (F n - F a) < (p:ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hpi)
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (qp _).pos
    have hcross := (div_lt_iff₀ (sub_pos.mpr hgap)).mp hratio
    have hstep : F a * (1 + 1 / (p:ℝ)) < F n := by
      rw [mul_add, mul_one, ← mul_div_assoc, mul_one]
      linarith [(div_lt_iff₀ hp0).mpr (show F a < (F n - F a) * p by linarith only [hcross, mul_comm (p:ℝ) (F n - F a) |>.le, mul_comm (p:ℝ) (F n - F a) |>.ge])]
    have hP : 0 ≤ P k j := Finset.prod_nonneg fun _ _ => by positivity
    have hrec : P k (j+1) = P k j * (1 + 1 / (p:ℝ)) := prod_range_succ ..
    rw [hj,hrec, mul_comm (P k j), ← mul_assoc] at hbig
    linarith [mul_le_mul_of_nonneg_right hstep.le hP]
  subst a
  refine ⟨t, ⟨ht,hab ▸ dvd_mul_right ..⟩, ?_⟩
  have hb1 : b ≠ 1 := by
    intro h
    simp [h] at hab
    exact hc (hab ▸ ht.2.1)
  obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd hb1
  obtain ⟨i,hi,hpi⟩ := ((Nat.prime_iff.mp hp).dvd_finset_prod_iff _).mp (hpb.trans hb)
  have he := ((qp _).dvd_iff_eq hp.ne_one).mp hpi
  have hBt : B < p := by
    have := Nat.add_two_le_nth_prime (i+k)
    dsimp [q] at he
    dsimp [k] at * <;> omega
  exact hBt.trans_le (Nat.le_of_dvd ht.1 (hpb.trans (hab ▸ dvd_mul_left ..)))
end OMA.S_oeis_a337479

theorem OMA.solution : type_of% @OMA.S_oeis_a337479.main := OMA.S_oeis_a337479.finish
