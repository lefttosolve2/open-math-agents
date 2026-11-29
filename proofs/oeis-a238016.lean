import OMAStatements.S_oeis_a238016

/-!
# The restricted partition asymptotic

Use the multiplicities of parts of sizes two and up, with the multiplicity of
one determined by the remaining sum. Quotient and remainder in each coordinate
compare the weighted count with the usual stars-and-bars count at two nearby
values. The binomial bounds give an exponential squeeze under the registered
growth assumption.
-/

namespace OMA.A238016

open Finset

abbrev Bounded (r m : ℕ) := {p : Nat.Partition m // ∀ a ∈ p.parts, a ≤ r + 1}

abbrev weight {r : ℕ} (i : Fin r) : ℕ := i.val + 2

def weightSum {r : ℕ} (x : Fin r → ℕ) : ℕ := ∑ i, x i * weight i

abbrev Weighted (r m : ℕ) := {x : Fin r → ℕ // weightSum x ≤ m}

private def size {r : ℕ} (i : Fin (r+1)) : ℕ := i.val + 1

private theorem size_injective (r : ℕ) : Function.Injective (size (r := r)) := by
  intro i j h
  apply Fin.ext
  simpa only [size, Nat.add_right_cancel_iff] using h

private theorem size_bounds {r : ℕ} (i : Fin (r+1)) : 1 ≤ size i ∧ size i ≤ r + 1 := by
  have hi := i.isLt
  unfold size
  omega

private theorem size_surj {r a : ℕ} (h₁ : 1 ≤ a) (h₂ : a ≤ r+1) :
    ∃ i : Fin (r+1), size i = a := by
  refine ⟨⟨a-1, by omega⟩, ?_⟩
  change a - 1 + 1 = a
  omega

private def counts {r m : ℕ} (p : Bounded r m) (i : Fin (r+1)) : ℕ :=
  p.val.parts.count (size i)

private theorem all_counts_sum {r m : ℕ} (p : Bounded r m) :
    (∑ i, counts p i * size i) = m := by
  let emb : Fin (r+1) ↪ ℕ := ⟨size, size_injective r⟩
  have hs : p.val.parts.toFinset ⊆ (univ : Finset (Fin (r+1))).map emb := by
    intro a ha
    have hap := Multiset.mem_toFinset.mp ha
    obtain ⟨i, hi⟩ := size_surj (r := r) (p.val.parts_pos hap) (p.property a hap)
    exact mem_map.mpr ⟨i, mem_univ _, hi⟩
  calc
    _ = ∑ a ∈ (univ : Finset (Fin (r+1))).map emb, p.val.parts.count a * a := by
      rw [sum_map]
      rfl
    _ = ∑ a ∈ p.val.parts.toFinset, p.val.parts.count a * a := by
      symm
      apply sum_subset hs
      intro a _ ha
      have hzero : p.val.parts.count a = 0 :=
        Multiset.count_eq_zero.mpr (by simpa using ha)
      simp [hzero]
    _ = m := by
      simpa [nsmul_eq_mul, p.val.parts_sum] using (Finset.sum_multiset_count p.val.parts).symm

private theorem head_and_tail {r m : ℕ} (p : Bounded r m) :
    p.val.parts.count 1 + weightSum (fun i : Fin r => counts p i.succ) = m := by
  have h := all_counts_sum p
  rw [Fin.sum_univ_succ] at h
  simpa only [counts, size, Fin.val_zero, Fin.val_succ, zero_add, Nat.mul_one, weightSum,
    weight, Nat.add_assoc] using h

private def unpack {r m : ℕ} (p : Bounded r m) : Weighted r m :=
  ⟨fun i => counts p i.succ, by
    have h := head_and_tail p
    omega⟩

private def complete {r m : ℕ} (x : Weighted r m) : Fin (r+1) → ℕ :=
  Fin.cons (m - weightSum x.val) x.val

private theorem complete_unpack {r m : ℕ} (p : Bounded r m) :
    complete (unpack p) = counts p := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change m - weightSum (fun i : Fin r => counts p i.succ) = p.val.parts.count 1
    have h := head_and_tail p
    omega
  · rfl

private def partsOf {r : ℕ} (c : Fin (r+1) → ℕ) : Multiset ℕ :=
  ∑ i, Multiset.replicate (c i) (size i)

private theorem mem_partsOf_bounds {r a : ℕ} (c : Fin (r+1) → ℕ) (h : a ∈ partsOf c) :
    1 ≤ a ∧ a ≤ r + 1 := by
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp h
  rw [Multiset.eq_of_mem_replicate hi]
  exact size_bounds i

private theorem partsOf_sum {r : ℕ} (c : Fin (r+1) → ℕ) :
    (partsOf c).sum = ∑ i, c i * size i := by
  change Multiset.sumAddMonoidHom (∑ i, Multiset.replicate (c i) (size i)) = _
  rw [map_sum]
  simp

private theorem partsOf_count {r : ℕ} (c : Fin (r+1) → ℕ) (i : Fin (r+1)) :
    (partsOf c).count (size i) = c i := by
  classical
  rw [partsOf, Multiset.count_sum', sum_eq_single i]
  · exact Multiset.count_replicate_self _ _
  · intro j _ hj
    rw [Multiset.count_replicate, if_neg (fun h => hj (size_injective r h))]
  · simp

private def pack {r m : ℕ} (x : Weighted r m) : Bounded r m := by
  let s := partsOf (complete x)
  have hsum : s.sum = m := by
    unfold s
    rw [partsOf_sum, Fin.sum_univ_succ]
    change (m - weightSum x.val) * 1 + weightSum x.val = m
    simpa only [Nat.mul_one] using Nat.sub_add_cancel x.property
  exact ⟨⟨s, fun h => (mem_partsOf_bounds (complete x) h).1, hsum⟩,
    fun _ h => (mem_partsOf_bounds (complete x) h).2⟩

def weightedEquiv (r m : ℕ) : Weighted r m ≃ Bounded r m where
  toFun := pack
  invFun := unpack
  left_inv x := by
    apply Subtype.ext
    funext i
    exact partsOf_count (complete x) i.succ
  right_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro a
    by_cases h : 1 ≤ a ∧ a ≤ r + 1
    · obtain ⟨i, hi⟩ := size_surj (r := r) h.1 h.2
      rw [← hi]
      change (partsOf (complete (unpack p))).count (size i) = p.val.parts.count (size i)
      rw [partsOf_count, complete_unpack]
      rfl
    · have hz (q : Bounded r m) : q.val.parts.count a = 0 := by
        apply Multiset.count_eq_zero.mpr
        intro ha
        exact h ⟨q.val.parts_pos ha, q.property a ha⟩
      exact (hz (pack (unpack p))).trans (hz p).symm

theorem card_weighted (r m : ℕ) :
    Nat.card (Weighted r m) = OMA.S_oeis_a238016.partitionsAtMost (r+1) m := by
  rw [Nat.card_congr (weightedEquiv r m), Nat.card_eq_fintype_card]
  rfl

end OMA.A238016

namespace OMA.A238016

open Finset

abbrev Plain (r m : ℕ) := {x : Fin r → ℕ // ∑ i, x i ≤ m}

private def insertSlack (r m : ℕ) : Plain r m ≃ {x : Fin (r+1) → ℕ // ∑ i, x i = m} where
  toFun x := ⟨Fin.cons (m - ∑ i, x.val i) x.val, by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact Nat.sub_add_cancel x.property⟩
  invFun x := ⟨fun i => x.val i.succ, by
    change (∑ i : Fin r, x.val i.succ) ≤ m
    have h := x.property
    rw [Fin.sum_univ_succ] at h
    omega⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp
  right_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      have h := x.property
      rw [Fin.sum_univ_succ] at h
      omega
    · simp

private noncomputable def plainEquiv (r m : ℕ) : Plain r m ≃ Sym (Fin (r+1)) m :=
  (insertSlack r m).trans (Sym.equivNatSumOfFintype (Fin (r+1)) m).symm

private theorem card_plain (r m : ℕ) : Nat.card (Plain r m) = (m+r).choose r := by
  rw [Nat.card_congr (plainEquiv r m), Sym.natCard_sym_eq_choose, Nat.card_fin]
  rw [show r+1+m-1 = m+r by omega]
  exact (Nat.choose_symm_of_eq_add (a := m) (b := r) rfl)

abbrev Residues (r : ℕ) := (i : Fin r) → Fin (weight i)

private theorem card_residues (r : ℕ) : Nat.card (Residues r) = (r+1).factorial := by
  rw [Nat.card_pi]
  simp only [Nat.card_fin]
  have h : (∏ i : Fin (r+1), (i.val+1)) = (r+1).factorial := by
    exact (Fin.prod_univ_eq_prod_range (fun i : ℕ => i+1) (r+1)).trans
      (prod_range_add_one_eq_factorial _)
  rw [Fin.prod_univ_succ] at h
  simpa only [weight, Fin.val_zero, Fin.val_succ, zero_add, one_mul, Nat.add_assoc] using h

/-- The entry in a box of side `weight i` is specified by a quotient and a remainder. -/
private def boxes (r : ℕ) : ((Fin r → ℕ) × Residues r) ≃ (Fin r → ℕ) where
  toFun x i := (Nat.divModEquiv (weight i)).symm (x.1 i, x.2 i)
  invFun y := (fun i => (Nat.divModEquiv (weight i) (y i)).1,
    fun i => (Nat.divModEquiv (weight i) (y i)).2)
  left_inv x := by
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst ((Nat.divModEquiv (weight i)).apply_symm_apply (x.1 i, x.2 i))
    · funext i
      exact congrArg Prod.snd ((Nat.divModEquiv (weight i)).apply_symm_apply (x.1 i, x.2 i))
  right_inv y := by
    funext i
    exact (Nat.divModEquiv (weight i)).symm_apply_apply (y i)

private def compress (r m : ℕ) (x : Plain r m) : Weighted r m × Residues r := by
  let p := (boxes r).symm x.val
  refine (⟨p.1, ?_⟩, p.2)
  refine (sum_le_sum (fun i _ => ?_)).trans x.property
  change (x.val i / weight i) * weight i ≤ x.val i
  exact Nat.div_mul_le_self _ _

private theorem compress_injective (r m : ℕ) : Function.Injective (compress r m) := by
  intro x y h
  apply Subtype.ext
  apply (boxes r).symm.injective
  exact Prod.ext (congrArg (fun p : Weighted r m × Residues r => p.1.val) h)
    (congrArg (fun p : Weighted r m × Residues r => p.2) h)

private def expand (r m : ℕ) (x : Weighted r m × Residues r) : Plain r (m+(r+1)^2) := by
  refine ⟨boxes r (x.1.val, x.2), ?_⟩
  have hr : (∑ i : Fin r, (x.2 i).val) ≤ (r+1)^2 := by
    calc
      _ ≤ (∑ _ : Fin r, (r+1)) := sum_le_sum fun i _ => by
        have h := (x.2 i).isLt
        change (x.2 i).val < i.val+2 at h
        have hi := i.isLt
        omega
      _ = r*(r+1) := by simp
      _ ≤ (r+1)^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ (Nat.le_succ r)
  change (∑ i : Fin r, (x.1.val i * weight i + (x.2 i).val)) ≤ m + (r+1)^2
  rw [sum_add_distrib]
  exact Nat.add_le_add x.1.property hr

private theorem expand_injective (r m : ℕ) : Function.Injective (expand r m) := by
  intro x y h
  have e := (boxes r).injective (congrArg Subtype.val h)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e))
    (congrArg (fun p : (Fin r → ℕ) × Residues r => p.2) e)

/-- Counting the remainder vectors puts the scaled partition count between two binomial
coefficients with top indices differing by at most the square of the part bound. -/
theorem partition_sandwich (r m : ℕ) :
    (m+r).choose r ≤ OMA.S_oeis_a238016.partitionsAtMost (r+1) m * (r+1).factorial ∧
    OMA.S_oeis_a238016.partitionsAtMost (r+1) m * (r+1).factorial ≤ (m+(r+1)^2+r).choose r := by
  let _ : Finite (Weighted r m) := Finite.of_equiv _ (weightedEquiv r m).symm
  let _ : Finite (Plain r (m+(r+1)^2)) := Finite.of_equiv _ (plainEquiv r (m+(r+1)^2)).symm
  have h₁ := Nat.card_le_card_of_injective (compress r m) (compress_injective r m)
  have h₂ := Nat.card_le_card_of_injective (expand r m) (expand_injective r m)
  exact ⟨by simpa only [card_plain, Nat.card_prod, card_weighted, card_residues] using h₁,
    by simpa only [card_plain, Nat.card_prod, card_weighted, card_residues] using h₂⟩

end OMA.A238016

namespace OMA.A238016

open Filter Topology
open OMA.S_oeis_a238016

private noncomputable def ratio (n m : ℕ) : ℝ :=
  (partitionsAtMost n m : ℝ) /
    ((m : ℝ)^(n-1) / ((n.factorial : ℝ) * ((n-1).factorial : ℝ)))

private theorem ratio_bounds {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    1 ≤ ratio n m ∧ ratio n m ≤ (1 + 2*(n : ℝ)^2/(m : ℝ))^(n-1) := by
  cases n with
  | zero => omega
  | succ r =>
    let p : ℝ := partitionsAtMost (r+1) m
    let d : ℝ := (r+1).factorial
    let e : ℝ := r.factorial
    let b : ℝ := m
    let u : ℝ := ((r+1 : ℕ) : ℝ)
    have hb : 0 < b := by
      change 0 < (m : ℝ)
      exact_mod_cast hm
    have he : 0 < e := by dsimp [e]; positivity
    have hbpow : 0 < b^r := pow_pos hb r
    have hlo : ((m+r).choose r : ℝ) ≤ p*d := by
      dsimp only [p, d]
      exact_mod_cast (partition_sandwich r m).1
    have hhi : p*d ≤ ((m+(r+1)^2+r).choose r : ℝ) := by
      dsimp only [p, d]
      exact_mod_cast (partition_sandwich r m).2
    have hBinLow : b^r / e ≤ ((m+r).choose r : ℝ) := by
      have h := Nat.pow_le_choose (α := ℝ) r (m+r)
      rw [show m+r+1-r = m+1 by omega] at h
      refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hb.le ?_ r) he.le).trans h
      change (m : ℝ) ≤ ((m+1 : ℕ) : ℝ)
      exact_mod_cast Nat.le_succ m
    have hr : (r : ℝ) ≤ u^2 := by
      dsimp [u]
      push_cast
      nlinarith [sq_nonneg (r : ℝ)]
    have hIdx : ((m+(r+1)^2+r : ℕ) : ℝ) ≤ b + 2*u^2 := by
      change ((m+(r+1)^2+r : ℕ) : ℝ) ≤ (m : ℝ) + 2*u^2
      push_cast
      have hu : (r : ℝ) + 1 = u := by simp [u]
      rw [hu]
      linarith only [hr]
    have hBinHigh : ((m+(r+1)^2+r).choose r : ℝ) ≤ (b+2*u^2)^r / e :=
      (Nat.choose_le_pow_div (α := ℝ) r (m+(r+1)^2+r)).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hIdx r) he.le)
    have hEq : ratio (r+1) m = p*d*e / b^r := by
      unfold ratio
      rw [Nat.add_sub_cancel]
      change p / (b^r/(d*e)) = p*d*e / b^r
      rw [div_div_eq_mul_div, mul_assoc]
    rw [hEq]
    constructor
    · apply (le_div_iff₀ hbpow).mpr
      simpa only [one_mul] using (div_le_iff₀ he).mp (hBinLow.trans hlo)
    · calc
        p*d*e / b^r ≤ (b+2*u^2)^r / b^r :=
          div_le_div_of_nonneg_right ((le_div_iff₀ he).mp (hhi.trans hBinHigh)) hbpow.le
        _ = (1+2*u^2/b)^r := by
          rw [← div_pow, add_div, div_self hb.ne']
        _ = _ := rfl

private theorem near_one {c : ℝ} (hc : 0 < c) {n m : ℕ}
    (hn : 0 < n) (hm : c*(n : ℝ)^4 ≤ (m : ℝ)) :
    1 ≤ ratio n m ∧ ratio n m ≤ Real.exp ((2/c)*(n : ℝ)⁻¹) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmR : 0 < (m : ℝ) := (mul_pos hc (pow_pos hnR 4)).trans_le hm
  have hmN : 0 < m := by exact_mod_cast hmR
  refine ⟨(ratio_bounds hn hmN).1, ?_⟩
  let x : ℝ := 2*(n : ℝ)^2 / (m : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx2 : (n : ℝ)*x ≤ 2/(c*(n : ℝ)) := by
    dsimp only [x]
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hmR (mul_pos hc hnR)).mpr
    calc
      (n : ℝ)*(2*(n : ℝ)^2)*(c*(n : ℝ)) = 2*(c*(n : ℝ)^4) := by ring
      _ ≤ 2*(m : ℝ) := mul_le_mul_of_nonneg_left hm (by norm_num)
  calc
    ratio n m ≤ (1+x)^(n-1) := (ratio_bounds hn hmN).2
    _ ≤ (Real.exp x)^(n-1) :=
      pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp x) _
    _ = Real.exp (((n-1 : ℕ) : ℝ)*x) := (Real.exp_nat_mul x _).symm
    _ ≤ Real.exp (2/(c*(n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hx).trans hx2
    _ = _ := by rw [div_mul_eq_div_div, div_eq_mul_inv (2/c)]

theorem restricted_asymptotic (f : ℕ → ℕ)
    (hf : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c * (n : ℝ)^4 ≤ (f n : ℝ)) :
    Tendsto (fun n => ratio n (f n)) atTop (𝓝 1) := by
  obtain ⟨c, hc, N, hN⟩ := hf
  have hne : ∀ᶠ n : ℕ in atTop,
      1 ≤ ratio n (f n) ∧ ratio n (f n) ≤ Real.exp ((2/c)*(n : ℝ)⁻¹) := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop N] with n hn hn'
    exact near_one hc hn (hN n hn')
  have hconst : Tendsto (fun n : ℕ => (2/c)*(n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2/c)
  have hexp : Tendsto (fun n : ℕ => Real.exp ((2/c)*(n : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hconst
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (hne.mono fun _ h => h.1) (hne.mono fun _ h => h.2)

end OMA.A238016

theorem OMA.solution : type_of% @OMA.S_oeis_a238016.main :=
  OMA.A238016.restricted_asymptotic
