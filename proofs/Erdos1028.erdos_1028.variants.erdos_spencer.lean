import FormalConjectures.ErdosProblems.«1028»

open Filter Finset
open scoped BigOperators Asymptotics

namespace OMA.E1028

private def rs (b : Bool) : ℝ := if b then 1 else -1
private def ssum {k : ℕ} (s : Fin k → Bool) : ℝ := ∑ i, rs (s i)

private lemma sum_succ (k : ℕ) (F : ℝ → ℝ) :
    (∑ s : Fin (k + 1) → Bool, F (ssum s)) = ∑ s : Fin k → Bool, (F (ssum s + 1) + F (ssum s - 1)) := by
  rw [← ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => Bool)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => by simp [ssum, Fin.sum_univ_succ, rs, sub_eq_add_neg, add_comm]

private lemma moments (k : ℕ) :
    (∑ s : Fin k → Bool, ssum s ^ 2) = (2 : ℝ) ^ k * k ∧ (∑ s : Fin k → Bool, ssum s ^ 4) ≤ 3 * (2 : ℝ) ^ k * (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp [ssum]
  | succ k ih =>
    have hc (a : ℝ) : (∑ _ : Fin k → Bool, a) = (2 : ℝ) ^ k * a := by simp
    refine ⟨?_, ?_⟩
    · rw [sum_succ k (· ^ 2)]; simp_rw [show ∀ t : ℝ, (t + 1) ^ 2 + (t - 1) ^ 2 = 2 * t ^ 2 + 2 by intro t; ring]
      rw [sum_add_distrib, ← mul_sum, ih.1, hc, pow_succ]; push_cast; ring
    · rw [sum_succ k (· ^ 4)]; simp_rw [show ∀ t : ℝ, (t + 1) ^ 4 + (t - 1) ^ 4 = 2 * t ^ 4 + 12 * t ^ 2 + 2 by intro t; ring]
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ih.1, hc, pow_succ]; push_cast
      nlinarith [ih.2, show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]

private lemma abs_sum (k : ℕ) (hk : 0 < k) : (2 : ℝ) ^ k * Real.sqrt k ≤ 8 * ∑ s : Fin k → Bool, |ssum s| := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hkr
  have hpt (t : ℝ) : 4 * (k : ℝ) * t ^ 2 ≤ 8 * (k : ℝ) * Real.sqrt k * |t| + t ^ 4 := by
    have heq := sq_abs t
    by_cases h : |t| ≤ 2 * Real.sqrt k
    · nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (abs_nonneg t)) (by positivity : 0 ≤ 4 * (k : ℝ)), sq_nonneg (t ^ 2)]
    · have : 4 * (k : ℝ) ≤ t ^ 2 := by nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 2 * Real.sqrt (k : ℝ)) (le_of_not_ge h), Real.sq_sqrt hkr.le]
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg t), show 0 ≤ 8 * (k : ℝ) * Real.sqrt k * |t| by positivity]
  have hs := sum_le_sum fun s (_ : s ∈ (univ : Finset (Fin k → Bool))) => hpt (ssum s)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, (moments k).1] at hs
  have h4 := (moments k).2
  refine (mul_le_mul_iff_right₀ (mul_pos hkr hr)).1 ?_
  rw [show (k : ℝ) * Real.sqrt k * ((2 : ℝ) ^ k * Real.sqrt k) = (2 : ℝ) ^ k * k * (Real.sqrt k) ^ 2 by ring, Real.sq_sqrt hkr.le]
  linarith only [hs, h4]

private def score {k : ℕ} (f : ℕ → ℕ → ℝ) (s : Fin k → Bool) (y : ℕ) : ℝ := ∑ i, rs (s i) * f (i.val + 1) y

private lemma exists_score (k : ℕ) (hk : 0 < k) (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (B : Finset ℕ) :
    ∃ s : Fin k → Bool, (B.card : ℝ) * Real.sqrt k ≤ 8 * ∑ y ∈ B, |score f s y| := by
  classical
  have h1 y : (∑ s : Fin k → Bool, |score f s y|) = ∑ s : Fin k → Bool, |ssum s| := by
    let fl (s : Fin k → Bool) (i : Fin k) := if f (i.val + 1) y = 1 then s i else !(s i)
    have hfl : Function.Involutive fl := fun s => funext fun i => by by_cases h : f (i.val + 1) y = 1 <;> simp [fl, h]
    refine Fintype.sum_equiv ⟨fl, fl, hfl, hfl⟩ _ _ fun s => congrArg abs <| sum_congr rfl fun i _ => ?_
    change rs (s i) * f (i.val + 1) y = rs (fl s i)
    rcases hf (i.val + 1) y with h | h <;> cases hsi : s i <;> norm_num [fl, rs, h, hsi]
  have hsum : (∑ s : Fin k → Bool, ∑ y ∈ B, |score f s y|) = (B.card : ℝ) * ∑ s : Fin k → Bool, |ssum s| := by
    rw [sum_comm]; simp_rw [h1]; simp [nsmul_eq_mul]
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin k → Bool))) univ_nonempty fun s _ => h s
  rw [← mul_sum, hsum] at hlt; simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hlt
  linarith only [hlt, mul_le_mul_of_nonneg_left (abs_sum k hk) (by positivity : (0 : ℝ) ≤ B.card)]

private def signed (f : ℕ → ℕ → ℝ) (X : Finset ℕ) : ℝ := ∑ x ∈ X, ∑ y ∈ X.filter (x < ·), f x y
private def cross (f : ℕ → ℕ → ℝ) (A B : Finset ℕ) : ℝ := ∑ y ∈ B, ∑ x ∈ A, f x y

private lemma signed_union (f : ℕ → ℕ → ℝ) (A B : Finset ℕ) (hsep : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    signed f (A ∪ B) = signed f A + signed f B + cross f A B := by
  have hdj : Disjoint A B := disjoint_left.2 fun x hx hy => (hsep x hx x hy).false
  unfold signed; rw [sum_union hdj]
  have hA : (∑ x ∈ A, ∑ y ∈ (A ∪ B).filter (x < ·), f x y) = (∑ x ∈ A, ∑ y ∈ A.filter (x < ·), f x y) + cross f A B := by
    unfold cross; rw [sum_comm (s := B), ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [filter_union, filter_eq_self.2 (hsep x hx)]; exact sum_union (hdj.mono_left (filter_subset _ _))
  have hB : (∑ x ∈ B, ∑ y ∈ (A ∪ B).filter (x < ·), f x y) = ∑ x ∈ B, ∑ y ∈ B.filter (x < ·), f x y :=
    sum_congr rfl fun x hx => by rw [filter_union, filter_eq_empty_iff.2 fun y hy hxy => (hsep y hy x hx).not_gt hxy, empty_union]
  rw [hA, hB]; abel

private lemma large_disc (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (n : ℕ) (hn : 2 ≤ n) (m : ℝ)
    (hm : ∀ X ⊆ Icc 1 n, |signed f X| ≤ m) : (n : ℝ) * Real.sqrt n ≤ 128 * m := by
  classical
  let k := n / 2; let B := Icc (k + 1) n; have hk : 0 < k := by dsimp [k]; omega
  obtain ⟨s, hs⟩ := exists_score k hk f hf B
  let e : Fin k ↪ ℕ := ⟨fun i => i.val + 1, fun _ _ h => Fin.ext (by dsimp at h; omega)⟩
  let Ap := (univ.filter fun i : Fin k => s i).map e
  let An := (univ.filter fun i : Fin k => ¬ s i).map e
  let Bp := B.filter fun y => 0 ≤ score f s y
  let Bn := B.filter fun y => ¬ 0 ≤ score f s y
  have hmap (I : Finset (Fin k)) : I.map e ⊆ Icc 1 k := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_map.1 hx; have := i.2; exact mem_Icc.2 (by change 1 ≤ i.val + 1 ∧ i.val + 1 ≤ k; omega)
  have hsep {A C} (hA : A ⊆ Icc 1 k) (hC : C ⊆ B) : ∀ x ∈ A, ∀ y ∈ C, x < y := fun _ hx _ hy => (mem_Icc.1 (hA hx)).2.trans_lt (mem_Icc.1 (hC hy)).1
  have hmem {A C} (hA : A ⊆ Icc 1 k) (hC : C ⊆ B) : A ∪ C ⊆ Icc 1 n := fun _ hx => (mem_union.1 hx).elim
    (fun h => let ⟨a, b⟩ := mem_Icc.1 (hA h); mem_Icc.2 ⟨a, b.trans (Nat.div_le_self n 2)⟩)
    (fun h => let ⟨a, b⟩ := mem_Icc.1 (hC h); mem_Icc.2 ⟨by omega, b⟩)
  have hrows C : cross f Ap C - cross f An C = ∑ y ∈ C, score f s y := by
    unfold cross; rw [← sum_sub_distrib]; refine sum_congr rfl fun y _ => ?_
    simp only [Ap, An, sum_map, sum_filter, ← sum_sub_distrib, score]
    refine sum_congr rfl fun i _ => by change (if s i then f (i.val + 1) y else 0) - (if ¬s i then f (i.val + 1) y else 0) = _; cases s i <;> simp [rs]
  have hcols : (∑ y ∈ Bp, score f s y) - (∑ y ∈ Bn, score f s y) = ∑ y ∈ B, |score f s y| := by
    simp only [Bp, Bn, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => by by_cases hy : 0 ≤ score f s y <;> simp [hy, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  have hId : signed f (Ap ∪ Bp) - signed f (Ap ∪ Bn) - signed f (An ∪ Bp) + signed f (An ∪ Bn) = ∑ y ∈ B, |score f s y| := by
    linarith only [signed_union f Ap Bp (hsep (hmap _) (filter_subset _ _)), signed_union f Ap Bn (hsep (hmap _) (filter_subset _ _)),
      signed_union f An Bp (hsep (hmap _) (filter_subset _ _)), signed_union f An Bn (hsep (hmap _) (filter_subset _ _)), hrows Bp, hrows Bn, hcols]
  have hPP := (abs_le.1 (hm (Ap ∪ Bp) (hmem (hmap _) (filter_subset _ _)))).2
  have hPN := (abs_le.1 (hm (Ap ∪ Bn) (hmem (hmap _) (filter_subset _ _)))).1
  have hNP := (abs_le.1 (hm (An ∪ Bp) (hmem (hmap _) (filter_subset _ _)))).1
  have hNN := (abs_le.1 (hm (An ∪ Bn) (hmem (hmap _) (filter_subset _ _)))).2
  have hsize : (n : ℝ) ≤ 2 * B.card := by exact_mod_cast (show n ≤ 2 * B.card by dsimp [B, k]; rw [Nat.card_Icc]; omega)
  have hsqrt : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt k :=
    (Real.sqrt_le_sqrt (by exact_mod_cast (show n ≤ 4 * k by dsimp [k]; omega) : (n : ℝ) ≤ 4 * k)).trans_eq
      (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num)
  have := mul_le_mul hsize hsqrt (Real.sqrt_nonneg _) (by positivity)
  linarith only [this, hs, hId, hPP, hPN, hNP, hNN]

end OMA.E1028

open OMA.E1028 in
theorem OMA.solution : type_of% @Erdos1028.erdos_1028.variants.erdos_spencer := by
  refine Asymptotics.IsBigO.of_bound 128 ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  obtain ⟨f, hf, hm⟩ := Nat.sInf_mem (⟨n * n, fun _ _ => 1, fun _ _ => .inl rfl, fun X hX => by
    have hcard : X.card ≤ n := by simpa [Nat.card_Icc] using card_le_card hX
    unfold Erdos1028.imbalance; rw [abs_of_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by norm_num)]
    exact (sum_le_sum (g := fun _ => (X.card : ℤ)) fun x _ => by simp only [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast card_filter_le X (x < ·)).trans
      (by simp; exact_mod_cast Nat.mul_le_mul hcard hcard)⟩ :
    {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧ ∀ X ⊆ Icc 1 n, Erdos1028.imbalance f X ≤ (m : ℤ)}.Nonempty)
  have hlarge := large_disc (fun x y => (f x y : ℝ)) (fun x y => (hf x y).imp (by simp [·]) (by simp [·])) n hn (Erdos1028.H n : ℝ) fun X hX => by
    change |∑ x ∈ X, ∑ y ∈ X.filter (x < ·), (f x y : ℝ)| ≤ _; simp only [← Int.cast_sum, ← Int.cast_abs]; exact_mod_cast hm X hX
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity : 0 < (n : ℝ)), Real.rpow_one, Real.sqrt_eq_rpow]
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (n : ℝ)), abs_of_nonneg (by positivity : 0 ≤ (Erdos1028.H n : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ)), hrpow] using hlarge
