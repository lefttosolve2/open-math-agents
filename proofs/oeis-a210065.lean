import OMAStatements.S_oeis_a210065

section
open Classical MeasureTheory Filter Topology PowerSeries

private noncomputable def t3 (n : ℕ) : ℤ := if n = 0 then 1 else if IsSquare n then 2 else 0
private noncomputable def p2 (n : ℕ) : ℤ := if n % 2 = 0 then t3 (n / 2) else 0
private noncomputable def iv : ℕ → ℤ
  | 0 => 1
  | n + 1 => - ∑ k : Fin (n + 1), iv k.1 * t3 (n + 1 - k.1)
private noncomputable def A (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), p2 k * iv (n - k)

private def sgn (n : ℤ) : ℝ := if n % 2 = 0 then 1 else -1
private lemma sgn_add (m n : ℤ) : sgn (m + n) = sgn m * sgn n := by unfold sgn; split_ifs <;> first | omega | norm_num
private lemma sgn_sub (m n : ℤ) : sgn (m - n) = sgn m * sgn n := by unfold sgn; split_ifs <;> first | omega | norm_num
private lemma sgn_neg (n : ℤ) : sgn (-n) = sgn n := by unfold sgn; split_ifs <;> first | omega | norm_num
private lemma sgn_2m (k : ℤ) : sgn (2 * k) = 1 := by unfold sgn; split_ifs <;> first | omega | norm_num
private lemma sgn_2m1 (k : ℤ) : sgn (2 * k + 1) = -1 := by unfold sgn; split_ifs <;> first | omega | norm_num
private lemma abs_sgn (n : ℤ) : |sgn n| = 1 := by unfold sgn; split_ifs <;> norm_num

private noncomputable def θ3 (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (n.natAbs ^ 2)
private noncomputable def θ4 (q : ℝ) : ℝ := ∑' n : ℤ, sgn n * q ^ (n.natAbs ^ 2)
private noncomputable def θo (q : ℝ) : ℝ := ∑' n : ℤ, q ^ ((2 * n + 1).natAbs ^ 2)

private def pairE : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun | Sum.inl (j, k) => (j + k, j - k) | Sum.inr (j, k) => (j + k + 1, j - k)
  invFun p := if (p.1 + p.2) % 2 = 0 then Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2) else Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv x := by rcases x with ⟨j, k⟩ | ⟨j, k⟩ <;> simp only <;> split_ifs <;> first | (congr 1; ext <;> omega) | omega
  right_inv := fun ⟨m, n⟩ => by simp only; split_ifs <;> dsimp <;> ext <;> omega

private def parE : ℤ ⊕ ℤ ≃ ℤ where
  toFun | Sum.inl k => 2 * k | Sum.inr k => 2 * k + 1
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
  left_inv x := by rcases x with k | k <;> simp only <;> split_ifs <;> first | omega | (congr 1; omega)
  right_inv n := by simp only; split_ifs <;> dsimp <;> omega

private def zpnE : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ where
  toFun | Sum.inl () => 0 | Sum.inr (Sum.inl k) => (k : ℤ) + 1 | Sum.inr (Sum.inr k) => -((k : ℤ) + 1)
  invFun n := if n = 0 then Sum.inl () else if 0 < n then Sum.inr (Sum.inl (n.natAbs - 1)) else Sum.inr (Sum.inr (n.natAbs - 1))
  left_inv x := by rcases x with ⟨⟩ | (k | k) <;> simp only <;> split_ifs <;> first | rfl | omega
  right_inv n := by simp only; split_ifs <;> dsimp <;> omega

private lemma sq_ep (j k : ℤ) : (j + k).natAbs ^ 2 + (j - k).natAbs ^ 2 = 2 * (j.natAbs ^ 2 + k.natAbs ^ 2) := by zify; simp only [sq_abs]; ring
private lemma sq_op (j k : ℤ) : 2 * ((j + k + 1).natAbs ^ 2 + (j - k).natAbs ^ 2) = (2 * j + 1).natAbs ^ 2 + (2 * k + 1).natAbs ^ 2 := by zify; simp only [sq_abs]; ring
private lemma sq_2m (k : ℤ) : (2 * k).natAbs ^ 2 = 4 * k.natAbs ^ 2 := by zify; simp only [sq_abs]; ring

private lemma sum_natAbs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : Summable (fun n : ℤ => q ^ n.natAbs) :=
  summable_int_iff_summable_nat_and_neg.2 ⟨by simpa using summable_geometric_of_lt_one hq0 hq1, by simpa using summable_geometric_of_lt_one hq0 hq1⟩

private lemma sum_θ3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : Summable (fun n : ℤ => q ^ (n.natAbs ^ 2)) :=
  (sum_natAbs hq0 hq1).of_nonneg_of_le (fun _ => pow_nonneg hq0 _) fun n => pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) _)

private lemma sum_nθ3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : Summable (fun n : ℤ => ‖q ^ (n.natAbs ^ 2)‖) := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using sum_θ3 hq0 hq1

private lemma sum_nθ4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : Summable (fun n : ℤ => ‖sgn n * q ^ (n.natAbs ^ 2)‖) := by
  convert sum_θ3 hq0 hq1 using 1; ext n; rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]

private lemma sum_θo {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : Summable (fun n : ℤ => q ^ ((2 * n + 1).natAbs ^ 2)) :=
  (sum_natAbs hq0 hq1).of_nonneg_of_le (fun _ => pow_nonneg hq0 _) fun n =>
    pow_le_pow_of_le_one hq0 hq1.le ((by omega : n.natAbs ≤ (2 * n + 1).natAbs).trans (Nat.le_self_pow (by decide) _))

private lemma sum_nθo {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : Summable (fun n : ℤ => ‖q ^ ((2 * n + 1).natAbs ^ 2)‖) := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using sum_θo hq0 hq1

private lemma tsum_equiv_sum {α β γ : Type*} (e : α ⊕ β ≃ γ) {f : γ → ℝ} (hf : Summable f) :
    ∑' c, f c = (∑' a, f (e (Sum.inl a))) + (∑' b, f (e (Sum.inr b))) := by
  rw [← e.tsum_eq f]
  have hf' := e.summable_iff.2 hf
  have hL : HasSum (fun x : α ⊕ β => match x with | Sum.inl a => f (e (Sum.inl a)) | Sum.inr _ => 0) (∑' a, f (e (Sum.inl a))) :=
    (Sum.inl_injective.hasSum_iff fun x hx => by rcases x with a | b; exact absurd ⟨a, rfl⟩ hx; rfl).1 (hf'.comp_injective Sum.inl_injective).hasSum
  have hR : HasSum (fun x : α ⊕ β => match x with | Sum.inl _ => 0 | Sum.inr b => f (e (Sum.inr b))) (∑' b, f (e (Sum.inr b))) :=
    (Sum.inr_injective.hasSum_iff fun x hx => by rcases x with a | b; rfl; exact absurd ⟨b, rfl⟩ hx).1 (hf'.comp_injective Sum.inr_injective).hasSum
  have := hL.add hR
  convert this.tsum_eq using 2; ext (a | b) <;> simp

private lemma tsum_int_even {f : ℤ → ℝ} (hf : Summable f) (he : ∀ n, f (-n) = f n) :
    ∑' n : ℤ, f n = f 0 + 2 * ∑' k : ℕ, f ((k : ℤ) + 1) := by
  rw [tsum_equiv_sum zpnE hf]
  have h0 : ∑' u : Unit, f (zpnE (Sum.inl u)) = f 0 := by rw [tsum_fintype]; simp [zpnE]
  have h1 : Summable (fun b : ℕ ⊕ ℕ => f (zpnE (Sum.inr b))) := (zpnE.summable_iff.2 hf).comp_injective Sum.inr_injective
  rw [h0, tsum_equiv_sum (Equiv.refl (ℕ ⊕ ℕ)) h1]
  have hR : (fun k : ℕ => f (zpnE (Sum.inr (Sum.inr k)))) = fun k : ℕ => f ((k : ℤ) + 1) :=
    funext fun k => by simpa [zpnE] using he ((k : ℤ) + 1)
  change f 0 + ((∑' k : ℕ, f ((k : ℤ) + 1)) + ∑' k : ℕ, f (zpnE (Sum.inr (Sum.inr k)))) = _
  rw [hR]; ring

private lemma θ3_nat {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : θ3 q = 1 + 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
  unfold θ3; rw [tsum_int_even (sum_θ3 hq0 hq1) (fun _ => by simp)]
  simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero]
  congr 2

private lemma θ4_nat {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : θ4 q = 1 + 2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by
  unfold θ4; rw [tsum_int_even (sum_nθ4 hq0 hq1).of_norm (fun _ => by simp [sgn_neg])]
  simp only [sgn, EuclideanDomain.zero_mod, ↓reduceIte, Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero, mul_one]
  congr 2

private lemma sum_sq_nat {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2)) :=
  ((summable_geometric_of_lt_one hq0 hq1).mul_left q).of_nonneg_of_le (fun _ => pow_nonneg hq0 _) fun k => by
    rw [← pow_succ']; exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) _)

private lemma tsum_sq_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : ∑' k : ℕ, q ^ ((k + 1) ^ 2) ≤ q / (1 - q) := by
  have hg := (summable_geometric_of_lt_one hq0 hq1).mul_left q
  calc ∑' k : ℕ, q ^ ((k + 1) ^ 2) ≤ ∑' k : ℕ, q * q ^ k :=
        (sum_sq_nat hq0 hq1).tsum_le_tsum (fun k => by rw [← pow_succ']; exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) _)) hg
    _ = q * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ = q / (1 - q) := by ring

private lemma one_le_θ3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 1 ≤ θ3 q := by
  have hnn : 0 ≤ ∑' k : ℕ, q ^ ((k + 1) ^ 2) := tsum_nonneg fun k => pow_nonneg hq0 _
  rw [θ3_nat hq0 hq1]; linarith

private lemma θ4_pos {q : ℝ} (hq0 : 0 ≤ q) (hq3 : q < 1 / 3) : 0 < θ4 q := by
  have hq1 : q < 1 := by linarith
  have hnorm : Summable (fun k : ℕ => ‖sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)‖) := by
    convert sum_sq_nat hq0 hq1 using 1; ext k; rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  have habs : |∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)| ≤ ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
    simpa [Real.norm_eq_abs, abs_mul, abs_sgn, abs_of_nonneg hq0] using norm_tsum_le_tsum_norm hnorm
  have hle := (abs_le.1 habs).1
  have hf : 2 * (q / (1 - q)) < 1 := by rw [mul_div_assoc', div_lt_one (by linarith)]; linarith
  rw [θ4_nat hq0 hq1]; linarith [tsum_sq_le hq0 hq1]

private lemma sum_pθ3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : Summable (fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
  simpa [pow_add] using (sum_θ3 hq0 hq1).mul_of_nonneg (sum_θ3 hq0 hq1) (fun _ => pow_nonneg hq0 _) (fun _ => pow_nonneg hq0 _)

private lemma sum_pθs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (g : ℤ × ℤ → ℤ) :
    Summable (fun p : ℤ × ℤ => sgn (g p) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
  refine Summable.of_norm ?_; convert sum_pθ3 hq0 hq1 using 1
  ext p; rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]

private lemma θ3_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : θ3 q ^ 2 = ∑' p : ℤ × ℤ, q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  rw [sq, θ3, tsum_mul_tsum_of_summable_norm (sum_nθ3 hq0 hq1) (sum_nθ3 hq0 hq1)]; congr 1; ext p; rw [pow_add]

private lemma θ4_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : θ4 q ^ 2 = ∑' p : ℤ × ℤ, sgn (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  rw [sq, θ4, tsum_mul_tsum_of_summable_norm (sum_nθ4 hq0 hq1) (sum_nθ4 hq0 hq1)]; congr 1; ext p; rw [sgn_add, pow_add]; ring

private lemma θo_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : θo q ^ 2 = ∑' p : ℤ × ℤ, q ^ ((2 * p.1 + 1).natAbs ^ 2 + (2 * p.2 + 1).natAbs ^ 2) := by
  rw [sq, θo, tsum_mul_tsum_of_summable_norm (sum_nθo hq0 hq1) (sum_nθo hq0 hq1)]; congr 1; ext p; rw [pow_add]

private lemma θ3_sq_add_θ4_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : θ3 q ^ 2 + θ4 q ^ 2 = 2 * θ3 (q ^ 2) ^ 2 := by
  rw [θ3_sq hq0 hq1, θ4_sq hq0 hq1, ← (sum_pθ3 hq0 hq1).tsum_add (sum_pθs hq0 hq1 fun p => p.1 + p.2),
    tsum_equiv_sum pairE ((sum_pθ3 hq0 hq1).add (sum_pθs hq0 hq1 fun p => p.1 + p.2))]
  have ho : (∑' p : ℤ × ℤ, (fun x : ℤ × ℤ => q ^ (x.1.natAbs ^ 2 + x.2.natAbs ^ 2) +
      sgn (x.1 + x.2) * q ^ (x.1.natAbs ^ 2 + x.2.natAbs ^ 2)) (pairE (Sum.inr p))) = 0 := by
    rw [show (fun p : ℤ × ℤ => _) = fun _ => (0 : ℝ) from funext fun ⟨j, k⟩ => by
      change q ^ ((j + k + 1).natAbs ^ 2 + (j - k).natAbs ^ 2) +
        sgn (j + k + 1 + (j - k)) * q ^ ((j + k + 1).natAbs ^ 2 + (j - k).natAbs ^ 2) = 0
      rw [show j + k + 1 + (j - k) = 2 * j + 1 by ring, sgn_2m1]; ring, tsum_zero]
  rw [ho, add_zero, θ3_sq (sq_nonneg q) (by nlinarith), ← tsum_mul_left]
  congr 1; ext ⟨j, k⟩
  change q ^ ((j + k).natAbs ^ 2 + (j - k).natAbs ^ 2) +
    sgn (j + k + (j - k)) * q ^ ((j + k).natAbs ^ 2 + (j - k).natAbs ^ 2) = _
  rw [show j + k + (j - k) = 2 * j by ring, sgn_2m, sq_ep, pow_mul]; ring

private lemma θ3_sq_sub_θ4_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : θ3 (r ^ 2) ^ 2 - θ4 (r ^ 2) ^ 2 = 2 * θo r ^ 2 := by
  have hq0 : 0 ≤ r ^ 2 := sq_nonneg r; have hq1 : r ^ 2 < 1 := by nlinarith
  rw [θ3_sq hq0 hq1, θ4_sq hq0 hq1, ← (sum_pθ3 hq0 hq1).tsum_sub (sum_pθs hq0 hq1 fun p => p.1 + p.2),
    tsum_equiv_sum pairE ((sum_pθ3 hq0 hq1).sub (sum_pθs hq0 hq1 fun p => p.1 + p.2))]
  have he : (∑' p : ℤ × ℤ, (fun x : ℤ × ℤ => (r ^ 2) ^ (x.1.natAbs ^ 2 + x.2.natAbs ^ 2) -
      sgn (x.1 + x.2) * (r ^ 2) ^ (x.1.natAbs ^ 2 + x.2.natAbs ^ 2)) (pairE (Sum.inl p))) = 0 := by
    rw [show (fun p : ℤ × ℤ => _) = fun _ => (0 : ℝ) from funext fun ⟨j, k⟩ => by
      change (r ^ 2) ^ ((j + k).natAbs ^ 2 + (j - k).natAbs ^ 2) -
        sgn (j + k + (j - k)) * (r ^ 2) ^ ((j + k).natAbs ^ 2 + (j - k).natAbs ^ 2) = 0
      rw [show j + k + (j - k) = 2 * j by ring, sgn_2m]; ring, tsum_zero]
  rw [he, zero_add, θo_sq hr0 hr1, ← tsum_mul_left]
  congr 1; ext ⟨j, k⟩
  change (r ^ 2) ^ ((j + k + 1).natAbs ^ 2 + (j - k).natAbs ^ 2) -
    sgn (j + k + 1 + (j - k)) * (r ^ 2) ^ ((j + k + 1).natAbs ^ 2 + (j - k).natAbs ^ 2) = _
  rw [show j + k + 1 + (j - k) = 2 * j + 1 by ring, sgn_2m1, ← pow_mul, sq_op]; ring

private lemma θ3_mul_θ4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : θ3 q * θ4 q = θ4 (q ^ 2) ^ 2 := by
  have h1 : θ3 q * θ4 q = ∑' p : ℤ × ℤ, sgn p.2 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    rw [θ3, θ4, tsum_mul_tsum_of_summable_norm (sum_nθ3 hq0 hq1) (sum_nθ4 hq0 hq1)]; congr 1; ext p; rw [pow_add]; ring
  have h2 : θ4 q * θ3 q = ∑' p : ℤ × ℤ, sgn p.1 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    rw [θ4, θ3, tsum_mul_tsum_of_summable_norm (sum_nθ4 hq0 hq1) (sum_nθ3 hq0 hq1)]; congr 1; ext p; rw [pow_add]; ring
  have hd : 2 * (θ3 q * θ4 q) = 2 * θ4 (q ^ 2) ^ 2 := by
    rw [show 2 * (θ3 q * θ4 q) = θ3 q * θ4 q + θ4 q * θ3 q by ring, h1, h2,
      ← (sum_pθs hq0 hq1 Prod.snd).tsum_add (sum_pθs hq0 hq1 Prod.fst),
      tsum_equiv_sum pairE ((sum_pθs hq0 hq1 Prod.snd).add (sum_pθs hq0 hq1 Prod.fst))]
    have ho : (∑' p : ℤ × ℤ, (fun x : ℤ × ℤ => sgn x.2 * q ^ (x.1.natAbs ^ 2 + x.2.natAbs ^ 2) +
        sgn x.1 * q ^ (x.1.natAbs ^ 2 + x.2.natAbs ^ 2)) (pairE (Sum.inr p))) = 0 := by
      rw [show (fun p : ℤ × ℤ => _) = fun _ => (0 : ℝ) from funext fun ⟨j, k⟩ => by
        change sgn (j - k) * q ^ ((j + k + 1).natAbs ^ 2 + (j - k).natAbs ^ 2) +
          sgn (j + k + 1) * q ^ ((j + k + 1).natAbs ^ 2 + (j - k).natAbs ^ 2) = 0
        rw [sgn_add, sgn_add, sgn_sub, show sgn 1 = -1 by simp [sgn]]; ring, tsum_zero]
    rw [ho, add_zero, θ4_sq (sq_nonneg q) (by nlinarith), ← tsum_mul_left]
    congr 1; ext ⟨j, k⟩; change sgn (j - k) * q ^ ((j + k).natAbs ^ 2 + (j - k).natAbs ^ 2) + sgn (j + k) * q ^ ((j + k).natAbs ^ 2 + (j - k).natAbs ^ 2) = _
    rw [sgn_sub, sgn_add, sq_ep, pow_mul]; ring
  linarith

private lemma θ3_exp_tsum (a : ℝ) : θ3 (Real.exp (-Real.pi * a)) = ∑' n : ℤ, Real.exp (-Real.pi * a * (n : ℝ) ^ 2) := by
  unfold θ3; congr 1; ext n; rw [← Real.exp_nat_mul]; congr 1
  rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]; ring

private lemma exp_neg_pi_lt : Real.exp (-Real.pi) < 1 / 20 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (20 : ℝ) < Real.exp 3 := by
    rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
    nlinarith [sq_nonneg (Real.exp 1 - 2.718)]
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  simpa using h3.trans (Real.exp_lt_exp.2 Real.pi_gt_three)

private lemma θ3_sq_eq_sqrt2_θ4 : θ3 (Real.exp (-Real.pi)) ^ 2 = Real.sqrt 2 * θ4 (Real.exp (-Real.pi)) ^ 2 := by
  set r := Real.exp (-Real.pi / 4)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
  have hr4 : r ^ 4 = Real.exp (-Real.pi) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hmod : 2 * θ3 ((r ^ 4) ^ 4) = θ3 r := by
    rw [show (r ^ 4) ^ 4 = Real.exp (-Real.pi * 4) by rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; ring,
      θ3_exp_tsum 4, Real.tsum_exp_neg_mul_int_sq (by norm_num : (0 : ℝ) < 4),
      show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by rw [← Real.sqrt_eq_rpow]; norm_num]
    have hrec : ∑' n : ℤ, Real.exp (-Real.pi / 4 * (n : ℝ) ^ 2) = θ3 r := by
      rw [show r = Real.exp (-Real.pi * (1 / 4)) by simp only [r]; congr 1; ring, θ3_exp_tsum]
      congr 1; ext n; congr 1; ring
    rw [hrec]; ring
  have hsplit : θ3 r = θ3 (r ^ 4) + θo r := by
    unfold θ3 θo; rw [tsum_equiv_sum parE (sum_θ3 hr0 hr1)]
    congr 2; ext k; change r ^ ((2 * k).natAbs ^ 2) = (r ^ 4) ^ (k.natAbs ^ 2); rw [sq_2m, pow_mul]
  have hadd4 : θ3 (r ^ 4) + θ4 (r ^ 4) = 2 * θ3 ((r ^ 4) ^ 4) := by
    have hq0 : 0 ≤ r ^ 4 := pow_nonneg hr0 4; have hq1 : r ^ 4 < 1 := hr4 ▸ Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
    unfold θ3 θ4; rw [← (sum_θ3 hq0 hq1).tsum_add (sum_nθ4 hq0 hq1).of_norm,
      tsum_equiv_sum parE ((sum_θ3 hq0 hq1).add (sum_nθ4 hq0 hq1).of_norm)]
    have ho : (fun k : ℤ => (r ^ 4) ^ ((parE (Sum.inr k)).natAbs ^ 2) + sgn (parE (Sum.inr k)) * (r ^ 4) ^ ((parE (Sum.inr k)).natAbs ^ 2)) = fun _ => 0 :=
      funext fun k => by change (r ^ 4) ^ _ + sgn (2 * k + 1) * (r ^ 4) ^ _ = 0; rw [sgn_2m1]; ring
    rw [ho, tsum_zero, add_zero, ← tsum_mul_left]; congr 1; ext k
    change (r ^ 4) ^ ((2 * k).natAbs ^ 2) + sgn (2 * k) * (r ^ 4) ^ ((2 * k).natAbs ^ 2) = _
    rw [sgn_2m, sq_2m, pow_mul]; ring
  have h4eq : θ4 (Real.exp (-Real.pi)) = θo r := by rw [hr4] at hsplit hadd4 hmod; linarith
  have hq0 : 0 ≤ r ^ 2 := sq_nonneg r; have hq1 : r ^ 2 < 1 := by nlinarith
  have hsum := θ3_sq_add_θ4_sq hq0 hq1; have hdiff := θ3_sq_sub_θ4_sq hr0 hr1; have hprod := θ3_mul_θ4 hq0 hq1
  rw [show (r ^ 2) ^ 2 = Real.exp (-Real.pi) by rw [← pow_mul]; exact hr4] at hsum hprod
  refine (sq_eq_sq₀ (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))).1 ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have h1 : θ4 (Real.exp (-Real.pi)) ^ 4 = θ3 (r ^ 2) ^ 2 * θ4 (r ^ 2) ^ 2 := by linear_combination (θ4 (Real.exp (-Real.pi)) ^ 2 + θ3 (r ^ 2) * θ4 (r ^ 2)) * hprod.symm
  rw [h4eq] at h1 ⊢
  have h2 : 4 * (θ3 (r ^ 2) ^ 2 * θ4 (r ^ 2) ^ 2) = (θ3 (r ^ 2) ^ 2 + θ4 (r ^ 2) ^ 2) ^ 2 - (θ3 (r ^ 2) ^ 2 - θ4 (r ^ 2) ^ 2) ^ 2 := by ring
  rw [hsum, hdiff, ← h1] at h2; linarith

private lemma t3_nn (n : ℕ) : (0 : ℤ) ≤ t3 n := by unfold t3; split_ifs <;> norm_num

private lemma hasSum_t3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : HasSum (fun n : ℕ => (t3 n : ℝ) * q ^ n) (θ3 q) := by
  have hinj : Function.Injective (fun k : ℕ => k ^ 2) := fun i j hij => Nat.mul_self_inj.1 (by simpa [sq] using hij)
  rw [← hinj.hasSum_iff fun n hn => by
    have hns : ¬ IsSquare n := fun ⟨k, hk⟩ => hn ⟨k, by rw [hk]; ring⟩
    have hn0 : n ≠ 0 := fun h => hn ⟨0, by simp [h]⟩
    simp [t3, hn0, hns]]
  rw [show ((fun n => (t3 n : ℝ) * q ^ n) ∘ fun k : ℕ => k ^ 2) = fun k => if k = 0 then 1 else 2 * q ^ (k ^ 2) from
    funext fun k => by cases k with | zero => simp [t3] | succ k => simp [t3, show IsSquare ((k + 1) ^ 2) from ⟨k + 1, by ring⟩]]
  rw [θ3_nat hq0 hq1, ← hasSum_nat_add_iff' 1]
  simpa using (sum_sq_nat hq0 hq1).hasSum.mul_left 2

private noncomputable def bMaj : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), bMaj k.1 * (t3 (n + 1 - k.1) : ℝ)

private lemma bMaj_bd (n : ℕ) : 0 ≤ bMaj n ∧ |(iv n : ℝ)| ≤ bMaj n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [bMaj, iv]
    | succ n =>
      simp only [bMaj]
      refine ⟨Finset.sum_nonneg fun (k : Fin (n + 1)) _ => mul_nonneg (ih k.1 k.2).1 (show (0 : ℝ) ≤ (t3 (n + 1 - k.1) : ℝ) by exact_mod_cast t3_nn _), ?_⟩
      simp only [bMaj, iv, Int.cast_neg, Int.cast_sum, Int.cast_mul, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have ht : (0 : ℝ) ≤ (t3 (n + 1 - k.1) : ℝ) := by exact_mod_cast t3_nn _
      rw [abs_mul, abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_right (ih k.1 k.2).2 ht

private lemma sum_norm_iv : Summable (fun n : ℕ => ‖(iv n : ℝ) * Real.exp (-Real.pi) ^ n‖) := by
  set x := Real.exp (-Real.pi)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le; have hx1 : x < 1 := exp_neg_pi_lt.trans (by norm_num)
  have hr4 := hasSum_t3 hx0 hx1
  have hsh : HasSum (fun m : ℕ => (t3 (m + 1) : ℝ) * x ^ (m + 1)) (θ3 x - 1) := by
    have h := (hasSum_nat_add_iff' 1).2 hr4
    simp only [Finset.sum_range_one, pow_zero, mul_one, show (t3 0 : ℝ) = 1 by simp [t3]] at h; exact h
  set P := θ3 x - 1
  have hP1 : P < 1 := by
    have hle : θ3 x ≤ 1 + 2 * (x / (1 - x)) := by rw [θ3_nat hx0 hx1]; linarith [tsum_sq_le hx0 hx1]
    have hf : x / (1 - x) < 1 / 19 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith [exp_neg_pi_lt]
    linarith
  have hb : Summable (fun n : ℕ => bMaj n * x ^ n) := by
    refine summable_of_sum_range_le (fun n => mul_nonneg (bMaj_bd n).1 (pow_nonneg hx0 n)) (c := (1 - P)⁻¹) fun N => ?_
    cases N with
    | zero => simpa using inv_nonneg.2 (by linarith : 0 ≤ 1 - P)
    | succ N =>
      set S := ∑ n ∈ Finset.range (N + 1), bMaj n * x ^ n
      have hS1 : S = 1 + ∑ n ∈ Finset.range N, bMaj (n + 1) * x ^ (n + 1) := by simp [S, Finset.sum_range_succ', bMaj, add_comm]
      have hd : ∑ n ∈ Finset.range N, bMaj (n + 1) * x ^ (n + 1) ≤ S * P := by
        set fB : ℕ → ℝ := fun k => bMaj k * x ^ k
        set fR : ℕ → ℝ := fun m => (t3 (m + 1) : ℝ) * x ^ (m + 1)
        have hrew : ∑ n ∈ Finset.range N, bMaj (n + 1) * x ^ (n + 1) =
            ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), fB k * fR (n - k) :=
          Finset.sum_congr rfl fun n _ => by
            simp only [bMaj]; rw [Fin.sum_univ_eq_sum_range (fun k => bMaj k * (t3 (n + 1 - k) : ℝ)), Finset.sum_mul]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkn := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
            simp only [fB, fR, show n - k + 1 = n + 1 - k by omega]
            rw [show bMaj k * x ^ k * ((t3 (n + 1 - k) : ℝ) * x ^ (n + 1 - k)) =
              bMaj k * (t3 (n + 1 - k) : ℝ) * (x ^ k * x ^ (n + 1 - k)) by ring, ← pow_add, show k + (n + 1 - k) = n + 1 by omega]
        rw [hrew]
        have hsub : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), fB k * fR (n - k) ≤
            (∑ k ∈ Finset.range (N + 1), fB k) * (∑ m ∈ Finset.range N, fR m) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_sigma']
          set Dom := (Finset.range N).sigma (fun n => Finset.range (n + 1))
          set φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
          have himg : ∑ p ∈ Dom, fB p.2 * fR (p.1 - p.2) = ∑ q ∈ Dom.image φ, fB q.1 * fR q.2 := by
            rw [Finset.sum_image]
            · rintro ⟨n1, k1⟩ h1 ⟨n2, k2⟩ h2 heq
              simp only [Dom, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h1 h2
              simp only [φ, Prod.mk.injEq] at heq
              have : k1 = k2 := heq.1
              have : n1 = n2 := by omega
              subst_vars; rfl
          rw [himg]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ =>
            mul_nonneg (mul_nonneg (bMaj_bd q.1).1 (pow_nonneg hx0 _)) (mul_nonneg (by exact_mod_cast t3_nn _) (pow_nonneg hx0 _))
          rcases Finset.mem_image.1 hq with ⟨⟨n, k⟩, hnk, rfl⟩
          simp only [Dom, Finset.mem_sigma, Finset.mem_range] at hnk; simp only [φ, Finset.mem_product, Finset.mem_range]; omega
        have hPg : ∑ m ∈ Finset.range N, fR m ≤ P := hsh.tsum_eq ▸ hsh.summable.sum_le_tsum _ fun _ _ =>
          mul_nonneg (by exact_mod_cast t3_nn _) (pow_nonneg hx0 _)
        exact hsub.trans (mul_le_mul_of_nonneg_left hPg (Finset.sum_nonneg fun k _ => mul_nonneg (bMaj_bd k).1 (pow_nonneg hx0 k)))
      rw [← one_div, le_div_iff₀ (by linarith)]; linarith
  refine hb.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 n)]; exact mul_le_mul_of_nonneg_right (bMaj_bd n).2 (pow_nonneg hx0 n)

private lemma hasSum_p2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : HasSum (fun n : ℕ => (p2 n : ℝ) * x ^ n) (θ3 (x ^ 2)) := by
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by dsimp at h; omega
  rw [← hinj.hasSum_iff fun n hn => by simp [p2, show n % 2 ≠ 0 from fun h => hn ⟨n / 2, by show 2 * (n / 2) = n; omega⟩]]
  convert hasSum_t3 (q := x ^ 2) (by positivity) (by nlinarith) using 1
  ext m; simp only [Function.comp, p2, show 2 * m % 2 = 0 by omega, ↓reduceIte, show 2 * m / 2 = m by omega, pow_mul]

private lemma a_eq (k : ℕ) : OMA.S_oeis_a210065.a k = (A k : ℚ) := by
  have ht1 : OMA.S_oeis_a210065.theta 1 = mk (fun n => (t3 n : ℚ)) := by
    ext n; simp only [OMA.S_oeis_a210065.theta, coeff_mk, t3]
    by_cases h0 : n = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0]
      have heq : (∃ m : ℕ, 0 < m ∧ n = 1 * m ^ 2) ↔ IsSquare n :=
        ⟨fun ⟨m, _, hm⟩ => ⟨m, by rw [hm]; ring⟩, fun ⟨r, hr⟩ => ⟨r, Nat.pos_of_ne_zero fun h => h0 (by simp [hr, h]), by rw [hr]; ring⟩⟩
      by_cases hs : IsSquare n
      · rw [if_pos (heq.2 hs), if_pos hs]; norm_num
      · rw [if_neg (fun h => hs (heq.1 h)), if_neg hs]; norm_num
  have ht2 : OMA.S_oeis_a210065.theta 2 = mk (fun n => (p2 n : ℚ)) := by
    ext n; simp only [OMA.S_oeis_a210065.theta, coeff_mk, p2, t3]
    by_cases h0 : n = 0
    · simp [h0]
    · rw [if_neg h0]
      by_cases he : n % 2 = 0
      · have h2 : n / 2 ≠ 0 := by omega
        have heq : (∃ m : ℕ, 0 < m ∧ n = 2 * m ^ 2) ↔ IsSquare (n / 2) :=
          ⟨fun ⟨m, _, hm⟩ => ⟨m, by rw [hm, Nat.mul_div_cancel_left _ (by norm_num), sq]⟩,
           fun ⟨r, hr⟩ => ⟨r, Nat.pos_of_ne_zero fun h => h2 (by simp [hr, h]), by rw [show n = 2 * (n / 2) by omega, hr]; ring⟩⟩
        rw [if_pos he, if_neg h2]; by_cases hs : IsSquare (n / 2) <;> simp [hs, heq]
      · rw [if_neg (fun ⟨m, _, hm⟩ => by omega), if_neg he]; norm_num
  have hinv : (OMA.S_oeis_a210065.theta 1)⁻¹ = mk (fun n => (iv n : ℚ)) := by
    symm; rw [PowerSeries.eq_inv_iff_mul_eq_one (by rw [ht1, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp [t3]), ht1]
    ext n; rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one]; simp only [coeff_mk]
    cases n with
    | zero => simp [iv, t3]
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n), Finset.sum_range_succ, Nat.sub_self, show (t3 0 : ℚ) = 1 by simp [t3], mul_one]
      simp only [iv, Int.cast_neg, Int.cast_sum, Int.cast_mul]
      rw [Fin.sum_univ_eq_sum_range (fun k => (iv k : ℚ) * (t3 (n + 1 - k) : ℚ))]; ring
  unfold OMA.S_oeis_a210065.a; rw [hinv, ht2, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk, A, Int.cast_sum, Int.cast_mul]

end

theorem OMA.solution : type_of% @OMA.S_oeis_a210065.main := by
  set x := Real.exp (-Real.pi)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le; have hx1 : x < 1 := exp_neg_pi_lt.trans (by norm_num)
  have ha_n : Summable (fun n : ℕ => ‖(iv n : ℝ) * x ^ n‖) := sum_norm_iv
  have hp := hasSum_t3 hx0 hx1
  have hp_n : Summable (fun m : ℕ => ‖(t3 m : ℝ) * x ^ m‖) := by
    convert hp.summable using 1; ext m; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by exact_mod_cast t3_nn m) (pow_nonneg hx0 m))]
  have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_n hp_n
  rw [hp.tsum_eq] at hmul
  have hin : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), ((iv k : ℝ) * x ^ k) * ((t3 (n - k) : ℝ) * x ^ (n - k))) = if n = 0 then 1 else 0 := fun n => by
    cases n with
    | zero => simp [iv, t3]
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n)]
      have hf : (∑ k ∈ Finset.range (n + 2), ((iv k : ℝ) * x ^ k) * ((t3 (n + 1 - k) : ℝ) * x ^ (n + 1 - k))) =
          (∑ k ∈ Finset.range (n + 2), (iv k : ℝ) * (t3 (n + 1 - k) : ℝ)) * x ^ (n + 1) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk => ?_
        have hkn := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        rw [show (iv k : ℝ) * x ^ k * ((t3 (n + 1 - k) : ℝ) * x ^ (n + 1 - k)) =
          (iv k : ℝ) * (t3 (n + 1 - k) : ℝ) * (x ^ k * x ^ (n + 1 - k)) by ring, ← pow_add, Nat.add_sub_of_le hkn]
      rw [hf, Finset.sum_range_succ, Nat.sub_self, show (t3 0 : ℝ) = 1 by simp [t3], mul_one]
      simp only [iv, Int.cast_neg, Int.cast_sum, Int.cast_mul]
      rw [Fin.sum_univ_eq_sum_range (fun k => (iv k : ℝ) * (t3 (n + 1 - k) : ℝ))]; ring
  simp only [hin, tsum_ite_eq] at hmul
  have h3p : 0 < θ3 x := lt_of_lt_of_le (by norm_num) (one_le_θ3 hx0 hx1)
  have hiv : (∑' k : ℕ, (iv k : ℝ) * x ^ k) = 1 / θ3 x := (eq_div_iff h3p.ne').2 hmul
  have hs := hasSum_p2 hx0 hx1
  have hs_n : Summable (fun m : ℕ => ‖(p2 m : ℝ) * x ^ m‖) :=
    hs.summable.congr fun m => by
      have h0 : (0 : ℝ) ≤ (p2 m : ℝ) := by unfold p2; split_ifs; exact_mod_cast t3_nn _; norm_num
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 m)]
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs_n ha_n
  have hps := summable_norm_sum_mul_range_of_summable_norm hs_n ha_n
  have hcf : ∀ n, (∑ k ∈ Finset.range (n + 1), ((p2 k : ℝ) * x ^ k) * ((iv (n - k) : ℝ) * x ^ (n - k))) = (A n : ℝ) * x ^ n := fun n => by
    simp only [A, Int.cast_sum, Int.cast_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk => ?_
    have hkn := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [← show x ^ k * x ^ (n - k) = x ^ n by rw [← pow_add, Nat.add_sub_of_le hkn]]; ring
  simp only [hcf] at hprod hps; rw [hs.tsum_eq, hiv] at hprod
  have hG : θ3 (x ^ 2) * (1 / θ3 x) = Real.sqrt (2 + Real.sqrt 2) / 2 := by
    have h4p : 0 < θ4 x := θ4_pos hx0 (exp_neg_pi_lt.trans (by norm_num))
    have h3p2 : 0 < θ3 (x ^ 2) := lt_of_lt_of_le (by norm_num) (one_le_θ3 (sq_nonneg x) (by nlinarith))
    have hsq2 : θ3 x ^ 2 = Real.sqrt 2 * θ4 x ^ 2 := θ3_sq_eq_sqrt2_θ4; have hadd := θ3_sq_add_θ4_sq hx0 hx1
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, div_pow, one_pow,
      show θ3 (x ^ 2) ^ 2 = θ4 x ^ 2 * (Real.sqrt 2 + 1) / 2 by nlinarith, hsq2]
    have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr0 : 0 < Real.sqrt 2 := by positivity
    field_simp; nlinarith [hr2]
  have hmain : HasSum (fun n => (A n : ℝ) * x ^ n) (Real.sqrt (2 + Real.sqrt 2) / 2) := hG ▸ hprod ▸ hps.of_norm.hasSum
  convert hmain using 1
  ext k; rw [a_eq, Rat.cast_intCast, show x ^ k = Real.exp (-((k : ℝ) * Real.pi)) by rw [← Real.exp_nat_mul]; congr 1; ring]
