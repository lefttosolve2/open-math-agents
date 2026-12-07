import FormalConjectures.ErdosProblems.«1213»

namespace OMA.E1213

open Finset

lemma cross (w : ℕ → ℕ) (m D Y : ℕ) (hmono : ∀ j < m, w j < w (j + 1))
    (hstep : ∀ j < m, w (j + 1) ≤ w j + D) (h0 : w 0 ≤ Y) (hm : 2 * Y < w m) :
    ∃ j1 j2, j1 ≤ j2 ∧ j2 ≤ m ∧ Y < D * (j2 - j1 + 1) ∧ ∀ j, j1 ≤ j → j < j2 → Y < w j ∧ w j ≤ 2 * Y := by
  classical
  have hmon t i (hi : i + t ≤ m) : w i ≤ w (i + t) := by
    induction t with | zero => simp | succ t ih => have := ih (by omega); have := hmono (i + t) (by omega); rw [show i + (t + 1) = i + t + 1 by omega]; omega
  have hgrow t i (hi : i + t ≤ m) : w (i + t) ≤ w i + D * t := by
    induction t with | zero => simp | succ t ih => have := ih (by omega); have := hstep (i + t) (by omega); rw [show i + (t + 1) = i + t + 1 by omega, Nat.mul_succ]; omega
  have hex2 : ∃ j, 2 * Y < w j ∧ j ≤ m := ⟨m, hm, le_rfl⟩
  set j2 := Nat.find hex2; have hj2 : 2 * Y < w j2 ∧ j2 ≤ m := Nat.find_spec hex2
  have hex1 : ∃ j, Y < w j ∧ j ≤ j2 := ⟨j2, by omega, le_rfl⟩
  set j1 := Nat.find hex1; have hj1 : Y < w j1 ∧ j1 ≤ j2 := Nat.find_spec hex1
  have hj1p : 1 ≤ j1 := by_contra fun h => by
    have : j1 = 0 := by omega
    rw [this] at hj1; omega
  have hprev : w (j1 - 1) ≤ Y := by_contra fun h => Nat.find_min hex1 (m := j1 - 1) (by omega) ⟨by omega, by omega⟩
  have hbig := hgrow (j2 - (j1 - 1)) (j1 - 1) (by omega)
  rw [show j1 - 1 + (j2 - (j1 - 1)) = j2 by omega, show j2 - (j1 - 1) = j2 - j1 + 1 by omega] at hbig
  refine ⟨j1, j2, hj1.2, hj2.2, by omega, fun j h1 h2 => ?_⟩
  have hm1 := hmon (j - j1) j1 (by omega); rw [show j1 + (j - j1) = j by omega] at hm1
  exact ⟨by omega, by_contra fun h => Nat.find_min hex2 h2 ⟨by omega, by omega⟩⟩

def P (A : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, A i

end OMA.E1213

open Finset OMA.E1213 in
theorem OMA.solution : type_of% @Erdos1213.erdos_1213.variants.hegyvari := by
  refine ⟨1000, by norm_num, fun a K ha hK s A hs hA0 hmono hgap hbig => by_contra fun hno => ?_⟩
  have hlt i j (hij : i < j) (hj : j < s) : A i < A j := hmono (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hj) hij
  have hstepA t i (hi : i + t < s) : A (i + t) ≤ A i + K * t := by
    induction t with | zero => simp | succ t ih =>
      have := ih (by omega); have := hgap (i + t) (by omega); have := hlt (i + t) (i + t + 1) (by omega) (by omega)
      rw [show i + (t + 1) = i + t + 1 by omega, Nat.mul_succ]; omega
  have hAle i (hi : i < s) : A i ≤ a + K * i := by simpa [hA0] using hstepA i 0 (by omega)
  let M : ℕ := ⌈Real.exp ((K : ℝ) + 2)⌉₊; let Y : ℕ := M * (a + K * M)
  have hM1 : 1 ≤ M := Nat.ceil_pos.2 (Real.exp_pos _)
  have hKM : K * M ≤ Y := (Nat.le_mul_of_pos_left _ hM1).trans (Nat.mul_le_mul_left _ (by omega))
  have hYbig : 2 * Y < A (s - 1) := by
    let E := Real.exp ((K : ℝ) + 2); have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    have hMle : (M : ℝ) ≤ 2 * E := by linarith [Nat.ceil_lt_add_one (Real.exp_pos ((K : ℝ) + 2)).le]
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hKe : (K : ℝ) ≤ Real.exp K := by linarith [Real.add_one_le_exp (K : ℝ)]
    have hEE : E * E = Real.exp 4 * Real.exp (2 * K) := by dsimp [E]; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have he4 : Real.exp 4 < 81 := by
      rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      exact (pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3) (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
    have h3K : Real.exp K * Real.exp (2 * K) ≤ Real.exp (1000 * K) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have hY : ((2 * Y : ℕ) : ℝ) ≤ 1000 * a * Real.exp (1000 * K) := by
      dsimp only [Y]; push_cast
      have s1 : 2 * (M : ℝ) * (a + K * M) ≤ 2 * (2 * E) * (a + K * (2 * E)) := by gcongr
      have s2 : 2 * (2 * E) * ((a : ℝ) + K * (2 * E)) ≤ 12 * K * a * (E * E) := by
        nlinarith [mul_le_mul hK1 hE1 zero_le_one (by positivity : (0 : ℝ) ≤ K), mul_nonneg (by positivity : (0 : ℝ) ≤ K * a) (sub_nonneg.2 hE1),
          mul_nonneg (by positivity : (0 : ℝ) ≤ E) (sub_nonneg.2 ha1), mul_nonneg (by positivity : (0 : ℝ) ≤ K * E) (by positivity : (0 : ℝ) ≤ E),
          mul_nonneg (by positivity : (0 : ℝ) ≤ E) (sub_nonneg.2 hK1)]
      have h1 : (K : ℝ) * Real.exp (2 * K) ≤ Real.exp (1000 * K) := by nlinarith [mul_le_mul_of_nonneg_right hKe (Real.exp_pos (2 * (K : ℝ))).le]
      have s3 : 12 * (K : ℝ) * a * (E * E) ≤ 1000 * a * Real.exp (1000 * K) := by
        rw [hEE]; nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 12 * a),
          mul_le_mul_of_nonneg_left he4.le (by positivity : (0 : ℝ) ≤ 12 * a * (K * Real.exp (2 * K))),
          (Real.exp_pos 4).le, show 0 ≤ (a : ℝ) * (K * Real.exp (2 * K)) by positivity]
      linarith
    exact_mod_cast hY.trans_lt hbig
  have hsM : M + 1 < s := by
    have := hAle (s - 1) (by omega); have : a ≤ Y := (Nat.le_mul_of_pos_left a hM1).trans (Nat.mul_le_mul_left _ (by omega))
    have := Nat.lt_of_mul_lt_mul_left (show K * M < K * (s - 1) by omega); omega
  have hPsucc n : P A (n + 1) = P A n + A n := by simp [P, sum_range_succ]
  have hPmono {m n} (h : m ≤ n) : P A m ≤ P A n := sum_le_sum_of_subset (range_subset_range.2 h)
  let F (q : ℕ × ℕ) : ℕ := P A (q.2 + q.1) - P A q.2
  let T := ((Icc 1 M) ×ˢ (range s)).filter fun q => q.2 + q.1 ≤ s ∧ Y < F q ∧ F q ≤ 2 * Y
  let TL L := (range s).filter fun u => u + L ≤ s ∧ Y < F (L, u) ∧ F (L, u) ≤ 2 * Y
  have hcardT : T.card ≤ Y := by
    have := card_le_card_of_injOn F (s := T) (t := Ioc Y (2 * Y))
      (fun q hq => by simp only [T, mem_coe, mem_filter] at hq; exact mem_coe.2 (mem_Ioc.2 ⟨hq.2.2.1, hq.2.2.2⟩))
      fun q hq q' hq' h => by
        simp only [T, mem_coe, mem_filter, mem_product, mem_Icc] at hq hq'
        by_contra hne; refine hno ⟨q.2, q.2 + q.1, q'.2, q'.2 + q'.1, by omega, hq.2.1, by omega, hq'.2.1, fun e => hne (Prod.ext (by simp at e; omega) (by simp at e; omega)), ?_⟩
        have e1 := sum_range_add_sum_Ico A (show q.2 ≤ q.2 + q.1 by omega)
        have e2 := sum_range_add_sum_Ico A (show q'.2 ≤ q'.2 + q'.1 by omega)
        dsimp [F, P] at h; omega
    rwa [Nat.card_Ioc, show 2 * Y - Y = Y by omega] at this
  have hper L (hL : L ∈ Icc 1 M) : Y < K * L * ((TL L).card + 1) := by
    rw [mem_Icc] at hL; let w j := P A (j + L) - P A j
    have hwmono j (hj : j < s - L) : w j < w (j + 1) := by
      have := hPsucc j; have := hPsucc (j + L); have := hPmono (show j ≤ j + L by omega); have := hlt j (j + L) (by omega) (by omega)
      dsimp [w]; rw [show j + 1 + L = j + L + 1 by omega]; omega
    have hwstep j (hj : j < s - L) : w (j + 1) ≤ w j + K * L := by
      have := hPsucc j; have := hPsucc (j + L); have := hPmono (show j ≤ j + L by omega)
      have := hstepA L j (by omega); have := hlt j (j + L) (by omega) (by omega)
      dsimp [w]; rw [show j + 1 + L = j + L + 1 by omega]; omega
    have hw0 : w 0 ≤ Y := by
      have : P A L ≤ L * (a + K * L) := (sum_le_sum (g := fun _ => a + K * L) fun i hi => by
        have := hAle i (by rw [mem_range] at hi; omega); have := Nat.mul_le_mul_left K (mem_range.1 hi).le; omega).trans_eq (by simp)
      have : L * (a + K * L) ≤ Y := Nat.mul_le_mul hL.2 (by have := Nat.mul_le_mul_left K hL.2; omega)
      have : P A 0 = 0 := by simp [P]
      dsimp [w]; rw [zero_add]; omega
    have hwm : 2 * Y < w (s - L) := by
      have e1 := hPsucc (s - 1); rw [show s - 1 + 1 = s by omega] at e1
      have := hPmono (show s - L ≤ s - 1 by omega); dsimp [w]; rw [show s - L + L = s by omega]; omega
    obtain ⟨j1, j2, h12, h2m, hY, hrange⟩ := cross w (s - L) (K * L) Y hwmono hwstep hw0 hwm
    have hc := card_le_card (show Ico j1 j2 ⊆ TL L from fun j hj => by
      rw [mem_Ico] at hj; have := hrange j hj.1 hj.2; simp only [TL, mem_filter, mem_range, F]; exact ⟨by omega, by omega, this⟩)
    rw [Nat.card_Ico] at hc; exact hY.trans_le (Nat.mul_le_mul_left _ (by omega))
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hsum := sum_lt_sum_of_nonempty (s := Icc 1 M) (f := fun L : ℕ => (Y : ℝ) * (L : ℝ)⁻¹)
    (g := fun L : ℕ => (K : ℝ) * (((TL L).card : ℝ) + 1)) ⟨1, by simp [hM1]⟩ fun L hL => by
    have hL1 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by have := (mem_Icc.1 hL).1; omega)
    have : (Y : ℝ) < K * L * (((TL L).card : ℝ) + 1) := by exact_mod_cast hper L hL
    rw [mul_inv_lt_iff₀ hL1]; nlinarith
  rw [← mul_sum, ← mul_sum, sum_add_distrib, show (∑ L ∈ Icc 1 M, ((L : ℝ))⁻¹) = harmonic M by rw [harmonic_eq_sum_Icc]; push_cast; rfl] at hsum
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at hsum
  have hlog : (K : ℝ) + 2 ≤ harmonic M := by
    have h3 : (K : ℝ) + 2 ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
      rw [← Real.log_exp ((K : ℝ) + 2)]; exact Real.log_le_log (Real.exp_pos _) (by push_cast; linarith [Nat.le_ceil (Real.exp ((K : ℝ) + 2))])
    linarith [log_add_one_le_harmonic M]
  have hcount : (∑ L ∈ Icc 1 M, ((TL L).card : ℝ)) ≤ Y := by
    have : ((∑ L ∈ Icc 1 M, (TL L).card : ℕ) : ℝ) ≤ Y := by rw [← show T.card = ∑ L ∈ Icc 1 M, (TL L).card by simp only [T, TL, card_filter, sum_product]]; exact_mod_cast hcardT
    simpa using this
  nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ Y),
    mul_le_mul_of_nonneg_left hcount hK0.le, show (K : ℝ) * M ≤ Y by exact_mod_cast hKM]
