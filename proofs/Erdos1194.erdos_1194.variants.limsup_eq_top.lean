import FormalConjectures.ErdosProblems.«1194»

open Finset in
theorem OMA.solution : type_of% @Erdos1194.erdos_1194.variants.limsup_eq_top := by
  classical
  intro A hA C
  by_contra hcon
  unfold Erdos1194.HasLargeElement at hcon
  rw [Filter.not_frequently, Filter.eventually_atTop] at hcon
  obtain ⟨n0, hn0⟩ := hcon
  obtain ⟨K0, hK0⟩ := exists_nat_ge C
  choose! f hf using fun d (hd : 0 < d) => hA.exists_isLargerElement hd
  obtain ⟨K, hKdef⟩ : ∃ K, K = K0 + 1 + ∑ d ∈ range n0, f d := ⟨_, rfl⟩
  have hsurj (n) (hn : 0 < n) : ∃ a ∈ A, ∃ b ∈ A, a = b + n :=
    let ⟨ha, b, hb, hab⟩ := hf n hn; ⟨f n, ha, b, hb, hab⟩
  have hK (a) (ha : a ∈ A) (b) (hb : b ∈ A) (hba : b < a) : a < K * (a - b) := by
    have hp : 0 < a - b := by omega
    have hL : Erdos1194.IsLargerElement A (a - b) a := ⟨ha, b, hb, by omega⟩
    by_cases hlt : a - b < n0
    · have := Erdos1194.IsLargerElement.unique hA hp hL (hf _ hp)
      have := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.2 hlt)
      have := Nat.mul_le_mul_left K hp; omega
    · have h2 : (a : ℝ) < C * (a - b : ℕ) := by_contra fun h => hn0 _ (by omega) ⟨a, hL, not_lt.1 h⟩
      have h4 : (a : ℝ) < (K0 * (a - b) : ℕ) := by
        rw [Nat.cast_mul]; linarith [mul_le_mul_of_nonneg_right hK0 (Nat.cast_nonneg (a - b))]
      exact (mod_cast h4 : a < K0 * (a - b)).trans_le (Nat.mul_le_mul_right _ (by omega))
  have c3 (J) (hJ : 10 ≤ J) : J ^ 3 ≤ 2 ^ J := by
    induction J, hJ using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ 2 n]; nlinarith [Nat.mul_le_mul_right (n * n) hn, Nat.mul_le_mul_right n hn]
  have hwin (y) (hy : 0 < y) : ((Ioc y (2 * y)).filter (· ∈ A)).card ≤ K + 1 := by
    have key {a b} (ha : a ∈ A) (hb : b ∈ A) (hyb : y < b) (hba : b < a) : K * a / y ≠ K * b / y := fun heq => by
      have := hK a ha b hb hba; have := Nat.div_mul_le_self (K * b) y; have := Nat.lt_div_mul_add (a := K * a) hy
      rw [heq, Nat.mul_sub] at *; omega
    have := card_le_card_of_injOn (K * · / y) (t := Icc K (2 * K)) (s := (Ioc y (2 * y)).filter (· ∈ A))
      (fun a ha => by
        simp only [coe_filter, mem_Ioc, Set.mem_ofPred_eq, coe_Icc, Set.mem_Icc] at *
        exact ⟨(Nat.le_div_iff_mul_le hy).2 (by nlinarith), Nat.div_le_of_le_mul (by nlinarith)⟩)
      fun a ha b hb heq => by
        simp only [coe_filter, mem_Ioc, Set.mem_ofPred_eq] at ha hb
        exact le_antisymm (not_lt.1 fun h => key ha.2 hb.2 hb.1.1 h heq)
          (not_lt.1 fun h => key hb.2 ha.2 ha.1.1 h heq.symm)
    rw [Nat.card_Icc] at this; omega
  have hG (j : ℕ) : ((range (2 ^ j + 1)).filter (· ∈ A)).card ≤ 2 + j * (K + 1) := by
    induction j with
    | zero => simpa using card_filter_le (range 2) (· ∈ A)
    | succ j ih =>
      have hsub : (range (2 ^ (j + 1) + 1)).filter (· ∈ A) ⊆
          (range (2 ^ j + 1)).filter (· ∈ A) ∪ (Ioc (2 ^ j) (2 * 2 ^ j)).filter (· ∈ A) := fun a ha => by
        simp only [mem_filter, mem_range, mem_union, mem_Ioc] at ha ⊢
        rw [pow_succ' 2 j] at ha
        exact if h : a ≤ 2 ^ j then .inl ⟨by omega, ha.2⟩ else .inr ⟨⟨by omega, by omega⟩, ha.2⟩
      have := (card_le_card hsub).trans (card_union_le _ _)
      have := hwin (2 ^ j) (by positivity); nlinarith
  obtain ⟨J, hJdef⟩ : ∃ J, J = 2 * (K + 1) * (2 * (K + 1)) + K + 12 := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S, S = (range (2 ^ (J + K) + 1)).filter (· ∈ A) := ⟨_, rfl⟩
  have hcov : Icc 1 (2 ^ J) ⊆ (S ×ˢ S).image fun p : ℕ × ℕ => p.1 - p.2 := fun n hn => by
    rw [mem_Icc] at hn; obtain ⟨a, ha, b, hb, hab⟩ := hsurj n hn.1
    have h1 := hK a ha b hb (by omega)
    rw [show a - b = n by omega] at h1
    have h4 := Nat.mul_lt_mul_of_pos_right K.lt_two_pow_self (show 0 < 2 ^ J by positivity)
    have := Nat.mul_le_mul_left K hn.2
    have : 2 ^ (J + K) = 2 ^ K * 2 ^ J := by rw [pow_add, mul_comm]
    refine mem_image.2 ⟨(a, b), ?_, by omega⟩
    rw [hSdef]; simp only [mem_product, mem_filter, mem_range]
    exact ⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩
  have hcard : 2 ^ J ≤ S.card * S.card := by
    simpa [card_product] using (card_le_card hcov).trans card_image_le
  have hSle : S.card ≤ 2 + (J + K) * (K + 1) := hSdef ▸ hG (J + K)
  have hbd : S.card ≤ 2 * (K + 1) * J := by nlinarith
  have := c3 J (by omega)
  have hJ0 : 0 < J := by omega
  nlinarith [Nat.mul_le_mul hbd hbd,
    Nat.mul_lt_mul_of_pos_right (show 2 * (K + 1) * (2 * (K + 1)) < J by omega) (mul_pos hJ0 hJ0)]
