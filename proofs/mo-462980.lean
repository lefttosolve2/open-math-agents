import OMAStatements.S_mo_462980
import Mathlib
-- Credit: @pankajarm
namespace OMA.X462980
open OMA.S_mo_462980

theorem binom_eq : ∀ n k, binom n k = n.choose k
  | _, 0 => by simp [binom]
  | 0, _ + 1 => by simp [binom]
  | n + 1, k + 1 => by simp [binom, binom_eq n k, binom_eq n (k + 1), Nat.choose_succ_succ]

theorem natSum_eq : ∀ n (f : ℕ → ℕ), natSum n f = ∑ i ∈ Finset.range n, f i
  | 0, f => by simp [natSum]
  | n + 1, f => by simp [natSum, natSum_eq n f, Finset.sum_range_succ]

theorem memo_eq : ∀ N k, k ≤ N → keelMemo N k = keelPoly k
  | 0, k, h => by
      have : k = 0 := by omega
      subst this; rfl
  | N + 1, k, h => by
      by_cases hk : k = N + 1
      · subst hk; rfl
      · funext m
        have e : keelMemo (N + 1) k m = keelMemo N k m := by
          simp only [keelMemo, if_neg hk]
        rw [e, memo_eq N k (by omega)]

def term (n m i : ℕ) : ℕ :=
  n.choose (i + 2) * ∑ r ∈ Finset.range (m + 1), keelPoly (i + 2 + 1) r * keelPoly (n - (i + 2) + 1) (m - r)

def cv (n m : ℕ) : ℕ := ∑ i ∈ Finset.range (n - 3), term n m i

theorem convWith_eq (n m : ℕ) : keelConvWith keelPoly n m = cv n m := by
  unfold keelConvWith cv term
  simp only [natSum_eq, binom_eq]

theorem conv_eq (n m : ℕ) : keelConv n m = cv n m := convWith_eq n m

theorem conv_congr (n m : ℕ) : keelConvWith (keelMemo n) n m = keelConvWith keelPoly n m := by
  unfold keelConvWith
  rw [natSum_eq, natSum_eq]
  refine Finset.sum_congr rfl fun idx hidx => ?_
  rw [Finset.mem_range] at hidx
  dsimp only
  rw [natSum_eq, natSum_eq, memo_eq n (idx + 2 + 1) (by omega),
    memo_eq n (n - (idx + 2) + 1) (by omega)]

theorem small (k m : ℕ) (hk : k ≤ 3) : keelPoly k m = if m = 0 then 1 else 0 := by
  rcases k with _ | k
  · rfl
  · show keelMemo (k + 1) (k + 1) m = _
    simp only [keelMemo, keelStep, if_pos (show k < 3 by omega), if_true]

theorem stepEq (n m : ℕ) : keelPoly (n + 1) m = keelStep keelPoly n m := by
  show keelMemo (n + 1) (n + 1) m = _
  simp only [keelMemo, if_true]
  unfold keelStep
  by_cases h : n < 3
  · simp only [h, if_true]
  · rw [if_neg h, if_neg h]
    cases m with
    | zero => rfl
    | succ m' =>
      show keelMemo n n (m' + 1) + keelMemo n n m' + keelConvWith (keelMemo n) n m' / 2 =
        keelPoly n (m' + 1) + keelPoly n m' + keelConvWith keelPoly n m' / 2
      rw [conv_congr]; rfl

theorem R0 (n : ℕ) (hn : 3 ≤ n) : keelPoly (n + 1) 0 = keelPoly n 0 := by
  rw [stepEq]; unfold keelStep; rw [if_neg (by omega)]

theorem R1 (n m : ℕ) (hn : 3 ≤ n) :
    keelPoly (n + 1) (m + 1) = keelPoly n (m + 1) + keelPoly n m + cv n m / 2 := by
  rw [stepEq]; unfold keelStep; rw [if_neg (by omega)]
  simp only [convWith_eq]

theorem conv_pal (a b : ℕ → ℕ) (A B : ℕ) (haV : ∀ r, A < r → a r = 0)
    (haP : ∀ r, r ≤ A → a r = a (A - r)) (hbV : ∀ r, B < r → b r = 0)
    (hbP : ∀ r, r ≤ B → b r = b (B - r)) (m : ℕ) (hm : m ≤ A + B) :
    ∑ r ∈ Finset.range (m + 1), a r * b (m - r) =
      ∑ r ∈ Finset.range (A + B - m + 1), a r * b (A + B - m - r) := by
  have e1 := Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => a r * b s) m
  have e2 := Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => a r * b s) (A + B - m)
  simp only [Nat.succ_eq_add_one] at e1 e2
  rw [← e1, ← e2]
  have bnd : ∀ x : ℕ × ℕ, a x.1 * b x.2 ≠ 0 → x.1 ≤ A ∧ x.2 ≤ B := by
    intro x hx
    constructor
    · by_contra h; exact hx (by rw [haV x.1 (by omega), zero_mul])
    · by_contra h; exact hx (by rw [hbV x.2 (by omega), mul_zero])
  refine Finset.sum_bij_ne_zero (fun x _ _ => (A - x.1, B - x.2)) ?_ ?_ ?_ ?_
  · intro x hx hne
    have := bnd x hne
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    omega
  · intro x1 h1 hne1 x2 h2 hne2 heq
    have b1 := bnd x1 hne1
    have b2 := bnd x2 hne2
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (by omega) (by omega)
  · intro y hy hne
    have := bnd y hne
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    refine ⟨(A - y.1, B - y.2), ?_, ?_, ?_⟩
    · simp only [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    · simp only
      rw [haP (A - y.1) (by omega), hbP (B - y.2) (by omega),
        show A - (A - y.1) = y.1 by omega, show B - (B - y.2) = y.2 by omega]
      exact hne
    · simp only; exact Prod.ext (by simp only; omega) (by simp only; omega)
  · intro x hx hne
    have := bnd x hne
    simp only
    rw [haP x.1 this.1, hbP x.2 this.2]

def VPs (n : ℕ) : Prop :=
  (∀ m, n - 3 < m → keelPoly n m = 0) ∧ (∀ m, m ≤ n - 3 → keelPoly n m = keelPoly n (n - 3 - m))

theorem cvV (k : ℕ) (H : ∀ j, 3 ≤ j → j ≤ k → VPs j) (m : ℕ) (hm : k < m + 4) : cv k m = 0 := by
  unfold cv term
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r hr => ?_)
  rw [Finset.mem_range] at hr
  by_cases hri : r ≤ i
  · rw [(H (k - (i + 2) + 1) (by omega) (by omega)).1 (m - r) (by omega), mul_zero]
  · rw [(H (i + 2 + 1) (by omega) (by omega)).1 r (by omega), zero_mul]

theorem cvP (k : ℕ) (H : ∀ j, 3 ≤ j → j ≤ k → VPs j) (m : ℕ) (hm : m ≤ k - 4) :
    cv k m = cv k (k - 4 - m) := by
  unfold cv term
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  congr 1
  have h1 := H (i + 2 + 1) (by omega) (by omega)
  have h2 := H (k - (i + 2) + 1) (by omega) (by omega)
  have := conv_pal (keelPoly (i + 2 + 1)) (keelPoly (k - (i + 2) + 1)) i (k - i - 4)
    (fun r hr => h1.1 r (by omega))
    (fun r hr => by rw [h1.2 r (by omega)]; congr 1; try omega)
    (fun r hr => h2.1 r (by omega))
    (fun r hr => by rw [h2.2 r (by omega)]; congr 1; try omega) m (by omega)
  rw [this, show i + (k - i - 4) - m = k - 4 - m by omega]

theorem VP : ∀ n, 3 ≤ n → VPs n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases Nat.lt_or_ge 3 n with h3 | h3
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : 3 ≤ k := by omega
    have H : ∀ j, 3 ≤ j → j ≤ k → VPs j := fun j hj hjk => ih j (by omega) hj
    have Hk := H k hk le_rfl
    constructor
    · intro m hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [R1 k m' hk, Hk.1 (m' + 1) (by omega), Hk.1 m' (by omega), cvV k H m' (by omega)]
    · have base0 : keelPoly (k + 1) 0 = keelPoly (k + 1) (k + 1 - 3 - 0) := by
        rw [R0 k hk, show k + 1 - 3 - 0 = (k - 3) + 1 by omega, R1 k (k - 3) hk,
          Hk.1 (k - 3 + 1) (by omega), cvV k H (k - 3) (by omega), Hk.2 0 (by omega)]
        simp
      intro m hm
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; exact base0
      rcases Nat.lt_or_ge m (k - 2) with hlt | hge
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [show k + 1 - 3 - (m' + 1) = (k - 4 - m') + 1 by omega, R1 k m' hk, R1 k _ hk,
          cvP k H m' (by omega), Hk.2 (m' + 1) (by omega), Hk.2 m' (by omega),
          show k - 3 - (m' + 1) = k - 4 - m' by omega,
          show k - 3 - m' = k - 4 - m' + 1 by omega]
        ring
      · have hm' : m = k + 1 - 3 := by omega
        rw [hm', show k + 1 - 3 - (k + 1 - 3) = 0 by omega, base0, Nat.sub_zero]
  · have : n = 3 := by omega
    subst this
    constructor
    · intro m hm; rw [small 3 m le_rfl, if_neg (by omega)]
    · intro m hm; have : m = 0 := by omega
      subst this; rfl

theorem term_symm (n m i : ℕ) (hi : i < n - 3) : term n m (n - 4 - i) = term n m i := by
  unfold term
  rw [show n - 4 - i + 2 = n - (i + 2) by omega, Nat.choose_symm (by omega)]
  congr 1
  rw [show n - (n - (i + 2)) + 1 = i + 2 + 1 by omega]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  rw [show m + 1 - 1 - r = m - r by omega, show m - (m - r) = r by omega, mul_comm]

theorem cv_even (n m : ℕ) : 2 ∣ cv n m := by
  have h : ((cv n m : ℕ) : ZMod 2) = 0 := by
    unfold cv
    rw [Nat.cast_sum]
    refine Finset.sum_involution (fun i _ => n - 4 - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      show ((term n m i : ℕ) : ZMod 2) + ((term n m (n - 4 - i) : ℕ) : ZMod 2) = 0
      rw [term_symm n m i hi]
      exact (by decide : ∀ x : ZMod 2, x + x = 0) _
    · intro i hi hne heq
      rw [Finset.mem_range] at hi
      apply hne
      rw [ZMod.natCast_eq_zero_iff]
      unfold term
      apply Dvd.dvd.mul_right
      have : n = 2 * (i + 2) := by omega
      rw [this, ← Nat.centralBinom_eq_two_mul_choose]
      exact Nat.two_dvd_centralBinom_of_one_le (by omega)
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i hi; rw [Finset.mem_range] at hi; show n - 4 - (n - 4 - i) = i; omega
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

end OMA.X462980
namespace OMA.X462980
open OMA.S_mo_462980

theorem b0 : ∀ n, 3 ≤ n → keelPoly n 0 = 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [R0 n hn, ih]

theorem sumC (n : ℕ) (hn : 3 ≤ n) :
    ∑ i ∈ Finset.range (n - 3), n.choose (i + 2) + 2 * n + 2 = 2 ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h := Nat.sum_range_choose (k + 3)
  rw [Finset.sum_range_succ, Finset.sum_range_succ,
    show k + 3 = k + 1 + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ'] at h
  rw [← h, show k + 1 + 1 + 1 - 3 = k by omega]
  have e1 : (k + 1 + 1 + 1).choose (k + 1 + 1) = k + 3 := by
    rw [show k + 1 + 1 + 1 = (k + 2) + 1 by omega, show k + 1 + 1 = k + 2 by omega,
      Nat.choose_succ_self_right]
  rw [e1, Nat.choose_self, Nat.choose_zero_right, Nat.choose_one_right]
  have e2 : ∀ i, (k + 1 + 1 + 1).choose (i + 1 + 1) = (k + 1 + 1 + 1).choose (i + 2) := fun i => rfl
  simp only [e2]
  omega

theorem b2 : ∀ n, 3 ≤ n → keelPoly n 1 + n.choose 2 + 1 = 2 ^ (n - 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hr := R1 n 0 hn
    have hcv : cv n 0 = ∑ i ∈ Finset.range (n - 3), n.choose (i + 2) := by
      unfold cv term
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [zero_add, Finset.sum_range_one, Nat.zero_sub, b0 (i + 2 + 1) (by omega),
        b0 (n - (i + 2) + 1) (by omega), mul_one]
    have hs := sumC n hn
    have hc : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ n 1
    rw [Nat.choose_one_right] at hc
    have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [show (0 : ℕ) + 1 = 1 from rfl] at hr
    rw [hr, hc, b0 n hn, hcv, show n + 1 - 1 = n by omega]
    omega

theorem lower : ∀ m, 1 ≤ m → ∀ n, m + 2 ≤ n → keelPoly (n - (m - 1)) 1 ≤ keelPoly n m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro n hn; simp
  | succ m hm ih =>
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := ih k (by omega)
    have h2 := R1 k m (by omega)
    rw [show k + 1 - (m + 1 - 1) = k - (m - 1) by omega]
    omega

theorem exists_big (K e N : ℕ) : ∃ n, N ≤ n ∧ K * n ^ e < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1 : ℝ) < 2)
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ e / 2 ^ n < 1 / ((K : ℝ) + 1) :=
    h.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp h2
  refine ⟨max N N0, le_max_left _ _, ?_⟩
  have h3 := hN0 (max N N0) (le_max_right _ _)
  have hpos : (0 : ℝ) < 2 ^ (max N N0) := by positivity
  rw [div_lt_div_iff₀ hpos (by positivity)] at h3
  have h4 : (K : ℝ) * ((max N N0 : ℕ) : ℝ) ^ e < 2 ^ (max N N0) := by
    nlinarith [pow_nonneg (Nat.cast_nonneg (max N N0) : (0 : ℝ) ≤ ((max N N0 : ℕ) : ℝ)) e]
  exact_mod_cast h4

theorem notPoly (f : ℕ → ℕ) (s N : ℕ) (h : ∀ n, N ≤ n → 2 ^ (n - s) ≤ f n + n ^ 2 + 1) :
    ¬ IsPolyBounded f := by
  rintro ⟨C, d, hb⟩
  obtain ⟨n, hn, hbig⟩ := exists_big (2 ^ s * (C + 2)) (d + 2) (N + s + 3)
  have h1 := h n (by omega)
  have h2 := hb n (by omega)
  have hn1 : 1 ≤ n := by omega
  have p1 : n ^ d ≤ n ^ (d + 2) := Nat.pow_le_pow_right hn1 (by omega)
  have p2 : n ^ 2 ≤ n ^ (d + 2) := Nat.pow_le_pow_right hn1 (by omega)
  have p3 : 1 ≤ n ^ (d + 2) := Nat.one_le_pow _ _ hn1
  have p4 := Nat.mul_le_mul_left C p1
  have e : 2 ^ n = 2 ^ s * 2 ^ (n - s) := by rw [← pow_add]; congr 1; omega
  have h5 : 2 ^ (n - s) ≤ (C + 2) * n ^ (d + 2) := by nlinarith
  have h6 : 2 ^ n ≤ 2 ^ s * (C + 2) * n ^ (d + 2) := by
    rw [e, mul_assoc]; exact Nat.mul_le_mul_left _ h5
  exact absurd hbig (not_lt.mpr h6)

theorem binom_part (x y n : ℕ) (hn : 3 ≤ n) :
    ∑ i ∈ Finset.range (n - 3), x ^ (i + 2) * y ^ (n - (i + 2)) * n.choose (i + 2) ≤ (x + y) ^ n := by
  rw [add_pow]
  simp only [Nat.cast_id]
  have e : ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) * n.choose k =
      ∑ i ∈ Finset.range (n - 1), x ^ (i + 2) * y ^ (n - (i + 2)) * n.choose (i + 2) +
        x ^ 1 * y ^ (n - 1) * n.choose 1 + x ^ 0 * y ^ (n - 0) * n.choose 0 := by
    rw [show n + 1 = n - 1 + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  rw [e]
  have : ∑ i ∈ Finset.range (n - 3), x ^ (i + 2) * y ^ (n - (i + 2)) * n.choose (i + 2) ≤
      ∑ i ∈ Finset.range (n - 1), x ^ (i + 2) * y ^ (n - (i + 2)) * n.choose (i + 2) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  omega

theorem ub : ∀ m, ∃ C, ∀ n, 3 ≤ n → keelPoly n m ≤ C * (m + 1) ^ n := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases m with _ | m'
  · exact ⟨1, fun n hn => by rw [b0 n hn]; simp⟩
  have ih' : ∀ r, ∃ C, r ≤ m' → ∀ n, 3 ≤ n → keelPoly n r ≤ C * (r + 1) ^ n := by
    intro r
    by_cases hr : r ≤ m'
    · obtain ⟨C, hC⟩ := ih r (by omega); exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose Cf hCf using ih'
  set D := ∑ r ∈ Finset.range (m' + 1), Cf r with hDdef
  have hD : ∀ r ≤ m', Cf r ≤ D := fun r hr =>
    Finset.single_le_sum (f := Cf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hbd : ∀ r ≤ m', ∀ n, 3 ≤ n → keelPoly n r ≤ D * (r + 1) ^ n := fun r hr n hn =>
    (hCf r hr n hn).trans (Nat.mul_le_mul_right _ (hD r hr))
  set M := m' + 1 + 1 with hM
  have hcv : ∀ n, 3 ≤ n → cv n m' ≤ (m' + 1) * (D * D * M * M) * M ^ n := by
    intro n hn
    have stepA : cv n m' ≤ ∑ i ∈ Finset.range (n - 3), ∑ r ∈ Finset.range (m' + 1),
        D * D * (r + 1) * (m' - r + 1) *
          ((r + 1) ^ (i + 2) * (m' - r + 1) ^ (n - (i + 2)) * n.choose (i + 2)) := by
      unfold cv term
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      rw [Finset.mem_range] at hr
      have ha := hbd r (by omega) (i + 2 + 1) (by omega)
      have hb := hbd (m' - r) (by omega) (n - (i + 2) + 1) (by omega)
      calc n.choose (i + 2) * (keelPoly (i + 2 + 1) r * keelPoly (n - (i + 2) + 1) (m' - r))
          ≤ n.choose (i + 2) * ((D * (r + 1) ^ (i + 2 + 1)) *
              (D * (m' - r + 1) ^ (n - (i + 2) + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
        _ = _ := by ring
    rw [Finset.sum_comm] at stepA
    refine stepA.trans ?_
    have stepB : ∀ r ∈ Finset.range (m' + 1), ∑ i ∈ Finset.range (n - 3),
        D * D * (r + 1) * (m' - r + 1) *
          ((r + 1) ^ (i + 2) * (m' - r + 1) ^ (n - (i + 2)) * n.choose (i + 2)) ≤
        D * D * M * M * M ^ n := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [← Finset.mul_sum]
      have hbp := binom_part (r + 1) (m' - r + 1) n hn
      rw [show r + 1 + (m' - r + 1) = M by omega] at hbp
      have hx : r + 1 ≤ M := by omega
      have hy : m' - r + 1 ≤ M := by omega
      calc D * D * (r + 1) * (m' - r + 1) * _ ≤ D * D * (r + 1) * (m' - r + 1) * M ^ n :=
            Nat.mul_le_mul_left _ hbp
        _ ≤ D * D * M * M * M ^ n := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy
    calc _ ≤ ∑ r ∈ Finset.range (m' + 1), D * D * M * M * M ^ n := Finset.sum_le_sum stepB
      _ = (m' + 1) * (D * D * M * M) * M ^ n := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  set K := D + (m' + 1) * (D * D * M * M) with hK
  have hstep : ∀ n, 3 ≤ n → keelPoly (n + 1) (m' + 1) ≤ keelPoly n (m' + 1) + K * M ^ n := by
    intro n hn
    rw [R1 n m' hn]
    have h1 := hbd m' le_rfl n hn
    have h2 : (m' + 1) ^ n ≤ M ^ n := Nat.pow_le_pow_left (by omega) n
    have h3 := hcv n hn
    have h4 : cv n m' / 2 ≤ cv n m' := Nat.div_le_self _ _
    have h5 := Nat.mul_le_mul_left D h2
    have e : K * M ^ n = D * M ^ n + (m' + 1) * (D * D * M * M) * M ^ n := by rw [hK]; ring
    rw [e]
    omega
  refine ⟨K, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rw [small 3 _ le_rfl, if_neg (by omega)]; exact Nat.zero_le _
  | succ n hn ihn =>
    have h1 := hstep n hn
    have h2 : K * M ^ n + K * M ^ n ≤ K * M ^ (n + 1) := by
      rw [pow_succ]
      have : 2 ≤ M := by omega
      nlinarith [Nat.zero_le (K * M ^ n)]
    omega

end OMA.X462980
namespace OMA.X462980
open OMA.S_mo_462980

theorem bet_even (m n : ℕ) : bettiM0 (2 * m) n = keelPoly n m := by
  unfold bettiM0; rw [if_pos (by omega)]; congr 1; omega

theorem part5a (g n : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) :
    arbarelloCornalbaB2 g n = 2 + n + boundaryDivisorCount g n := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [arbarelloCornalbaB2, boundaryDivisorCount, show n' + 1 - 1 = n' by omega]
  have hp : 2 ^ (n' + 1) = 2 * 2 ^ n' := by rw [pow_succ']
  have hlt : n' + 1 < 2 ^ (n' + 1) := Nat.lt_two_pow_self
  rw [hp] at hlt ⊢
  have hu2 : (2 * 2 ^ n' - (n' + 1) - 1) + n' + 2 = 2 * 2 ^ n' := by omega
  generalize 2 * 2 ^ n' - (n' + 1) - 1 = u at hu2 ⊢
  rcases Nat.even_or_odd' g' with ⟨k, rfl | rfl⟩
  · -- g = 2k+3 odd
    rw [show (2 * k + 3 - 1) / 2 = k + 1 by omega, if_neg (by omega)]
    nlinarith
  · rw [show (2 * k + 1 + 3 - 1) / 2 = k + 1 by omega, if_pos (by omega)]
    nlinarith

theorem part5b (g : ℕ) : ¬ IsPolyBounded (arbarelloCornalbaB2 g) := by
  match g with
  | 0 =>
    refine notPoly _ 1 0 fun n _ => ?_
    simp only [arbarelloCornalbaB2]
    rw [binom_eq]
    have := Nat.choose_le_pow n 2
    omega
  | 1 =>
    refine notPoly _ 0 0 fun n _ => ?_
    simp only [arbarelloCornalbaB2, Nat.sub_zero]
    have := Nat.le_self_pow (two_ne_zero) n
    omega
  | 2 =>
    refine notPoly _ 1 0 fun n _ => ?_
    simp only [arbarelloCornalbaB2]
    omega
  | g' + 3 =>
    refine notPoly _ 1 0 fun n _ => ?_
    simp only [arbarelloCornalbaB2]
    have := Nat.le_mul_of_pos_left (2 ^ (n - 1)) (show 0 < g' + 3 + 1 by omega)
    omega

theorem all :
    ((∀ n m, 3 ≤ n → 2 ∣ keelConv n m) ∧
      (∀ n, 3 ≤ n → bettiM0 0 n = 1) ∧
      (bettiM0 2 4 = 1 ∧ bettiM0 2 5 = 5 ∧ bettiM0 4 5 = 1 ∧
        bettiM0 2 6 = 16 ∧ bettiM0 4 6 = 16 ∧ bettiM0 6 6 = 1) ∧
      (∀ n, 3 ≤ n → bettiM0 2 n = 2 ^ (n - 1) - binom n 2 - 1)) ∧
    ((∀ j, IsZeroSeq (bettiM0 j) ↔ j % 2 = 1) ∧
      (∀ j, IsPolyBounded (bettiM0 j) ↔ j = 0 ∨ j % 2 = 1) ∧
      (∀ m n, 1 ≤ m → m + 2 ≤ n → bettiM0 2 (n - (m - 1)) ≤ bettiM0 (2 * m) n)) ∧
    ((∀ n m, 3 ≤ n → n - 3 < m → keelPoly n m = 0) ∧
      (∀ n m, 3 ≤ n → m ≤ n - 3 → keelPoly n m = keelPoly n (n - 3 - m))) ∧
    ((∀ m, ∃ C, ∀ n, 3 ≤ n → keelPoly n m ≤ C * (m + 1) ^ n) ∧
      (∀ j, IsExpBounded (bettiM0 j))) ∧
    ((∀ g n, 3 ≤ g → 1 ≤ n → arbarelloCornalbaB2 g n = 2 + n + boundaryDivisorCount g n) ∧
      (∀ g, ¬ IsPolyBounded (arbarelloCornalbaB2 g)) ∧
      (∀ c k, 1 ≤ c → 1 ≤ k →
        ¬ IsZeroSeq (fun n => c * binom n k) ∧ IsPolyBounded (fun n => c * binom n k))) := by
  refine ⟨⟨?_, ?_, by decide, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨ub, ?_⟩, ⟨part5a, part5b, ?_⟩⟩
  · intro n m _; rw [conv_eq]; exact cv_even n m
  · intro n hn; have := bet_even 0 n; simp only [mul_zero] at this; rw [this, b0 n hn]
  · intro n hn
    have := bet_even 1 n; simp only [mul_one] at this
    rw [this, binom_eq]
    have := b2 n hn
    omega
  · intro j
    constructor
    · intro hz
      by_contra hj
      have hj0 : j = 2 * (j / 2) := by omega
      have h1 := hz (j / 2 + 3) (by omega)
      have hbe : bettiM0 j (j / 2 + 3) = keelPoly (j / 2 + 3) (j / 2) := by
        have := bet_even (j / 2) (j / 2 + 3); rwa [← hj0] at this
      rw [hbe] at h1
      have hp := (VP (j / 2 + 3) (by omega)).2 (j / 2) (by omega)
      rw [show j / 2 + 3 - 3 - j / 2 = 0 by omega, b0 _ (by omega)] at hp
      omega
    · intro hj n _
      unfold bettiM0; rw [if_neg (by omega)]
  · intro j
    constructor
    · intro hp
      by_contra hc
      push Not at hc
      have hj0 : j = 2 * (j / 2) := by omega
      refine notPoly (bettiM0 j) (j / 2) (j / 2 + 3) (fun n hn => ?_) hp
      have hbe : bettiM0 j n = keelPoly n (j / 2) := by
        have := bet_even (j / 2) n; rwa [← hj0] at this
      rw [hbe]
      have hlow := lower (j / 2) (by omega) n (by omega)
      have hb := b2 (n - (j / 2 - 1)) (by omega)
      have hk : (n - (j / 2 - 1)).choose 2 ≤ n ^ 2 :=
        (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) 2)
      rw [show n - (j / 2 - 1) - 1 = n - j / 2 by omega] at hb
      omega
    · rintro (h | h)
      · subst h
        refine ⟨1, 0, fun n hn => ?_⟩
        have := bet_even 0 n; simp only [mul_zero] at this
        rw [this, b0 n hn]; simp
      · refine ⟨0, 0, fun n _ => ?_⟩
        unfold bettiM0; rw [if_neg (by omega)]; simp
  · intro m n hm hn
    have := bet_even 1 (n - (m - 1)); simp only [mul_one] at this
    rw [this, bet_even]
    exact lower m hm n hn
  · intro n m hn hm; exact (VP n hn).1 m hm
  · intro n m hn hm; exact (VP n hn).2 m hm
  · intro j
    by_cases hj : j % 2 = 0
    · obtain ⟨C, hC⟩ := ub (j / 2)
      refine ⟨C, j / 2 + 1, by omega, fun n hn => ?_⟩
      unfold bettiM0; rw [if_pos hj]; exact hC n hn
    · refine ⟨0, 1, le_rfl, fun n _ => ?_⟩
      unfold bettiM0; rw [if_neg hj]; simp
  · intro c k hc hk
    constructor
    · intro hz
      have h1 := hz (k + 3) (by omega)
      simp only [binom_eq] at h1
      have h2 := Nat.choose_pos (show k ≤ k + 3 by omega)
      exact absurd h1 (Nat.mul_ne_zero (by omega) (by omega))
    · refine ⟨c, k, fun n _ => ?_⟩
      simp only [binom_eq]
      exact Nat.mul_le_mul_left c (Nat.choose_le_pow n k)

end OMA.X462980

theorem OMA.solution : type_of% @OMA.S_mo_462980.main := OMA.X462980.all
