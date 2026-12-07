import OMAStatements.S_oeis_a350759
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

namespace OeisA350759Proof
open OMA.S_oeis_a350759 Finset

private def hm (f g : ℕ → ℤ) (n : ℕ) : ℤ := ∑ j ∈ range (n + 1), (n.choose j : ℤ) * f j * g (n - j)
private def hs (f : ℕ → ℤ) (n : ℕ) : ℤ := f (n + 1)
private def eP (G : ℕ → ℤ) : ℕ → ℕ → ℤ | 0, n => if n = 0 then 1 else 0 | k + 1, n => hm G (eP G k) n
private def eD (G : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | _ + 1, 0 => 0
  | k + 1, n + 1 => ∑ j ∈ range (n + 1), (n.choose j : ℤ) * G (j + 1) * eD G k (n - j)

private lemma hs_hm (f g : ℕ → ℤ) (n : ℕ) : hs (hm f g) n = hm (hs f) g n + hm f (hs g) n := by
  unfold hs hm; rw [sum_range_succ']
  have h1 : (∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℤ) * f (k + 1) * g (n + 1 - (k + 1))) =
      (∑ k ∈ range (n + 1), (n.choose k : ℤ) * f (k + 1) * g (n - k)) +
      ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℤ) * f (k + 1) * g (n - k) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]; ring
  have h2 : (∑ k ∈ range (n + 1), (n.choose (k + 1) : ℤ) * f (k + 1) * g (n - k)) + ((n + 1).choose 0 : ℤ) * f 0 * g (n + 1 - 0) =
      ∑ j ∈ range (n + 1), (n.choose j : ℤ) * f j * g (n - j + 1) := by
    rw [sum_range_succ (fun k => (n.choose (k + 1) : ℤ) * f (k + 1) * g (n - k)) n]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    rw [sum_range_succ' (fun j => (n.choose j : ℤ) * f j * g (n - j + 1)) n]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]; congr 1
    exact sum_congr rfl fun k hk => by rw [mem_range] at hk; rw [show n - (k + 1) + 1 = n - k by omega]
  rw [h1, add_assoc, h2]

private lemma hs_eP (G : ℕ → ℤ) : ∀ k n, hs (eP G (k + 1)) n = ((k + 1 : ℕ) : ℤ) * hm (hs G) (eP G k) n
  | 0, n => by
    change ∑ j ∈ range (n + 2), ((n + 1).choose j : ℤ) * G j * (if n + 1 - j = 0 then 1 else 0) =
      ((1 : ℕ) : ℤ) * ∑ j ∈ range (n + 1), (n.choose j : ℤ) * G (j + 1) * (if n - j = 0 then 1 else 0)
    rw [sum_eq_single (n + 1) (fun j hj hne => by rw [mem_range] at hj; simp [show n + 1 - j ≠ 0 by omega]) (fun h => absurd (mem_range.2 (by omega)) h),
      sum_eq_single n (fun j hj hne => by rw [mem_range] at hj; simp [show n - j ≠ 0 by omega]) (fun h => absurd (mem_range.2 (by omega)) h)]; simp
  | k + 1, n => by
    change hs (hm G (eP G (k + 1))) n = _
    rw [hs_hm, show hs (eP G (k + 1)) = fun m => ((k + 1 : ℕ) : ℤ) * hm (hs G) (eP G k) m from funext (hs_eP G k),
      show hm G (fun m => ((k + 1 : ℕ) : ℤ) * hm (hs G) (eP G k) m) n = ((k + 1 : ℕ) : ℤ) * hm G (hm (hs G) (eP G k)) n by
        unfold hm; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    have hassoc (a b c : ℕ → ℤ) : hm a (hm b c) n = hm b (hm a c) n := by
      unfold hm; simp_rw [mul_sum]
      have h1 (f1 f2 : ℕ → ℤ) :
          ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1), (n.choose i : ℤ) * f1 i * (((n - i).choose j : ℤ) * f2 j * c (n - i - j)) =
          ∑ p ∈ (range (n + 1) ×ˢ range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
            (n.choose p.1 : ℤ) * ((n - p.1).choose p.2 : ℤ) * f1 p.1 * f2 p.2 * c (n - p.1 - p.2) := by
        rw [sum_sigma']; refine sum_bij (fun x _ => (x.1, x.2))
          (fun x hx => by simp only [mem_sigma, mem_range] at hx; simp only [mem_filter, mem_product, mem_range]; omega)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          (fun p hp => by simp only [mem_filter, mem_product, mem_range] at hp; exact ⟨⟨p.1, p.2⟩, by simp only [mem_sigma, mem_range]; omega, rfl⟩)
          fun _ _ => by ring
      rw [h1 a b, h1 b a]
      refine sum_bij (fun p _ => (p.2, p.1))
        (fun p hp => by simp only [mem_filter, mem_product, mem_range] at hp ⊢; omega)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
        (fun p hp => by simp only [mem_filter, mem_product, mem_range] at hp; exact ⟨(p.2, p.1), by simp only [mem_filter, mem_product, mem_range]; omega, rfl⟩)
        fun p hp => by
          simp only [mem_filter, mem_product, mem_range] at hp
          have hch : n.choose p.1 * (n - p.1).choose p.2 = n.choose p.2 * (n - p.2).choose p.1 := by
            have hL := @Nat.choose_mul n (p.1 + p.2) p.1 (by omega)
            have hR := @Nat.choose_mul n (p.2 + p.1) p.2 (by omega)
            rw [Nat.add_sub_cancel_left] at hL hR; rw [add_comm p.2 p.1] at hR
            rw [← hL, show (p.1 + p.2).choose p.1 = (p.1 + p.2).choose p.2 by rw [← Nat.choose_symm (by omega : p.1 ≤ p.1 + p.2), Nat.add_sub_cancel_left], hR]
          have hchZ : (n.choose p.1 : ℤ) * ((n - p.1).choose p.2 : ℤ) = (n.choose p.2 : ℤ) * ((n - p.2).choose p.1 : ℤ) := by exact_mod_cast hch
          rw [show n - p.1 - p.2 = n - p.2 - p.1 by omega]
          linear_combination a p.1 * b p.2 * c (n - p.2 - p.1) * hchZ
    rw [hassoc G (hs G) (eP G k)]
    change hm (hs G) (eP G (k + 1)) n + ((k + 1 : ℕ) : ℤ) * hm (hs G) (eP G (k + 1)) n = _; push_cast; ring

private lemma eP_fac (G : ℕ → ℤ) (hG0 : G 0 = 0) : ∀ k n, eP G k n = (k.factorial : ℤ) * eD G k n
  | 0, n => by simp [eP, eD]
  | k + 1, 0 => by simp [eP, hm, hG0, eD]
  | k + 1, n + 1 => by
    change hs (eP G (k + 1)) n = _; rw [hs_eP G k n]; unfold hm hs eD; simp_rw [eP_fac G hG0 k]
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring

private lemma eD_lt (G : ℕ → ℤ) : ∀ k n, n < k → eD G k n = 0
  | 0, _, h => by omega
  | _ + 1, 0, _ => rfl
  | k + 1, n + 1, h => sum_eq_zero fun j hj => by rw [mem_range] at hj; rw [eD_lt G k (n - j) (by omega), mul_zero]

private lemma s1_lt : ∀ n k, n < k → stirling1 n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by unfold stirling1; rw [s1_lt n k (by omega), s1_lt n (k + 1) (by omega)]; ring

private lemma s1_pm {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k ≤ p) :
    (stirling1 p k : ZMod p) = if k = p then 1 else if k = 1 then -1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have pFall : ∀ n, ∏ i ∈ range n, (Polynomial.X - Polynomial.C (i : ZMod p)) =
      ∑ k ∈ range (n + 1), Polynomial.C (stirling1 n k : ZMod p) * Polynomial.X ^ k := fun n => by
    induction n with
    | zero => simp [stirling1]
    | succ n ih =>
      rw [prod_range_succ, ih, mul_sub, sum_mul, sum_mul]
      have hX : (∑ k ∈ range (n + 1), Polynomial.C (stirling1 n k : ZMod p) * Polynomial.X ^ k * Polynomial.X) =
          ∑ k ∈ range (n + 2), Polynomial.C (if k = 0 then 0 else (stirling1 n (k - 1) : ZMod p)) * Polynomial.X ^ k := by
        conv_rhs => rw [sum_range_succ']
        simp only [↓reduceIte, map_zero, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        exact sum_congr rfl fun _ _ => by rw [pow_succ]; ring
      have hC : (∑ k ∈ range (n + 1), Polynomial.C (stirling1 n k : ZMod p) * Polynomial.X ^ k * Polynomial.C (n : ZMod p)) =
          ∑ k ∈ range (n + 2), Polynomial.C ((n : ZMod p) * (stirling1 n k : ZMod p)) * Polynomial.X ^ k := by
        rw [sum_range_succ _ (n + 1), s1_lt n (n + 1) (by omega)]
        simp only [Int.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
        exact sum_congr rfl fun _ _ => by rw [map_mul]; ring
      rw [hX, hC, ← sum_sub_distrib]; refine sum_congr rfl fun k _ => ?_
      cases k with
      | zero => cases n <;> simp [stirling1]
      | succ k => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, stirling1, Int.cast_sub, Int.cast_mul, Int.cast_natCast, map_sub, map_mul]; ring
  have hprod : ∏ i ∈ range p, (Polynomial.X - Polynomial.C (i : ZMod p)) = Polynomial.X ^ p - Polynomial.X := by
    have hbij : ∏ i ∈ range p, (Polynomial.X - Polynomial.C (i : ZMod p)) = ∏ a : ZMod p, (Polynomial.X - Polynomial.C a) := by
      rw [← Fin.prod_univ_eq_prod_range (fun i => Polynomial.X - Polynomial.C (i : ZMod p)) p]
      refine prod_bij (fun (i : Fin p) _ => (i.1 : ZMod p)) (fun _ _ => mem_univ _) (fun a _ b _ h => Fin.ext <| by
        have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
        rwa [Nat.ModEq, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hmod)
        (fun a _ => ⟨⟨a.val, ZMod.val_lt a⟩, mem_univ _, ZMod.natCast_zmod_val a⟩) fun _ _ => rfl
    rw [hbij]
    have hmon : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).Monic :=
      (Polynomial.monic_X_pow p).sub_of_left (by rw [Polynomial.degree_X_pow, Polynomial.degree_X]; exact_mod_cast hp.one_lt)
    have hr : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).roots = univ.val := by
      simpa [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
    have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by
      rw [hr, card_val, card_univ, ZMod.card, FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp.one_lt])
    rwa [hr] at hfac
  have hc := congrArg (fun f => Polynomial.coeff f k) ((pFall p).symm.trans hprod)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_sub, Polynomial.coeff_X] at hc
  rw [sum_eq_single k (fun _ _ hne => by simp [Ne.symm hne]) (fun h => absurd (mem_range.2 (by omega)) h)] at hc
  simp only [↓reduceIte, mul_one] at hc; rw [hc]; have := hp.two_le
  by_cases hkp : k = p
  · rw [hkp]; simp [show 1 ≠ p by omega]
  · rw [if_neg hkp]; by_cases hk1 : k = 1
    · rw [hk1]; simp [show 1 ≠ p by omega]
    · simp [hk1, Ne.symm hk1, hkp]

end OeisA350759Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a350759.main := by
  open OeisA350759Proof OMA.S_oeis_a350759 Finset in
  intro p hp; have hp2 := hp.two_le
  have eExp : ∀ n, egfExp F n = ∑ k ∈ range (n + 1), eD F k n := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih => cases n with
      | zero => simp [egfExp, eD]
      | succ n =>
        rw [egfExp, sum_range_succ']; simp only [eD, Nat.succ_ne_zero, ↓reduceIte, add_zero]
        rw [sum_comm, Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ℤ) * F (j + 1) * egfExp F (n - j)) (n + 1)]
        refine sum_congr rfl fun j hj => ?_; rw [mem_range] at hj
        rw [← mul_sum, ih (n - j) (by omega)]
        exact congrArg _ (sum_subset (fun k hk => by rw [mem_range] at hk ⊢; omega) fun k hk hn => by
          rw [mem_range] at hk hn; exact eD_lt F k (n - j) (by omega))
  have eD2 : ∀ k n, n < 2 * k → eD F k n = 0 := fun k => by
    induction k with
    | zero => intro _ h; omega
    | succ k ih => intro n h; cases n with
      | zero => rfl
      | succ n =>
        refine sum_eq_zero fun j hj => ?_; rw [mem_range] at hj
        by_cases hj0 : j = 0
        · subst hj0; simp [F]
        · rw [ih (n - j) (by omega), mul_zero]
  have bp : b p ≡ -1 [ZMOD (p : ℤ)] := by
    unfold b; rw [eExp p, ← add_sum_erase _ _ (mem_range.2 (by omega : 1 < p + 1)),
      show eD F 1 p = F p by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
        unfold eD; rw [sum_eq_single m (fun j hj hne => by rw [mem_range] at hj; simp [eD, show m - j ≠ 0 by omega])
          (fun h => absurd (mem_range.2 (by omega)) h)]; simp [eD]]
    have hrest : (p : ℤ) ∣ ∑ k ∈ (range (p + 1)).erase 1, eD F k p := dvd_sum fun k hk => by
      rw [mem_erase, mem_range] at hk
      by_cases hk0 : k = 0
      · subst hk0; simp [eD, show p ≠ 0 by omega]
      · by_cases hkp : k = p
        · rw [hkp, eD2 p p (by omega)]; exact dvd_zero _
        · have hdp : (p : ℤ) ∣ (k.factorial : ℤ) * eD F k p := by
            rw [← eP_fac F rfl k p]; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            unfold eP; refine dvd_sum fun j hj => ?_; rw [mem_range] at hj
            by_cases hj0 : j = 0
            · subst hj0; simp [F]
            · by_cases hjp : j = p
              · subst hjp; rw [Nat.sub_self]
                obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
                simp [eP, hm, F]
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (hp.dvd_choose_self hj0 (by omega))) _) _
          have hcop : IsCoprime (p : ℤ) (k.factorial : ℤ) :=
            Int.isCoprime_iff_nat_coprime.2 (by simpa using hp.coprime_iff_not_dvd.2 fun hd => by have := hp.dvd_factorial.1 hd; omega)
          exact hcop.dvd_of_dvd_mul_left hdp
    have hFp : F p ≡ -1 [ZMOD (p : ℤ)] := by
      unfold F; rw [if_neg (by omega : p ≠ 0), Int.modEq_iff_dvd]
      by_cases h2 : p = 2
      · subst h2; norm_num
      · rw [(hp.odd_of_ne_two h2).neg_one_pow]; exact ⟨-1, by ring⟩
    simpa using hFp.add (Int.modEq_zero_iff_dvd.2 hrest)
  have bp1 : (p : ℤ) ∣ b (p + 1) := by
    unfold b; rw [egfExp, Fin.sum_univ_eq_sum_range (fun j => (p.choose j : ℤ) * F (j + 1) * egfExp F (p - j)) (p + 1)]
    refine dvd_sum fun j hj => ?_; rw [mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0; simp [F]
    · by_cases hjp : j = p
      · rw [hjp, show F (p + 1) = (-1 : ℤ) ^ (p + 1) * -(p : ℤ) by unfold F; rw [if_neg (by omega)]; push_cast; ring]
        exact ⟨(p.choose p : ℤ) * (-1 : ℤ) ^ (p + 1) * (-1) * egfExp F (p - p), by ring⟩
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (hp.dvd_choose_self hj0 (by omega))) _) _
  have b1 : b 1 = 0 := by simp [b, egfExp, F]
  have s1s : ∀ n, stirling1 n n = 1 := fun n => by induction n with | zero => rfl | succ n ih => unfold stirling1; rw [ih, s1_lt n (n + 1) (by omega)]; ring
  have ap : (a p : ZMod p) = 1 := by
    unfold a; rw [Int.cast_sum, sum_eq_single p]
    · rw [s1s, mul_one, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        show (b p : ZMod p) = -1 by simpa using (ZMod.intCast_eq_intCast_iff (b p) (-1) p).2 bp]
      by_cases h2 : p = 2
      · subst h2; decide
      · rw [(hp.odd_of_ne_two h2).neg_one_pow]; ring
    · intro k hk hne; rw [mem_range] at hk
      rw [Int.cast_mul, Int.cast_mul, s1_pm hp k (by omega), if_neg hne]
      by_cases hk1 : k = 1
      · subst hk1; simp [b1]
      · simp [hk1]
    · exact fun h => absurd (mem_range.2 (by omega)) h
  have ap1 : (a (p + 1) : ZMod p) = 1 := by
    unfold a; rw [Int.cast_sum, sum_eq_single 2]
    · rw [Int.cast_mul, Int.cast_mul, show b 2 = -1 by unfold b; rw [egfExp, Fin.sum_univ_two]; simp [egfExp, F],
        show (stirling1 (p + 1) 2 : ZMod p) = -1 by
          unfold stirling1; rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero,
            s1_pm hp 1 (by omega), if_neg (by omega : 1 ≠ p), if_pos rfl]]
      norm_num
    · intro k hk hne; rw [mem_range] at hk; rw [Int.cast_mul, Int.cast_mul]
      cases k with
      | zero => simp [stirling1]
      | succ k =>
        by_cases hk0 : k = 0
        · subst hk0; simp [b1]
        · by_cases hkp : k = p
          · rw [hkp, (ZMod.intCast_zmod_eq_zero_iff_dvd (b (p + 1)) p).2 bp1, mul_zero, zero_mul]
          · rw [show (stirling1 (p + 1) (k + 1) : ZMod p) = 0 by
              unfold stirling1; rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero,
                s1_pm hp k (by omega), if_neg hkp, if_neg (by omega : k ≠ 1)], mul_zero]
    · exact fun h => absurd (mem_range.2 (by omega)) h
  rw [← ZMod.intCast_eq_intCast_iff]; simp only [Int.cast_sub, Int.cast_add, Int.cast_ofNat, Int.cast_zero, ap, ap1]; ring
