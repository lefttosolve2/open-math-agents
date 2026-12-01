import OMAStatements.S_mo_379975
import Mathlib

/-!
Proof of mo-379975. Both hypersurfaces are smooth. For `p ∤ d` the partial derivative
`∂ᵢ (∑ Xⱼ^d) = d Xᵢ^(d-1)` is nonzero at any coordinate `xᵢ ≠ 0`. For `p ∣ d` (so `d ≥ 2` and
`d = 0` in the field), write `y k = x k`. The partials give
`(d-1) y_k^(d-2) y_(k+1) + y_(k-1)^(d-1) = 0` for `k < n` (no second term for `k = 0`) and
`y_(n-1)^(d-1) = 0`. For `d ≥ 3` this forces `y_(n-1) = y_(n-2) = ⋯ = y_0 = 0` downwards, and then
`P = y_n^d = 0`. For `d = 2` the relations read `y_(k+1) = -y_(k-1)`, `y_1 = 0`, `y_(n-1) = 0`; all
odd coordinates and those with the parity of `n - 1` vanish, and when `n` is even the remaining
ones are `± y_n`, with `P = y_n^2`.
-/

open MvPolynomial Finset

namespace OMA.P_mo_379975

theorem alg3 {K : Type*} [Field K] (d n : ℕ) (hd : 3 ≤ d) (y : ℕ → K)
    (h1 : ∀ k < n, ((d - 1 : ℕ) : K) * y k ^ (d - 1 - 1) * y (k + 1) +
      (if 0 < k then y (k - 1) ^ (d - 1) else 0) = 0)
    (h2 : 0 < n → y (n - 1) ^ (d - 1) = 0)
    (h3 : y n ^ d + ∑ k ∈ range n, y k ^ (d - 1) * y (k + 1) = 0) :
    ∀ k ≤ n, y k = 0 := by
  have hlow : ∀ m, m < n → y (n - 1 - m) = 0 := by
    intro m
    induction m with
    | zero => intro h; simpa using pow_eq_zero_iff (n := d - 1) (by omega) |>.1 (h2 (by omega))
    | succ m ih =>
      intro hm
      have hy := ih (by omega)
      have := h1 (n - 1 - m) (by omega)
      rw [hy, zero_pow (by omega), mul_zero, zero_mul, zero_add, if_pos (by omega)] at this
      have e : n - 1 - m - 1 = n - 1 - (m + 1) := by omega
      rw [e] at this
      exact pow_eq_zero_iff (by omega) |>.1 this
  have hall : ∀ k < n, y k = 0 := by
    intro k hk
    have := hlow (n - 1 - k) (by omega)
    rwa [show n - 1 - (n - 1 - k) = k by omega] at this
  have hs : ∑ k ∈ range n, y k ^ (d - 1) * y (k + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [hall k (mem_range.1 hk), zero_pow (by omega), zero_mul]
  rw [hs, add_zero] at h3
  have hn : y n = 0 := pow_eq_zero_iff (by omega) |>.1 h3
  intro k hk
  rcases Nat.lt_or_eq_of_le hk with h | h
  · exact hall k h
  · rw [h]; exact hn

theorem alg2 {K : Type*} [Field K] (n : ℕ) (y : ℕ → K)
    (h1 : ∀ k < n, y (k + 1) + (if 0 < k then y (k - 1) else 0) = 0)
    (h2 : 0 < n → y (n - 1) = 0)
    (h3 : y n ^ 2 + ∑ k ∈ range n, y k * y (k + 1) = 0) :
    ∀ k ≤ n, y k = 0 := by
  have hodd : ∀ t, 2 * t + 1 ≤ n → y (2 * t + 1) = 0 := by
    intro t
    induction t with
    | zero => intro h; have := h1 0 (by omega); simpa using this
    | succ t ih =>
      intro h
      have := h1 (2 * t + 2) (by omega)
      rw [if_pos (by omega), show 2 * t + 2 - 1 = 2 * t + 1 by omega, ih (by omega), add_zero] at this
      rwa [show 2 * (t + 1) + 1 = 2 * t + 2 + 1 by ring]
  have htop : ∀ t, 2 * t + 1 ≤ n → y (n - 1 - 2 * t) = 0 := by
    intro t
    induction t with
    | zero => intro h; simpa using h2 (by omega)
    | succ t ih =>
      intro h
      have := h1 (n - 2 - 2 * t) (by omega)
      rw [if_pos (by omega), show n - 2 - 2 * t + 1 = n - 1 - 2 * t by omega, ih (by omega),
        zero_add] at this
      rwa [show n - 1 - 2 * (t + 1) = n - 2 - 2 * t - 1 by omega]
  -- every k ≤ n which is odd, or has n - 1 - k even, vanishes
  have hA : ∀ k, k < n → (k % 2 = 1 ∨ (n - 1 - k) % 2 = 0) → y k = 0 := by
    intro k hk hc
    rcases hc with hc | hc
    · have := hodd (k / 2) (by omega)
      rwa [show 2 * (k / 2) + 1 = k by omega] at this
    · have := htop ((n - 1 - k) / 2) (by omega)
      rwa [show n - 1 - 2 * ((n - 1 - k) / 2) = k by omega] at this
  have hlt : ∀ k < n, k % 2 = 1 ∨ (n - 1 - k) % 2 = 0 ∨ n % 2 = 0 := by intro k _; omega
  -- the products in h3 vanish when n is even
  by_cases hn : n % 2 = 0
  · have hs : ∑ k ∈ range n, y k * y (k + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := mem_range.1 hk
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [hA (k + 1) (by omega) (Or.inl (by omega)), mul_zero]
      · rw [hA k hk' (Or.inl h), zero_mul]
    rw [hs, add_zero] at h3
    have hyn : y n = 0 := pow_eq_zero_iff (by norm_num) |>.1 h3
    have hdown : ∀ t, 2 * t ≤ n → y (n - 2 * t) = 0 := by
      intro t
      induction t with
      | zero => intro _; simpa using hyn
      | succ t ih =>
        intro h
        have := h1 (n - 2 * t - 1) (by omega)
        rw [if_pos (by omega), show n - 2 * t - 1 + 1 = n - 2 * t by omega, ih (by omega),
          zero_add] at this
        rwa [show n - 2 * (t + 1) = n - 2 * t - 1 - 1 by omega]
    intro k hk
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have := hdown ((n - k) / 2) (by omega)
      rwa [show n - 2 * ((n - k) / 2) = k by omega] at this
    · rcases Nat.lt_or_eq_of_le hk with h' | h'
      · exact hA k h' (Or.inl h)
      · omega
  · intro k hk
    rcases Nat.lt_or_eq_of_le hk with h' | h'
    · rcases hlt k h' with h | h | h
      · exact hA k h' (Or.inl h)
      · exact hA k h' (Or.inr h)
      · omega
    · have := hodd (n / 2) (by omega)
      rwa [show 2 * (n / 2) + 1 = n by omega, ← h'] at this

end OMA.P_mo_379975

open OMA.P_mo_379975 in
theorem OMA.solution : type_of% @OMA.S_mo_379975.main := by
  intro F _ p _ _ d n hd hn
  intro P
  set K := AlgebraicClosure F
  have hp2 := (Fact.out : p.Prime).two_le
  by_cases hpd : p ∣ d
  · have hd2 : 2 ≤ d := le_trans hp2 (Nat.le_of_dvd hd hpd)
    have hP : P = X (R := F) (Fin.last n) ^ d +
        ∑ i : Fin n, X (R := F) i.castSucc ^ (d - 1) * X (R := F) i.succ := by
      simp only [P, if_pos hpd]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have := congrArg (MvPolynomial.eval (Pi.single (Fin.last n) (1 : F))) h0
      rw [hP] at this
      simp only [map_add, map_sum, map_mul, map_pow, eval_X, map_zero] at this
      rw [Finset.sum_eq_zero (fun i _ => by
        rw [Pi.single_apply, if_neg (Fin.castSucc_lt_last i).ne, zero_pow (by omega), zero_mul])]
        at this
      simp at this
    · rw [hP]
      apply IsHomogeneous.add (isHomogeneous_X_pow _ _)
      apply IsHomogeneous.sum
      intro i _
      have := (isHomogeneous_X_pow (R := F) i.castSucc (d - 1)).mul (isHomogeneous_X F i.succ)
      rwa [show d - 1 + 1 = d by omega] at this
    · intro x hx hPx
      by_contra hcon
      push Not at hcon
      have hdK : ((d : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p d).2 hpd
      -- partial derivatives
      have hpj : ∀ j : Fin n, eval₂ (algebraMap F K) x (pderiv j.castSucc P) =
          ((d - 1 : ℕ) : K) * x j.castSucc ^ (d - 1 - 1) * x j.succ +
          ∑ i : Fin n, if i.succ = j.castSucc then x i.castSucc ^ (d - 1) else 0 := by
        intro j
        rw [hP, map_add, eval₂_add]
        have h0 : eval₂ (algebraMap F K) x (pderiv j.castSucc (X (R := F) (Fin.last n) ^ d)) = 0 := by
          simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply,
            (Fin.castSucc_lt_last j).ne]
        rw [h0, zero_add]
        simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply, map_sum]
        simp only [apply_ite (eval₂ (algebraMap F K) x), map_zero,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        try simp
        try ring
      have hpl : eval₂ (algebraMap F K) x (pderiv (Fin.last n) P) = (d : K) * x (Fin.last n) ^ (d - 1) +
          ∑ i : Fin n, if i.succ = Fin.last n then x i.castSucc ^ (d - 1) else 0 := by
        rw [hP, map_add, eval₂_add]
        congr 1
        · simp [Derivation.leibniz_pow, pderiv_X]
        · simp only [map_sum, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
            Pi.single_apply]
          simp [apply_ite]
      have hPe : eval₂ (algebraMap F K) x P = x (Fin.last n) ^ d + ∑ i : Fin n, x i.castSucc ^ (d - 1) * x i.succ := by
        rw [hP]; simp
      -- pass to ℕ indices
      set y : ℕ → K := fun k => if h : k < n + 1 then x ⟨k, h⟩ else 0 with hy
      have yc : ∀ i : Fin n, x i.castSucc = y i.val := by
        intro i; simp only [hy, dif_pos (show i.val < n + 1 by omega)]; rfl
      have ys : ∀ i : Fin n, x i.succ = y (i.val + 1) := by
        intro i; simp only [hy, dif_pos (show i.val + 1 < n + 1 by omega)]; rfl
      have yl : x (Fin.last n) = y n := by
        simp only [hy, dif_pos (show n < n + 1 by omega)]; rfl
      have hsum : ∀ k : ℕ, ∀ j : Fin (n + 1), j.val = k →
          (∑ i : Fin n, if i.succ = j then x i.castSucc ^ (d - 1) else 0) =
            if 0 < k then y (k - 1) ^ (d - 1) else 0 := by
        intro k j hjk
        split_ifs with hk
        · rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
          · rw [if_pos (Fin.ext (by simp [Fin.succ]; omega)), yc]
          · intro b _ hb
            rw [if_neg]
            intro h
            apply hb
            apply Fin.ext
            have := congrArg Fin.val h
            simp [Fin.succ] at this
            simp; omega
          · simp
        · apply Finset.sum_eq_zero
          intro i _
          rw [if_neg]
          intro h
          have := congrArg Fin.val h
          simp [Fin.succ] at this
          omega
      have h1 : ∀ k < n, ((d - 1 : ℕ) : K) * y k ^ (d - 1 - 1) * y (k + 1) +
          (if 0 < k then y (k - 1) ^ (d - 1) else 0) = 0 := by
        intro k hk
        have := hcon (⟨k, hk⟩ : Fin n).castSucc
        rw [hpj, hsum k _ rfl, yc, ys] at this
        exact this
      have h2 : 0 < n → y (n - 1) ^ (d - 1) = 0 := by
        intro hn0
        have := hcon (Fin.last n)
        rw [hpl, hdK, zero_mul, zero_add, hsum n _ rfl, if_pos hn0] at this
        exact this
      have h3 : y n ^ d + ∑ k ∈ range n, y k ^ (d - 1) * y (k + 1) = 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => y k ^ (d - 1) * y (k + 1)) n, ← yl]
        simp only [← yc, ← ys]
        rw [← hPe]
        exact hPx
      have hall : ∀ k ≤ n, y k = 0 := by
        rcases Nat.lt_or_eq_of_le hd2 with h | h
        · exact alg3 d n (by omega) y h1 h2 h3
        · subst h
          apply alg2 n y
          · intro k hk
            have := h1 k hk
            simpa using this
          · intro hn0; simpa using h2 hn0
          · simpa using h3
      apply hx
      funext i
      have := hall i.val (by omega)
      simp only [hy, dif_pos i.isLt] at this
      simpa using this
  · have hP : P = ∑ i : Fin (n + 1), X (R := F) i ^ d := by
      simp only [P, if_neg hpd]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have := congrArg (MvPolynomial.eval (Pi.single (0 : Fin (n + 1)) (1 : F))) h0
      rw [hP] at this
      simp only [map_sum, map_pow, eval_X, map_zero] at this
      rw [Finset.sum_eq_single 0 (fun i _ hi => by
        rw [Pi.single_apply, if_neg hi, zero_pow (by omega)]) (by simp)] at this
      simp at this
    · rw [hP]
      exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow _ _)
    · intro x hx _
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      refine ⟨i, ?_⟩
      rw [hP]
      have hdK : ((d : ℕ) : K) ≠ 0 := fun h => hpd ((CharP.cast_eq_zero_iff K p d).1 h)
      simp only [map_sum, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]
      simp [apply_ite, hdK, hi]
