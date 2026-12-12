import OMAStatements.S_mo_131914
import Mathlib

/-!
The hand-rolled sum `finSumQ` is the `Finset` sum over `Fin n`. The scaling statements are
termwise identities. For the pullback statements, the only non-formal input is the
contraction `∑ m, P b m * Q m r = δ b r`, packaged as
`∑ m, ∑ b, ∑ r, A b m * B m r * H b r = ∑ b, H b b`; every identity is then obtained by
bringing the left side into that shape (commuting finite sums and distributing products)
and reordering the remaining sums.
-/

open OMA.S_mo_131914 in
theorem OMA.solution : type_of% @OMA.S_mo_131914.main := by
  have hF : ∀ (n : ℕ) (f : Fin n → ℚ), finSumQ n f = ∑ i, f i := by
    intro n
    induction n with
    | zero =>
      intro f
      simp [finSumQ]
    | succ n ih =>
      intro f
      rw [finSumQ, ih, Fin.sum_univ_succ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n c ginv dg dgamma hc
    have hchr : christoffel (fun a b => c⁻¹ * ginv a b) (fun r a b => c * dg r a b)
        = christoffel ginv dg := by
      funext k i j
      simp only [christoffel, hF]
      refine congrArg (fun t => (1 / 2 : ℚ) * t) (Finset.sum_congr rfl fun m _ => ?_)
      have h1 : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
      linear_combination (ginv k m * (dg i j m + dg j i m - dg m i j)) * h1
    refine ⟨fun k i j => congrFun (congrFun (congrFun hchr k) i) j, ?_, ?_, ?_⟩
    · intro l i j k
      rw [hchr]
    · intro i k
      rw [hchr]
    · rw [hchr]
      simp only [scalarCurv, hF, Finset.mul_sum, mul_assoc]
  · intro n c a gDot ric hc hg
    refine ⟨fun i j => ?_, ?_⟩
    · rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      exact hg i j
    · rintro ⟨i, j, hr⟩ h
      have h1 := h i j
      rw [hg i j] at h1
      have h2 : (c * a - 1) * ric i j = 0 := by linear_combination (-1 / 2 : ℚ) * h1
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h3)
      · exact absurd h3 hr
  · intro n P Q g ginv dg dgamma hPQ hQP
    have hPQ' : ∀ i j : Fin n, ∑ k, P i k * Q k j = kronecker i j := by
      intro i j
      have h := hPQ i j
      simp only [matMul, hF] at h
      exact h
    have hQP' : ∀ i j : Fin n, ∑ k, Q i k * P k j = kronecker i j := by
      intro i j
      have h := hQP i j
      simp only [matMul, hF] at h
      exact h
    have hk : ∀ i j : Fin n, kronecker i j = kronecker j i := by
      intro i j
      unfold kronecker
      by_cases h : i = j
      · subst h
        rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    have T1 : ∀ (a : Fin n) (F : Fin n → ℚ), ∑ b, kronecker a b * F b = F a := by
      intro a F
      simp [kronecker]
    have L : ∀ (A B : Fin n → Fin n → ℚ),
        (∀ i j : Fin n, ∑ k, A i k * B k j = kronecker i j) →
        ∀ H : Fin n → Fin n → ℚ,
          ∑ m, ∑ b, ∑ r, A b m * B m r * H b r = ∑ b, H b b := by
      intro A B hAB H
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      have e : ∀ r : Fin n, ∑ m, A b m * B m r * H b r = kronecker b r * H b r := by
        intro r
        rw [← Finset.sum_mul, hAB]
      exact (Finset.sum_congr rfl fun r _ => e r).trans (T1 b (H b))
    -- contraction of the inverse metric against a pulled-back three-tensor
    have hB : ∀ (E : Fin n → Fin n → Fin n → ℚ) (k x y : Fin n),
        ∑ m, (∑ a, ∑ b, Q k a * Q m b * ginv a b)
            * (∑ c, ∑ a, ∑ b, P c x * P a y * P b m * E c a b)
          = ∑ r, ∑ a, ∑ b, Q k r * P a x * P b y * ∑ m, ginv r m * E a b m := by
      intro E k x y
      have stepB : ∀ m : Fin n, (∑ a, ∑ b, Q k a * Q m b * ginv a b)
            * (∑ c, ∑ a, ∑ b, P c x * P a y * P b m * E c a b)
          = ∑ b, ∑ r, P b m * Q m r
              * ((∑ a, Q k a * ginv a r) * (∑ c, ∑ a, P c x * P a y * E c a b)) := by
        intro m
        have l1 : (∑ a, ∑ b, Q k a * Q m b * ginv a b)
            = ∑ r, Q m r * ∑ a, Q k a * ginv a r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
        have l2 : (∑ b, P b m * ∑ c, ∑ a, P c x * P a y * E c a b)
            = ∑ c, ∑ a, ∑ b, P c x * P a y * P b m * E c a b := by
          calc (∑ b, P b m * ∑ c, ∑ a, P c x * P a y * E c a b)
              = ∑ b, ∑ c, ∑ a, P c x * P a y * P b m * E c a b := by
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                ring
            _ = ∑ c, ∑ a, ∑ b, P c x * P a y * P b m * E c a b := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_comm]
        rw [l1, ← l2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      calc ∑ m, (∑ a, ∑ b, Q k a * Q m b * ginv a b)
              * (∑ c, ∑ a, ∑ b, P c x * P a y * P b m * E c a b)
          = ∑ m, ∑ b, ∑ r, P b m * Q m r
              * ((∑ a, Q k a * ginv a r) * (∑ c, ∑ a, P c x * P a y * E c a b)) :=
            Finset.sum_congr rfl fun m _ => stepB m
        _ = ∑ b, (∑ a, Q k a * ginv a b) * (∑ c, ∑ a, P c x * P a y * E c a b) :=
            L P Q hPQ' (fun b r => (∑ a, Q k a * ginv a r)
              * (∑ c, ∑ a, P c x * P a y * E c a b))
        _ = ∑ m, ∑ r, ∑ a, ∑ b, Q k r * P a x * P b y * (ginv r m * E a b m) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            ring
        _ = ∑ r, ∑ a, ∑ b, Q k r * P a x * P b y * ∑ m, ginv r m * E a b m := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
    -- contraction of two pulled-back (1,2)-tensors
    have hC : ∀ (G : Fin n → Fin n → Fin n → ℚ) (l i j k : Fin n),
        ∑ m, (∑ r, ∑ a, ∑ b, Q l r * P a j * P b m * G r a b)
            * (∑ r, ∑ a, ∑ b, Q m r * P a i * P b k * G r a b)
          = ∑ r, ∑ a, ∑ b, ∑ c, Q l r * P a i * P b j * P c k * ∑ m, G r b m * G m a c := by
      intro G l i j k
      have stepC : ∀ m : Fin n, (∑ r, ∑ a, ∑ b, Q l r * P a j * P b m * G r a b)
            * (∑ r, ∑ a, ∑ b, Q m r * P a i * P b k * G r a b)
          = ∑ b, ∑ r, P b m * Q m r
              * ((∑ s, ∑ a, Q l s * P a j * G s a b)
                * (∑ a, ∑ c, P a i * P c k * G r a c)) := by
        intro m
        have l1 : (∑ b, P b m * ∑ s, ∑ a, Q l s * P a j * G s a b)
            = ∑ r, ∑ a, ∑ b, Q l r * P a j * P b m * G r a b := by
          calc (∑ b, P b m * ∑ s, ∑ a, Q l s * P a j * G s a b)
              = ∑ b, ∑ r, ∑ a, Q l r * P a j * P b m * G r a b := by
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                ring
            _ = ∑ r, ∑ a, ∑ b, Q l r * P a j * P b m * G r a b := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.sum_comm]
        have l2 : (∑ r, ∑ a, ∑ b, Q m r * P a i * P b k * G r a b)
            = ∑ r, Q m r * ∑ a, ∑ c, P a i * P c k * G r a c := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          ring
        rw [← l1, l2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      calc ∑ m, (∑ r, ∑ a, ∑ b, Q l r * P a j * P b m * G r a b)
              * (∑ r, ∑ a, ∑ b, Q m r * P a i * P b k * G r a b)
          = ∑ m, ∑ b, ∑ r, P b m * Q m r
              * ((∑ s, ∑ a, Q l s * P a j * G s a b)
                * (∑ a, ∑ c, P a i * P c k * G r a c)) :=
            Finset.sum_congr rfl fun m _ => stepC m
        _ = ∑ t, (∑ s, ∑ a, Q l s * P a j * G s a t)
              * (∑ a, ∑ c, P a i * P c k * G t a c) :=
            L P Q hPQ' (fun b r => (∑ s, ∑ a, Q l s * P a j * G s a b)
              * (∑ a, ∑ c, P a i * P c k * G r a c))
        _ = ∑ m, ∑ r, ∑ a, ∑ b, ∑ c,
              Q l r * P a i * P b j * P c k * (G r b m * G m a c) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            ring
        _ = ∑ r, ∑ a, ∑ b, ∑ c,
              Q l r * P a i * P b j * P c k * ∑ m, G r b m * G m a c := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
    have hsw : ∀ (l i j k : Fin n) (Z : Fin n → Fin n → Fin n → Fin n → ℚ),
        ∑ r, ∑ a, ∑ b, ∑ c, Q l r * P a i * P b k * P c j * Z r a b c
          = ∑ r, ∑ a, ∑ b, ∑ c, Q l r * P a i * P b j * P c k * Z r a c b := by
      intro l i j k Z
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      ring
    have hR : ∀ l i j k : Fin n,
        riemannTensor (pullTensor12 P Q (christoffel ginv dg))
          (fun d r a b => pullTensor13 P Q (fun r' a' b' c' => dgamma b' r' a' c') r a d b)
          l i j k =
        pullTensor13 P Q (riemannTensor (christoffel ginv dg) dgamma) l i j k := by
      intro l i j k
      simp only [riemannTensor, pullTensor12, pullTensor13, hF]
      rw [Finset.sum_sub_distrib, hC (christoffel ginv dg) l i j k,
        hC (christoffel ginv dg) l i k j,
        hsw l i j k (fun r a b c => dgamma b r a c),
        hsw l i j k (fun r a b c => ∑ m, christoffel ginv dg r b m * christoffel ginv dg m a c)]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add, mul_sub]
    refine ⟨?_, ?_, hR, ?_⟩
    · intro hg i j
      have hg' : ∀ i j : Fin n, ∑ k, g i k * ginv k j = kronecker i j := by
        intro i j
        have h := hg i j
        simp only [matMul, hF] at h
        exact h
      simp only [matMul, pullTensor02, pullTensor20, hF]
      have stepA : ∀ k : Fin n, (∑ a, ∑ b, P a i * P b k * g a b)
            * (∑ a, ∑ b, Q k a * Q j b * ginv a b)
          = ∑ b, ∑ r, P b k * Q k r
              * ((∑ a, P a i * g a b) * (∑ d, Q j d * ginv r d)) := by
        intro k
        have l1 : (∑ a, ∑ b, P a i * P b k * g a b)
            = ∑ b, P b k * ∑ a, P a i * g a b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
        have l2 : (∑ a, ∑ b, Q k a * Q j b * ginv a b)
            = ∑ r, Q k r * ∑ d, Q j d * ginv r d := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          ring
        rw [l1, l2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      calc ∑ k, (∑ a, ∑ b, P a i * P b k * g a b)
              * (∑ a, ∑ b, Q k a * Q j b * ginv a b)
          = ∑ k, ∑ b, ∑ r, P b k * Q k r
              * ((∑ a, P a i * g a b) * (∑ d, Q j d * ginv r d)) :=
            Finset.sum_congr rfl fun k _ => stepA k
        _ = ∑ b, (∑ a, P a i * g a b) * (∑ d, Q j d * ginv b d) :=
            L P Q hPQ' (fun b r => (∑ a, P a i * g a b) * (∑ d, Q j d * ginv r d))
        _ = ∑ b, ∑ a, ∑ d, g a b * ginv b d * (P a i * Q j d) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            ring
        _ = ∑ a, P a i * Q j a := L g ginv hg' (fun a d => P a i * Q j d)
        _ = ∑ a, Q j a * P a i := Finset.sum_congr rfl fun a _ => mul_comm _ _
        _ = kronecker j i := hQP' j i
        _ = kronecker i j := hk j i
    · intro k i j
      simp only [christoffel, pullTensor20, pullDG, pullTensor12, hF]
      have B1 : ∀ m : Fin n,
          (∑ c, ∑ a, ∑ b, P c i * P a j * P b m * dg c a b)
            + (∑ c, ∑ a, ∑ b, P c j * P a i * P b m * dg c a b)
            - (∑ c, ∑ a, ∑ b, P c m * P a i * P b j * dg c a b)
          = ∑ c, ∑ a, ∑ b, P c i * P a j * P b m * (dg c a b + dg a c b - dg b c a) := by
        intro m
        have e2 : (∑ c, ∑ a, ∑ b, P c j * P a i * P b m * dg c a b)
            = ∑ c, ∑ a, ∑ b, P c i * P a j * P b m * dg a c b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => ?_
          ring
        have e3 : (∑ c, ∑ a, ∑ b, P c m * P a i * P b j * dg c a b)
            = ∑ c, ∑ a, ∑ b, P c i * P a j * P b m * dg b c a := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
        rw [e2, e3]
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [B1]
      rw [hB (fun c a b => dg c a b + dg a c b - dg b c a) k i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    · intro i k
      simp only [ricciTensor, pullTensor02, hF]
      simp only [hR]
      simp only [pullTensor13, hF]
      have stepD : ∀ l : Fin n,
          (∑ b, ∑ r, P b l * Q l r
            * ∑ a, ∑ c, P a i * P c k * riemannTensor (christoffel ginv dg) dgamma r a b c)
          = ∑ r, ∑ a, ∑ b, ∑ c, Q l r * P a i * P b l * P c k
              * riemannTensor (christoffel ginv dg) dgamma r a b c := by
        intro l
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
      calc ∑ l, ∑ r, ∑ a, ∑ b, ∑ c, Q l r * P a i * P b l * P c k
              * riemannTensor (christoffel ginv dg) dgamma r a b c
          = ∑ l, ∑ b, ∑ r, P b l * Q l r
              * ∑ a, ∑ c, P a i * P c k
                * riemannTensor (christoffel ginv dg) dgamma r a b c :=
            Finset.sum_congr rfl fun l _ => (stepD l).symm
        _ = ∑ b, ∑ a, ∑ c, P a i * P c k
              * riemannTensor (christoffel ginv dg) dgamma b a b c :=
            L P Q hPQ' (fun b r => ∑ a, ∑ c, P a i * P c k
              * riemannTensor (christoffel ginv dg) dgamma r a b c)
        _ = ∑ a, ∑ c, P a i * P c k
              * ∑ l, riemannTensor (christoffel ginv dg) dgamma l a l c := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
  · intro n c lam g0 gFlow i j k
    show ((k + 1 : ℕ) : ℚ) * (if k + 1 = 0 then c * g0 i j
        else if k + 1 = 1 then -2 * lam * g0 i j else 0)
      = if k = 0 then -2 * (lam * g0 i j) else 0
    rw [if_neg (Nat.succ_ne_zero k)]
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl, if_pos rfl]
      push_cast
      ring
    · rw [if_neg (by omega), if_neg hk, mul_zero]
