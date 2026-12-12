import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H2_R2

-- Credit: @billylubanski
namespace OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H2_R1
open Finset ArithmeticFunction

/-- The zero frequency dominates the higher-prime-power allowance
and a margin of 4k. This only involves single progression sums. -/
def H1 : Prop :=
  ∀ k : ℕ, 256 ≤ k → k % 2 = 1 →
    let X := ((6*k+5 : ℕ) : ℝ)
    let Y := ((12*k+1 : ℕ) : ℝ)
    ((k:ℝ)+1) * (4*k + (Chebyshev.psi X - Chebyshev.theta X) * Real.log Y +
      (Chebyshev.psi Y - Chebyshev.theta Y) * Real.log X) <
    (∑ u ∈ range (k+1), vonMangoldt (6*u+5)) *
      (∑ u ∈ range (k+1), vonMangoldt (12*(k-u)+1))

/-- One-sided estimate on the nonzero Fourier modes modulo k+1.
The second progression is indexed backwards. No absolute values are
taken before summing, so cancellation between frequencies is allowed. -/
def H2 : Prop :=
  ∀ k : ℕ, 256 ≤ k → k % 2 = 1 →
    -(4 * (k:ℝ) * (k+1)) ≤
      (∑ t ∈ (univ : Finset (ZMod (k+1))).erase 0,
        (∑ u ∈ range (k+1), (vonMangoldt (6*u+5) : ℂ) * ZMod.stdAddChar ((u : ZMod (k+1))*t)) *
        (∑ v ∈ range (k+1), (vonMangoldt (12*(k-v)+1) : ℂ) *
          ZMod.stdAddChar (-((v : ZMod (k+1))*t)))).re

/-- Every small odd index already has a witness among the first eight offsets. -/
def H3 : Prop :=
  ∀ j : Fin 128, ∃ u : Fin 8, u.val ≤ 2*j.val+1 ∧
    (6*u.val+5).Prime ∧ (12*(2*j.val+1-u.val)+1).Prime

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-485166.lean#L4393-L4399 (via LTS Wiki)
theorem sum_stdAddChar_mul {m : ℕ} [NeZero m] (r : ZMod m) :
    ∑ a : ZMod m, ZMod.stdAddChar (r * a) = if r = 0 then (m : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst r
    simp [ZMod.card, nsmul_eq_mul]
  · rw [if_neg hr]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hr)

theorem diagonal (k : ℕ) (f g : ℕ → ℝ) :
    (∑ t : ZMod (k+1),
      (∑ u ∈ range (k+1), (f u : ℂ) * ZMod.stdAddChar ((u : ZMod (k+1))*t)) *
      (∑ v ∈ range (k+1), (g v : ℂ) * ZMod.stdAddChar (-((v : ZMod (k+1))*t)))) =
    (((k:ℝ)+1) * ∑ u ∈ range (k+1), f u * g u : ℝ) := by
  let s := range (k+1)
  let T := fun (u v : ℕ) (t : ZMod (k+1)) =>
    (f u : ℂ)*(g v : ℂ)*ZMod.stdAddChar (((u : ZMod (k+1))-(v : ZMod (k+1)))*t)
  calc
    _ = ∑ t : ZMod (k+1), ∑ u ∈ s, ∑ v ∈ s, T u v t := by
      refine sum_congr rfl fun t _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      unfold T
      rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    _ = ∑ u ∈ s, ∑ v ∈ s, ∑ t : ZMod (k+1), T u v t := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      have hu' := mem_range.mp hu
      rw [sum_eq_single_of_mem u hu]
      · unfold T
        rw [← mul_sum, sum_stdAddChar_mul, if_pos (sub_self _)]
        push_cast
        ring
      · intro v hv hne
        have hne' : (u : ZMod (k+1)) - (v : ZMod (k+1)) ≠ 0 := by
          intro hz
          have hm := (ZMod.natCast_eq_natCast_iff u v _).mp (sub_eq_zero.mp hz)
          exact hne (hm.eq_of_lt_of_lt hu' (mem_range.mp hv)).symm
        unfold T
        rw [← mul_sum, sum_stdAddChar_mul, if_neg hne', mul_zero]

/-- Each injective progression loses at most the full higher-power
mass ψ−θ when its non-prime entries are removed. -/
theorem power_loss (k X : ℕ) (p : ℕ → ℕ)
    (hinj : Set.InjOn p (range (k+1))) (hX : ∀ u ≤ k, p u ≤ X) :
    (∑ u ∈ range (k+1), if (p u).Prime then 0 else vonMangoldt (p u)) ≤
      Chebyshev.psi X - Chebyshev.theta X := by
  let w := fun n : ℕ => if n.Prime then 0 else vonMangoldt n
  have he : Chebyshev.psi X - Chebyshev.theta X = ∑ n ∈ Icc 0 X, w n := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
      sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n.Prime
    · simp [w, h, vonMangoldt_apply_prime h]
    · simp [w, h]
  rw [he, ← sum_image (f := w) hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨Nat.zero_le _, hX i (Nat.le_of_lt_succ (mem_range.mp hi))⟩
  · intro n _ _
    unfold w
    split
    · exact le_rfl
    · exact vonMangoldt_nonneg

theorem no_pair_bound (k : ℕ)
    (h : ∀ i ≤ k, ¬ ((6*i+5).Prime ∧ (12*(k-i)+1).Prime)) :
    (∑ i ∈ range (k+1), vonMangoldt (6*i+5) * vonMangoldt (12*(k-i)+1)) ≤
      (Chebyshev.psi (↑(6*k+5 : ℕ)) - Chebyshev.theta (↑(6*k+5 : ℕ))) * Real.log (↑(12*k+1 : ℕ)) +
      (Chebyshev.psi (↑(12*k+1 : ℕ)) - Chebyshev.theta (↑(12*k+1 : ℕ))) * Real.log (↑(6*k+5 : ℕ)) := by
  let X := 6*k+5
  let Y := 12*k+1
  let p := fun i : ℕ => 6*i+5
  let q := fun i : ℕ => 12*(k-i)+1
  have P := power_loss k X p (by
    intro a ha b hb he
    unfold p at he; omega) (by unfold p X; intro i hi; omega)
  have Q := power_loss k Y q (by
    intro a ha b hb he
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    unfold q at he; omega) (by unfold q Y; intro i hi; omega)
  have hx : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by unfold X; omega))
  have hy : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by unfold Y; omega))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right P hy) (mul_le_mul_of_nonneg_right Q hx))
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  have hp : vonMangoldt (p i) ≤ Real.log X := vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast (show 0 < p i by unfold p; omega))
      (by exact_mod_cast (show p i ≤ X by unfold p X; omega)))
  have hq : vonMangoldt (q i) ≤ Real.log Y := vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast (show 0 < q i by unfold q; omega))
      (by exact_mod_cast (show q i ≤ Y by unfold q Y; omega)))
  change vonMangoldt (p i) * vonMangoldt (q i) ≤ _
  by_cases hpi : (p i).Prime
  · have hqi : ¬ (q i).Prime := fun hh => h i hi' ⟨hpi, hh⟩
    rw [if_pos hpi, if_neg hqi, zero_mul, zero_add, mul_comm]
    exact mul_le_mul_of_nonneg_left hp vonMangoldt_nonneg
  · rw [if_neg hpi]
    refine (mul_le_mul_of_nonneg_left hq vonMangoldt_nonneg).trans (le_add_of_nonneg_right ?_)
    exact mul_nonneg (by split; exact le_rfl; exact vonMangoldt_nonneg) hx

end

theorem main : H1 → H2 → H3 →
    OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2.H2 := by
  intro hmean hmodes hsmall k hk _ hedge
  by_contra fail
  have no_pair (i : ℕ) (hi : i ≤ k) : ¬ ((6*i+5).Prime ∧ (12*(k-i)+1).Prime) := by
    intro h
    by_cases he : i < 32 ∨ k-i < 32
    · exact hedge i (k-i) (by omega) he h
    exact fail ⟨i, k-i, by omega, by omega, by omega, h⟩
  have hlarge : 256 ≤ k := by
    by_contra! hlt
    obtain ⟨u, hu, hp, hq⟩ := hsmall ⟨k/2, by omega⟩
    have he : 2 * (⟨k/2, by omega⟩ : Fin 128).val + 1 = k := by
      change 2*(k/2)+1 = k; omega
    rw [he] at hu hq
    exact no_pair u.val hu ⟨hp,hq⟩
  let f := fun i : ℕ => vonMangoldt (6*i+5)
  let g := fun i : ℕ => vonMangoldt (12*(k-i)+1)
  let C := fun t : ZMod (k+1) =>
    (∑ u ∈ range (k+1), (f u : ℂ) * ZMod.stdAddChar ((u : ZMod (k+1))*t)) *
    (∑ v ∈ range (k+1), (g v : ℂ) * ZMod.stdAddChar (-((v : ZMod (k+1))*t)))
  have ha := hmean k hlarge hk
  have hb := hmodes k hlarge hk
  have hc := mul_le_mul_of_nonneg_left (no_pair_bound k no_pair)
    (show 0 ≤ (k:ℝ)+1 by positivity)
  have sumC : (∑ t, C t) = (((k:ℝ)+1) * ∑ i ∈ range (k+1), f i * g i : ℝ) := diagonal k f g
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod (k+1)))] at sumC
  have hz : C 0 = (((∑ i ∈ range (k+1), f i) * ∑ i ∈ range (k+1), g i : ℝ) : ℂ) := by
    simp [C]
  rw [hz] at sumC
  have hd := congrArg Complex.re sumC
  rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at hd
  change -(4 * (k:ℝ) * (k+1)) ≤ (∑ t ∈ univ.erase 0, C t).re at hb
  dsimp only [f, g] at ha hd
  linarith only [ha, hb, hc, hd]

end OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H2_R1
