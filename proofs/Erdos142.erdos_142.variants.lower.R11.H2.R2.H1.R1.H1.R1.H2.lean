import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H1_R1_H1_R1

-- Credit: @NathanNT
open Finset

-- A product dichotomy. If no column works for the prescribed weights,
-- some row has small unweighted average. Its deficit forces another
-- row to gain at least ε/(2·|X|) in density.
private lemma block_choice {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (g : X → Y → ℝ)
    (ε d h : ℝ) (hd : ε ≤ d) (hh0 : 0 ≤ h) (hh : h * Fintype.card X = ε / 2)
    (ht : d * Fintype.card X * Fintype.card Y ≤ ∑ x, ∑ y, g x y) :
    (∃ y, ε / 2 * ∑ x, w x ≤ ∑ x, w x * g x y) ∨
    ∃ x, (d + h) * Fintype.card Y ≤ ∑ y, g x y := by
  classical
  by_contra! hfail
  obtain ⟨hl,hr⟩ := hfail
  have hlow : ∃ a : X, (∑ y, g a y) < ε / 2 * Fintype.card Y := by
    by_contra! hbad
    have hu := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset Y).Nonempty)
      (fun y _ => hl y)
    rw [sum_comm, sum_const, card_univ, nsmul_eq_mul] at hu
    apply (not_le_of_gt hu)
    calc
      _ = ∑ x, w x * (ε / 2 * Fintype.card Y) := by rw [← sum_mul]; ring
      _ ≤ _ := sum_le_sum fun x _ => by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hbad x) (hw x)
  obtain ⟨a,ha⟩ := hlow
  have hu := single_le_sum (f := fun x => (d + h) * Fintype.card Y - ∑ y, g x y)
    (fun x _ => sub_nonneg.mpr (hr x).le) (mem_univ a)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hu
  have hh' := congrArg (fun z : ℝ => z * Fintype.card Y) hh
  have hlo := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (Fintype.card Y))
  have hz := mul_nonneg hh0 (Nat.cast_nonneg (α := ℝ) (Fintype.card Y))
  linarith

private lemma block_density (k m : ℕ) [NeZero k] (w : (Fin m → Fin k) → ℝ)
    (hw : ∀ x, 0 ≤ w x) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ g : (Fin n → Fin k) → ℝ, (∀ y, g y ≤ 1) →
      ε * Fintype.card (Fin n → Fin k) ≤ ∑ y, g y →
      ∃ c : Fin n → Fin k ⊕ Fin m, (∀ i, ∃ p, c p = Sum.inr i) ∧
        ε / 2 * (∑ x, w x) ≤ ∑ x, w x * g (fun p => (c p).elim id x) := by
  let h := ε / 2 / Fintype.card (Fin m → Fin k)
  have hc : 0 < (Fintype.card (Fin m → Fin k) : ℝ) := by positivity
  have hh : h * Fintype.card (Fin m → Fin k) = ε / 2 :=
    div_mul_cancel₀ _ hc.ne'
  have hh0 : 0 < h := by unfold h; positivity
  obtain ⟨t,ht⟩ := exists_nat_gt (1 / h)
  have hth := (div_lt_iff₀ hh0).mp ht
  -- With p fresh blocks remaining, a failed choice has already
  -- increased the required density once for every discarded block.
  suffices step : ∀ p : ℕ, p ≤ t → ∃ n : ℕ, ∀ g : (Fin n → Fin k) → ℝ,
      (∀ y, g y ≤ 1) →
      (ε + ((t-p : ℕ) : ℝ) * h) * Fintype.card (Fin n → Fin k) ≤ ∑ y, g y →
      ∃ c : Fin n → Fin k ⊕ Fin m, (∀ i, ∃ p, c p = Sum.inr i) ∧
        ε / 2 * (∑ x, w x) ≤ ∑ x, w x * g (fun p => (c p).elim id x) by
    simpa only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] using step t le_rfl
  intro p
  induction p with
  | zero =>
    intro _
    refine ⟨0, ?_⟩
    intro g hg hsum
    have hx : (∑ y, g y) ≤ ∑ _y : Fin 0 → Fin k, (1 : ℝ) :=
      sum_le_sum fun y _ => hg y
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at hx
    rw [Nat.sub_zero] at hsum
    have hc' : 0 < (Fintype.card (Fin 0 → Fin k) : ℝ) := by positivity
    exact False.elim ((not_le_of_gt (show (1 : ℝ) < ε + t * h by linarith))
      (le_of_mul_le_mul_right (by rw [one_mul]; exact hsum.trans hx) hc'))
  | succ p ih =>
    intro hp
    obtain ⟨n,ih⟩ := ih (by omega)
    refine ⟨m+n, ?_⟩
    intro g hg hsum
    let d := ε + ((t-(p+1) : ℕ) : ℝ) * h
    let e := Fin.appendEquiv (α := Fin k) m n
    have ht' : d * Fintype.card (Fin m → Fin k) * Fintype.card (Fin n → Fin k) ≤
        ∑ x : Fin m → Fin k, ∑ y : Fin n → Fin k, g (Fin.append x y) := by
      rw [← Fintype.sum_prod_type' (fun x y => g (Fin.append x y)), mul_assoc,
        ← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr e]
      exact hsum.trans_eq (Equiv.sum_comp e g).symm
    have hd : ε ≤ d := le_add_of_nonneg_right (by positivity)
    rcases block_choice w hw (fun x y => g (Fin.append x y)) ε d h hd hh0.le hh ht' with
      ⟨y,hy⟩ | ⟨x,hx⟩
    · let c : Fin (m+n) → Fin k ⊕ Fin m := Fin.append Sum.inr (Sum.inl ∘ y)
      have he (x : Fin m → Fin k) : (fun i => (c i).elim id x) = Fin.append x y := by
        funext i
        induction i using Fin.addCases <;> simp [c]
      refine ⟨c,fun i => ⟨Fin.castAdd n i, by simp [c]⟩, ?_⟩
      simp_rw [he]
      exact hy
    · have hstep : ε + ((t-p : ℕ) : ℝ) * h = d + h := by
        rw [show t-p = t-(p+1)+1 by omega, Nat.cast_add, Nat.cast_one]
        unfold d
        ring
      obtain ⟨c,hc',hweight⟩ := ih (fun y => g (Fin.append x y)) (fun _ => hg _)
        (by rw [hstep]; exact hx)
      let c' : Fin (m+n) → Fin k ⊕ Fin m := Fin.append (Sum.inl ∘ x) c
      have he (z : Fin m → Fin k) :
          (fun i => (c' i).elim id z) = Fin.append x (fun p => (c p).elim id z) := by
        funext i
        induction i using Fin.addCases <;> simp [c']
      refine ⟨c', ?_, ?_⟩
      · intro i
        obtain ⟨j,hj⟩ := hc' i
        exact ⟨Fin.natAdd m j, by simp [c', hj]⟩
      · simp_rw [he]
        exact hweight

-- The argument never uses the special form of a profile beyond
-- nonnegativity, so it also covers empty coordinate blocks.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H1_R1_H1_R1.H2 := by
  classical
  intro k hk ε hε m weight
  have : NeZero k := ⟨by omega⟩
  have hw (x : Fin m → Fin k) : 0 ≤ weight x := by unfold weight; positivity
  obtain ⟨n,hn⟩ := block_density k m weight hw ε hε
  refine ⟨n, ?_⟩
  intro B hB
  let g := fun y : Fin n → Fin k => if y ∈ B then (1 : ℝ) else 0
  have hg (y) : g y ≤ 1 := by unfold g;split <;> norm_num
  have hs : ε * Fintype.card (Fin n → Fin k) ≤ ∑ y, g y := by
    simpa [g,Fintype.card_fun,← sum_filter] using hB
  obtain ⟨c,hc,hwc⟩ := hn g hg hs
  refine ⟨c,hc,univ.filter (fun x => (fun i => (c i).elim id x) ∈ B),?_,?_⟩
  · simpa only [g,mul_ite,mul_one,mul_zero,← sum_filter] using hwc
  · exact fun _ hx => (mem_filter.mp hx).2
