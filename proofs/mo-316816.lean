import OMAStatements.S_mo_316816

/-!
# Acceleration of sequences with inverse-logarithm asymptotic expansions

Source: https://mathoverflow.net/questions/316816

Given `b g = ∑ t : Fin (T + 1), c t * (Real.log g)⁻¹ ^ t + O(g⁻¹)`, substituting
`g ^ (i + 1)` replaces `(Real.log g)⁻¹` by `node i * (Real.log g)⁻¹` for `g ≥ 2`,
where `node i = (i + 1)⁻¹`. By Lagrange interpolation on the distinct nodes `node i`,
weighted combination by `weight i = (Lagrange.basis Finset.univ node i).eval 0` eliminates
all powers `t ≥ 1` while preserving the constant term `c 0`, leaving an `O(g⁻¹)` remainder.
-/

namespace OMA.P_mo_316816

open Filter Asymptotics Finset

private lemma node_injective (T : ℕ) : Function.Injective (OMA.S_mo_316816.node (T := T)) := by
  intro i j hij
  have heq : ((i.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) :=
    inv_injective hij
  exact Fin.ext (by exact_mod_cast Nat.succ.inj (Nat.cast_injective heq))

private lemma sum_weight_mul_node_pow (T : ℕ) (t : Fin (T + 1)) :
    (∑ i : Fin (T + 1), OMA.S_mo_316816.weight i * (OMA.S_mo_316816.node i) ^ t.val) =
      if t = 0 then 1 else 0 := by
  let p : Polynomial ℝ := Polynomial.X ^ t.val
  have hdeg : p.degree < ↑(Finset.univ : Finset (Fin (T + 1))).card := by
    have h1 : p.degree ≤ (t.val : WithBot ℕ) := Polynomial.degree_X_pow_le t.val
    have h2 : (t.val : WithBot ℕ) < ((T + 1 : ℕ) : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr t.isLt
    simpa [Finset.card_univ, Fintype.card_fin] using lt_of_le_of_lt h1 h2
  have hinj : Set.InjOn (OMA.S_mo_316816.node (T := T))
      ↑(Finset.univ : Finset (Fin (T + 1))) :=
    (node_injective T).injOn
  have hinterp := Lagrange.eq_interpolate hinj hdeg
  have heval := congrArg (Polynomial.eval (0 : ℝ)) hinterp
  rw [Lagrange.interpolate_apply] at heval
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, p] at heval
  have hsum : (∑ i : Fin (T + 1),
      OMA.S_mo_316816.weight i * (OMA.S_mo_316816.node i) ^ t.val) = (0 : ℝ) ^ t.val := by
    convert heval.symm using 2 with i
    rw [mul_comm, OMA.S_mo_316816.weight]
  rw [hsum]
  by_cases ht : t = 0
  · subst ht
    simp
  · have hpos : t.val ≠ 0 := by
      intro h0
      exact ht (Fin.ext h0)
    simp [ht, zero_pow hpos]

private lemma sum_weight_b_eq (T : ℕ) (b : ℕ → ℝ) (c : Fin (T + 1) → ℝ) :
    ∀ g : ℕ,
      (∑ i : Fin (T + 1), OMA.S_mo_316816.weight i * b (g ^ (i.val + 1))) - c 0 =
        ∑ i : Fin (T + 1), OMA.S_mo_316816.weight i *
          (b (g ^ (i.val + 1)) -
            ∑ t : Fin (T + 1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val) := by
  intro g
  have hmain_sum : (∑ i : Fin (T + 1), OMA.S_mo_316816.weight i *
      ∑ t : Fin (T + 1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val) = c 0 := by
    have hterm : ∀ i : Fin (T + 1), ∀ t : Fin (T + 1),
        OMA.S_mo_316816.weight i * (c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val) =
          (c t * (Real.log (g : ℝ))⁻¹ ^ t.val) *
            (OMA.S_mo_316816.weight i * (OMA.S_mo_316816.node i) ^ t.val) := by
      intro i t
      have hlog : Real.log ((g ^ (i.val + 1) : ℕ) : ℝ) =
          ((i.val + 1 : ℕ) : ℝ) * Real.log (g : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      rw [hlog, mul_inv, OMA.S_mo_316816.node, mul_pow]
      ring
    simp_rw [Finset.mul_sum, hterm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_weight_mul_node_pow]
    rw [Finset.sum_eq_single (0 : Fin (T + 1))]
    · simp
    · intro t _ ht
      simp [ht]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  rw [← hmain_sum]
  simp_rw [mul_sub, Finset.sum_sub_distrib]

private lemma inv_pow_isBigO_inv (p : ℕ) (hp : 0 < p) :
    (fun g : ℕ => ((g ^ p : ℕ) : ℝ)⁻¹) =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with g hg
  have hpos_g : (0 : ℝ) < (g : ℝ) := by positivity
  have hle : (g : ℝ) ≤ ((g ^ p : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_self_pow (Nat.ne_of_gt hp) g
  have hinv_le : ((g ^ p : ℕ) : ℝ)⁻¹ ≤ (g : ℝ)⁻¹ :=
    inv_anti₀ hpos_g hle
  have hinv_nonneg : 0 ≤ ((g ^ p : ℕ) : ℝ)⁻¹ := by positivity
  rw [one_mul, Real.norm_of_nonneg hinv_nonneg, Real.norm_of_nonneg (inv_nonneg.mpr hpos_g.le)]
  exact hinv_le

private lemma isBigO_finset_sum {ι α E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {l : Filter α} {s : Finset ι} {f : ι → α → E} {g : α → F}
    (hf : ∀ i ∈ s, f i =O[l] g) :
    (fun x => ∑ i ∈ s, f i x) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isBigO_zero]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma prove_main (T : ℕ) (b : ℕ → ℝ) (c : Fin (T + 1) → ℝ)
    (hb : (fun g => b g - ∑ t : Fin (T + 1), c t * (Real.log (g : ℝ))⁻¹ ^ t.val)
      =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹)) :
    (fun g => (∑ i : Fin (T + 1), OMA.S_mo_316816.weight i * b (g ^ (i.val + 1))) - c 0)
      =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
  let r : ℕ → ℝ := fun g => b g - ∑ t : Fin (T + 1), c t * (Real.log (g : ℝ))⁻¹ ^ t.val
  have hr : r =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := hb
  have hsum : (fun g : ℕ => ∑ i : Fin (T + 1), OMA.S_mo_316816.weight i * r (g ^ (i.val + 1)))
      =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
    refine isBigO_finset_sum fun i _ => ?_
    have hp : Tendsto (fun g : ℕ => g ^ (i.val + 1)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M =>
        ⟨M, fun g hg => hg.trans (Nat.le_self_pow (Nat.succ_ne_zero _) g)⟩
    have hcomp : (fun g : ℕ => r (g ^ (i.val + 1))) =O[atTop]
        (fun g : ℕ => ((g ^ (i.val + 1) : ℕ) : ℝ)⁻¹) :=
      hr.comp_tendsto hp
    have hbound := hcomp.trans (inv_pow_isBigO_inv (i.val + 1) (Nat.succ_pos _))
    exact hbound.const_mul_left (OMA.S_mo_316816.weight i)
  refine hsum.congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun g => (sum_weight_b_eq T b c g).symm

end OMA.P_mo_316816

/-- Proves that evaluating `b` along `g ^ (i + 1)` with Lagrange weights at `0` removes all
`c t * (log g)⁻¹ ^ t` terms for `t ≥ 1` and preserves `O(g⁻¹)` convergence to `c 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_316816.main :=
  OMA.P_mo_316816.prove_main
