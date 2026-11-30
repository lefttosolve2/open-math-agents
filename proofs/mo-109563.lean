import OMAStatements.S_mo_109563

open OMA.S_mo_109563
open Matrix Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_109563.main := by
  classical
  intro n Q v hQ _hrow hv htotal hlim
  let r (s : ℕ) (i : Fin n) := ∑ j, (Q ^ s) i j
  let T (m : ℕ) := ∑ j, mass Q v m j
  have hp (s : ℕ) (i j : Fin n) : 0 ≤ (Q ^ s) i j := by
    induction s generalizing i j with
    | zero => simp [Matrix.one_apply]; split <;> norm_num
    | succ s ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hQ k j)
  have hm (m : ℕ) (i : Fin n) : 0 ≤ mass Q v m i := by
    simpa only [mass, Matrix.vecMul, dotProduct] using
      (Finset.sum_nonneg (s := Finset.univ) fun j _ => mul_nonneg (hv j) (hp m j i))
  have step (m s : ℕ) : T (m+s) = ∑ i, mass Q v m i * r s i := by
    dsimp only [T, r, mass]
    rw [pow_add, ← Matrix.vecMul_vecMul]
    simp only [Matrix.vecMul, dotProduct,
      Finset.mul_sum]
    exact Finset.sum_comm
  have hr (s : ℕ) (i : Fin n) : 0 ≤ r s i :=
    Finset.sum_nonneg fun j _ => hp s i j
  have hT : Tendsto T atTop (𝓝 0) := hlim
  have eventual (i : Fin n) :
      ∀ᶠ s : ℕ in atTop, (∃ m, 0 < mass Q v m i) → r s i ≤ 1 / 2 := by
    by_cases hi : ∃ m, 0 < mass Q v m i
    · obtain ⟨m, hmi⟩ := hi
      have hpos : 0 < mass Q v m i / 2 := by positivity
      obtain ⟨b, hb⟩ := eventually_atTop.mp ((tendsto_order.1 hT).2 _ hpos)
      filter_upwards [eventually_ge_atTop b] with s hs _
      have hbound : mass Q v m i * r s i ≤ T (m+s) := by
        rw [step]
        exact Finset.single_le_sum (f := fun j => mass Q v m j * r s j)
          (fun j _ => mul_nonneg (hm m j) (hr s j)) (Finset.mem_univ i)
      have hsmall := hb (m+s) (by omega)
      by_contra! hn
      have := mul_lt_mul_of_pos_left hn hmi
      linarith
    · exact Filter.Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨s₀, hs₀⟩ := ((Filter.eventually_all.mpr eventual).and
    (eventually_gt_atTop (0 : ℕ))).exists
  have existsBlock : ∃ s, halfBlock Q v s := ⟨s₀, hs₀.2, hs₀.1⟩
  let s := Nat.find existsBlock
  have hs : halfBlock Q v s := Nat.find_spec existsBlock
  have geometric (k : ℕ) : T (s*k) ≤ (1/2 : ℝ)^k := by
    induction k with
    | zero => simpa [T, mass] using htotal
    | succ k ih =>
      rw [Nat.mul_succ, step, pow_succ]
      calc
        _ ≤ ∑ i, mass Q v (s*k) i * (1/2 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : 0 < mass Q v (s*k) i
          · exact mul_le_mul_of_nonneg_left (hs.2 i ⟨s*k, hi⟩) (hm (s*k) i)
          · have hz := le_antisymm (le_of_not_gt hi) (hm (s*k) i)
            simp [hz]
        _ = T (s*k) * (1/2 : ℝ) := by simp only [T, Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by norm_num)
  refine ⟨s, Nat.isLeast_find existsBlock, geometric, ?_⟩
  intro ε hε
  let k := ⌈ε⁻¹⌉₊
  have hk : ε⁻¹ ≤ (k : ℝ) := Nat.le_ceil _
  have hp' (l : ℕ) : (l : ℝ) + 1 ≤ 2 ^ l := by
    induction l with
    | zero => norm_num
    | succ l ih =>
      rw [Nat.cast_succ, pow_succ]
      have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg _
      linarith
  have hinv : ε⁻¹ ≤ (2 : ℝ)^k := by linarith [hp' k]
  change T (s*k) ≤ ε
  refine (geometric k).trans ?_
  rw [_root_.one_div_pow, div_le_iff₀ (by positivity)]
  have := (inv_le_iff_one_le_mul₀ hε).mp hinv
  simpa [mul_comm] using this
