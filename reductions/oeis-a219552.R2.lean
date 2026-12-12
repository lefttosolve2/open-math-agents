import OMAStatements.S_oeis_a219552

/-!
Two-step adjacent merges `f (f x) = f (f (x + 1)) = z > 0` reduce consecutive
permanent survivors `(x, x + 1)` to single permanent values `z` lying in the
two-step merge locus. Hypothesis `H1` characterizes that merge locus by an
exact subtraction-free Diophantine system in canonical coprime parameters
`(u, v, q, g, t)` with `z = g * t * u * v`, and `H2` asserts unbounded
permanent survivors on that Diophantine variety.
-/

namespace OMA.R_oeis_a219552_R2

open OMA.S_oeis_a219552 (f P a d)

private theorem f_zero : f 0 = 0 := by
  unfold f
  simp

private theorem f_bracket {m r : ℕ} (hr : r ≤ 2 * m) : f (m ^ 2 + r) = m * r := by
  unfold f
  have hs : Nat.sqrt (m ^ 2 + r) = m := by
    symm
    apply Nat.eq_sqrt'.mpr
    constructor
    · omega
    · rw [show (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 by ring]
      omega
  rw [hs, Nat.add_sub_cancel_left]

private theorem survive_preimage {x : ℕ} (hx : 0 < x) (hf : P (f x)) : P x := by
  refine ⟨hx, ?_⟩
  intro k
  cases k with
  | zero => simpa only [Function.iterate_zero, id_eq] using hx.ne'
  | succ k => simpa only [Function.iterate_succ_apply] using hf.2 k

private theorem survive_two_step {x z : ℕ} (hxz : f (f x) = z) (hpz : P z) : P x := by
  have hz_pos : 0 < z := hpz.1
  have hfx_pos : 0 < f x := by
    rcases Nat.eq_zero_or_pos (f x) with h0 | h0
    · rw [h0, f_zero] at hxz
      omega
    · exact h0
  have hx_pos : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · rw [h0, f_zero] at hfx_pos
      omega
    · exact h0
  have hpfx : P (f x) := survive_preimage hfx_pos (hxz.symm ▸ hpz)
  exact survive_preimage hx_pos hpfx

private theorem survive_eight : P 8 := by
  have hs : Nat.sqrt 8 = 2 := by
    symm
    apply Nat.eq_sqrt'.mpr
    norm_num
  have he : f 8 = 8 := by
    unfold f
    rw [hs]
    norm_num
  refine ⟨by norm_num, ?_⟩
  intro k
  induction k with
  | zero => simpa only [Function.iterate_zero, id_eq] using (by norm_num : (8 : ℕ) ≠ 0)
  | succ k ih => simpa only [Function.iterate_succ_apply, he] using ih

private theorem preimage_one {m : ℕ} (hm : P m) : P (m ^ 2 + 1) := by
  apply survive_preimage (by omega)
  simpa only [f_bracket (m := m) (r := 1) (by have := hm.1; omega), Nat.mul_one] using hm

private theorem infiniteP : (Set.ofPred P).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  have h : ∃ m : ℕ, P m ∧ B < m := by
    induction B with
    | zero => exact ⟨8, survive_eight, by omega⟩
    | succ B ih =>
      obtain ⟨m, hm, hlt⟩ := ih
      have hpow : m ≤ m ^ 2 := by
        simpa using Nat.pow_le_pow_right hm.1 (by omega : 1 ≤ 2)
      exact ⟨m ^ 2 + 1, preimage_one hm, by omega⟩
  exact h

private theorem index_of_pair {x : ℕ} (hx : P x) (hy : P (x + 1)) :
    ∃ j : ℕ, Nat.nth P j = x ∧ Nat.nth P (j + 1) = x + 1 := by
  obtain ⟨j, _, hj⟩ := Nat.exists_lt_card_nth_eq hx
  obtain ⟨k, _, hk⟩ := Nat.exists_lt_card_nth_eq hy
  have hjk : j < k := (Nat.nth_lt_nth infiniteP).mp (by omega)
  have hlt : Nat.nth P j < Nat.nth P (j + 1) := Nat.nth_strictMono infiniteP (by omega)
  have hle : Nat.nth P (j + 1) ≤ Nat.nth P k := Nat.nth_monotone infiniteP (by omega)
  exact ⟨j, hj, by omega⟩

private theorem consecutive_of_pairs (hinf : {x : ℕ | P x ∧ P (x + 1)}.Infinite) :
    {n : ℕ | 1 ≤ n ∧ d n = 1}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨x, hx, hxB⟩ := hinf.exists_gt (Nat.nth P B)
  change P x ∧ P (x + 1) at hx
  obtain ⟨j, hj, hk⟩ := index_of_pair hx.1 hx.2
  have hjB : B < j := (Nat.nth_lt_nth infiniteP).mp (by omega)
  refine ⟨j + 1, ⟨by omega, ?_⟩, by omega⟩
  change Nat.nth P (j + 1 + 1 - 1) - Nat.nth P (j + 1 - 1) = 1
  rw [show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega, hk, hj]
  omega

/-- Exact Diophantine characterization of the positive two-step adjacent merge locus. -/
def H1 : Prop :=
  ∀ z : ℕ,
    (0 < z ∧ ∃ x : ℕ, f (f x) = z ∧ f (f (x + 1)) = z) ↔
      ∃ u v q g t : ℕ,
        Nat.Coprime u v ∧ 0 < u ∧ u < v ∧ 0 < q ∧ 0 < g ∧ 0 < t ∧
        (q + 1) * v * t + g ^ 2 * (q + 1) * u ^ 2 = q * u * t + g ^ 2 * q * v ^ 2 ∧
        t * v ≤ 2 * g * u ∧
        q + 1 ≤ 2 * ((v - u) * (g ^ 2 * (v + u) - t)) ∧
        z = g * t * u * v

/-- Unbounded permanent survivors exist on the two-step merge Diophantine variety. -/
def H2 : Prop :=
  ∀ B : ℕ,
    ∃ u v q g t : ℕ,
      Nat.Coprime u v ∧ 0 < u ∧ u < v ∧ 0 < q ∧ 0 < g ∧ 0 < t ∧
      (q + 1) * v * t + g ^ 2 * (q + 1) * u ^ 2 = q * u * t + g ^ 2 * q * v ^ 2 ∧
      t * v ≤ 2 * g * u ∧
      q + 1 ≤ 2 * ((v - u) * (g ^ 2 * (v + u) - t)) ∧
      B < g * t * u * v ∧
      P (g * t * u * v)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219552.main := by
  intro h1 h2
  apply consecutive_of_pairs
  apply Set.infinite_of_forall_exists_gt
  intro X
  let B : ℕ := (Finset.range (X + 1)).sup (fun w => f (f w))
  obtain ⟨u, v, q, g, t, hcop, hu, huv, hq, hg, ht, hmast, hbin, hout, hB, hpz⟩ := h2 B
  have hmem : 0 < g * t * u * v ∧
      ∃ x : ℕ, f (f x) = g * t * u * v ∧ f (f (x + 1)) = g * t * u * v :=
    (h1 (g * t * u * v)).mpr
      ⟨u, v, q, g, t, hcop, hu, huv, hq, hg, ht, hmast, hbin, hout, rfl⟩
  obtain ⟨_, x, hx1, hx2⟩ := hmem
  have hx_gt : X < x := by
    by_contra hle
    have hxr : x ∈ Finset.range (X + 1) := Finset.mem_range.mpr (by omega)
    have hsup : f (f x) ≤ B := Finset.le_sup (f := fun w => f (f w)) hxr
    omega
  exact ⟨x, ⟨survive_two_step hx1 hpz, survive_two_step hx2 hpz⟩, hx_gt⟩

end OMA.R_oeis_a219552_R2
