import OMAStatements.S_mo_496436
import Mathlib

namespace OMA.D496436

/-- The period-doubling sequence. -/
def t (n : ℕ) : Bool := decide (padicValNat 2 (n + 1) % 2 = 1)

lemma t_even (k : ℕ) : t (2 * k) = false := by
  have h : padicValNat 2 (2 * k + 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by omega)
  simp [t, h]

lemma t_odd (k : ℕ) : t (2 * k + 1) = !t k := by
  have h : padicValNat 2 (2 * k + 1 + 1) = padicValNat 2 (k + 1) + 1 := by
    have e : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [e, padicValNat.mul (by norm_num) (by omega), padicValNat_self]
    ring
  unfold t
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (k + 1)) with h0 | h0 <;>
    simp [Nat.add_mod, h0]

lemma lemA : ∀ J m : ℕ, 2 ^ J ∣ m → ∀ i : ℕ, i + 1 < 2 ^ J → t (m + i) = t i := by
  intro J
  induction J with
  | zero => intro m _ i hi; simp at hi
  | succ J ih =>
    intro m hm i hi
    obtain ⟨c, rfl⟩ := hm
    have e : 2 ^ (J + 1) * c = 2 * (2 ^ J * c) := by ring
    rw [e]
    rw [pow_succ] at hi
    rcases Nat.even_or_odd' i with ⟨q, rfl | rfl⟩
    · rw [← mul_add, t_even, t_even]
    · rw [← add_assoc, ← mul_add, t_odd, t_odd, ih _ (dvd_mul_right _ _) q (by omega)]

lemma lemB : ∀ J m : ℕ, (∀ i : ℕ, i < 2 ^ (J + 1) → t (m + i) = t i) → 2 ^ J ∣ m := by
  intro J
  induction J with
  | zero => intro m _; simp
  | succ J ih =>
    intro m h
    have hp : 0 < 2 ^ J := by positivity
    have hpow : 2 ^ (J + 1 + 1) = 4 * 2 ^ J := by ring
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk : 2 ^ J ∣ k := by
        apply ih
        intro i hi
        have := h (2 * i + 1) (by rw [pow_succ] at hi; omega)
        rw [← add_assoc, ← mul_add, t_odd, t_odd] at this
        simpa using this
      rw [pow_succ, mul_comm]
      exact mul_dvd_mul_left 2 hk
    · exfalso
      have := h 1 (by omega)
      have e : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      have e1 : (1 : ℕ) = 2 * 0 + 1 := by norm_num
      have h0 : t 0 = false := by simpa using t_even 0
      rw [e, t_even, e1, t_odd, h0] at this
      simp at this

lemma aper : ∀ n : ℕ, 0 < n → ¬ ∀ L : ℕ, ∃ m : ℕ, ∀ i : ℕ, i < L → t (m + i + n) = t (m + i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn h
    rcases Nat.even_or_odd' n with ⟨n', rfl | rfl⟩
    · refine ih n' (by omega) (by omega) ?_
      intro L
      obtain ⟨m, hm⟩ := h (2 * L + 1)
      rcases Nat.even_or_odd' m with ⟨m', rfl | rfl⟩
      · refine ⟨m', fun i hi => ?_⟩
        have := hm (2 * i + 1) (by omega)
        have e1 : 2 * m' + (2 * i + 1) + 2 * n' = 2 * (m' + i + n') + 1 := by ring
        have e2 : 2 * m' + (2 * i + 1) = 2 * (m' + i) + 1 := by ring
        rw [e1, e2, t_odd, t_odd] at this
        simpa using this
      · refine ⟨m', fun i hi => ?_⟩
        have := hm (2 * i) (by omega)
        have e1 : 2 * m' + 1 + 2 * i + 2 * n' = 2 * (m' + i + n') + 1 := by ring
        have e2 : 2 * m' + 1 + 2 * i = 2 * (m' + i) + 1 := by ring
        rw [e1, e2, t_odd, t_odd] at this
        simpa using this
    · obtain ⟨m, hm⟩ := h 4
      -- two consecutive k with t k = true
      have key : ∃ k, t k = true ∧ t (k + 1) = true := by
        rcases Nat.even_or_odd' m with ⟨m', rfl | rfl⟩
        · refine ⟨m', ?_, ?_⟩
          · have := hm 1 (by omega)
            have e1 : 2 * m' + 1 + (2 * n' + 1) = 2 * (m' + n' + 1) := by ring
            rw [e1, t_even, t_odd] at this
            simpa using this.symm
          · have := hm 3 (by omega)
            have e1 : 2 * m' + 3 + (2 * n' + 1) = 2 * (m' + n' + 2) := by ring
            have e2 : 2 * m' + 3 = 2 * (m' + 1) + 1 := by ring
            rw [e1, e2, t_even, t_odd] at this
            simpa using this.symm
        · refine ⟨m', ?_, ?_⟩
          · have := hm 0 (by omega)
            have e1 : 2 * m' + 1 + 0 + (2 * n' + 1) = 2 * (m' + n' + 1) := by ring
            have e2 : 2 * m' + 1 + 0 = 2 * m' + 1 := by ring
            rw [e1, e2, t_even, t_odd] at this
            simpa using this.symm
          · have := hm 2 (by omega)
            have e1 : 2 * m' + 1 + 2 + (2 * n' + 1) = 2 * (m' + n' + 2) := by ring
            have e2 : 2 * m' + 1 + 2 = 2 * (m' + 1) + 1 := by ring
            rw [e1, e2, t_even, t_odd] at this
            simpa using this.symm
      obtain ⟨k, hk1, hk2⟩ := key
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · rw [t_even] at hk1; simp at hk1
      · have e : 2 * q + 1 + 1 = 2 * (q + 1) := by ring
        rw [e, t_even] at hk2; simp at hk2

/-- Every word of `t` occurs in every sequence whose prefixes are words of `t`. -/
lemma minimal_comb (z : ℕ → Bool) (hz : ∀ N, ∃ m, ∀ i < N, z i = t (m + i)) (a N : ℕ) :
    ∃ n, ∀ i < N, z (n + i) = t (a + i) := by
  set J := a + N with hJ
  have hlt : a + N < 2 ^ J := Nat.lt_two_pow_self
  obtain ⟨b, hb⟩ := hz (2 ^ (J + 1))
  have hmod : b % 2 ^ J < 2 ^ J := Nat.mod_lt _ (by positivity)
  have hdiv := Nat.div_add_mod b (2 ^ J)
  have hd : 2 ^ J ∣ b + (2 ^ J - b % 2 ^ J) := by
    refine ⟨b / 2 ^ J + 1, ?_⟩
    rw [mul_add, mul_one]
    omega
  refine ⟨2 ^ J - b % 2 ^ J + a, fun i hi => ?_⟩
  rw [hb _ (by rw [pow_succ]; omega)]
  have e : b + (2 ^ J - b % 2 ^ J + a + i) = b + (2 ^ J - b % 2 ^ J) + (a + i) := by ring
  rw [e]
  exact lemA J _ hd (a + i) (by omega)

/-- Sequences all of whose prefixes are words of `t`. -/
def P (y : ℕ → Bool) : Prop := ∀ N, ∃ m, ∀ i < N, y i = t (m + i)

/-- The one-sided period-doubling subshift. -/
def X : Type := {y : ℕ → Bool // P y}

noncomputable instance instMetricX : MetricSpace X :=
  MetricSpace.induced (fun y : X => y.1) Subtype.val_injective PiNat.metricSpace

lemma isClosed_P : IsClosed {y : ℕ → Bool | P y} := by
  have h : {y : ℕ → Bool | P y} = ⋂ N : ℕ, (fun (y : ℕ → Bool) (i : Fin N) => y i) ⁻¹'
      {w | ∃ m, ∀ i : Fin N, w i = t (m + i)} := by
    ext y
    rw [Set.mem_iInter]
    constructor
    · intro h N
      obtain ⟨m, hm⟩ := h N
      show ∃ m, ∀ i : Fin N, y i = t (m + i)
      exact ⟨m, fun i => hm i i.2⟩
    · intro h N
      have hN : ∃ m, ∀ i : Fin N, y i = t (m + i) := h N
      obtain ⟨m, hm⟩ := hN
      exact ⟨m, fun i hi => hm ⟨i, hi⟩⟩
  rw [h]
  refine isClosed_iInter fun N => IsClosed.preimage ?_ (Set.toFinite _).isClosed
  exact continuous_pi fun i => continuous_apply _

instance instCompactX : CompactSpace X := by
  have h : IsCompact {y : ℕ → Bool | P y} := isClosed_P.isCompact
  exact isCompact_iff_compactSpace.mp h

/-- The shift. -/
def T (y : X) : X := ⟨fun i => y.1 (i + 1), fun N => by
  obtain ⟨m, hm⟩ := y.2 (N + 1)
  refine ⟨m + 1, fun i hi => ?_⟩
  have h := hm (i + 1) (by omega)
  have e : m + 1 + i = m + (i + 1) := by ring
  rw [e]
  exact h⟩

lemma T_iter (n : ℕ) (y : X) (i : ℕ) : (T^[n] y).1 i = y.1 (i + n) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; rfl

lemma T_cont : Continuous T := by
  refine continuous_induced_rng.2 ?_
  exact continuous_pi fun i => (continuous_apply (i + 1)).comp continuous_induced_dom

lemma dist_eq (a b : X) : dist a b = @dist (ℕ → Bool) PiNat.dist a.1 b.1 := rfl

lemma T_dense (x : X) : Dense (Set.range (fun n : ℕ => T^[n] x)) := by
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ε := exists_pow_lt_of_lt_one hε one_half_lt_one
  obtain ⟨a, ha⟩ := y.2 N
  obtain ⟨n, hn⟩ := minimal_comb x.1 x.2 a N
  refine ⟨T^[n] x, ⟨n, rfl⟩, lt_of_le_of_lt ?_ hN⟩
  rw [dist_eq]
  apply PiNat.mem_cylinder_iff_dist_le.1
  rw [PiNat.mem_cylinder_iff]
  intro i hi
  rw [T_iter, ha i hi, add_comm i n, hn i hi]

lemma T_aper (x : X) (n : ℕ) (hn : 0 < n) : T^[n] x ≠ x := by
  intro h
  apply aper n hn
  intro L
  obtain ⟨m, hm⟩ := x.2 (L + n)
  refine ⟨m, fun i hi => ?_⟩
  have h1 : x.1 (i + n) = x.1 i := by
    rw [← T_iter, h]
  rw [add_assoc, ← hm (i + n) (by omega), ← hm i (by omega), h1]

lemma T_exp : OMA.S_mo_496436.expansive T := by
  left
  refine ⟨1 / 2, by norm_num, fun x y hxy => ?_⟩
  have hex : ∃ n, x.1 n ≠ y.1 n := by
    by_contra hcon
    exact hxy (Subtype.ext (funext fun n => not_not.1 fun hne => hcon ⟨n, hne⟩))
  obtain ⟨n, hn⟩ := hex
  refine ⟨n, ?_⟩
  by_contra hcon
  apply hn
  have hle : dist (T^[n] x) (T^[n] y) ≤ 1 / 2 := not_lt.1 hcon
  rw [dist_eq] at hle
  have hlt : @dist (ℕ → Bool) PiNat.dist (T^[n] x).1 (T^[n] y).1 < (1 / 2) ^ 0 := by
    rw [pow_zero]
    linarith
  have h0 := PiNat.apply_eq_of_dist_lt hlt (le_refl 0)
  rw [T_iter, T_iter] at h0
  simpa using h0

/-- The base point: the period-doubling sequence itself. -/
def x0 : X := ⟨t, fun _ => ⟨0, fun i _ => by rw [zero_add]⟩⟩

lemma coord_cont (i : ℕ) : Continuous (fun y : X => y.1 i) :=
  (continuous_apply i).comp continuous_induced_dom

lemma final (y : X) (n : ℕ → ℕ)
    (h1 : Filter.Tendsto (fun k => T^[n k] x0) Filter.atTop (nhds x0))
    (h2 : Filter.Tendsto (fun k => T^[2 * n k] x0) Filter.atTop (nhds y)) : y = x0 := by
  apply Subtype.ext
  funext i
  have hi : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
  have e1 : ∀ j : ℕ, ∀ᶠ k in Filter.atTop, (T^[n k] x0).1 j = x0.1 j := by
    intro j
    have h := ((coord_cont j).tendsto x0).comp h1
    rw [nhds_discrete, Filter.tendsto_pure] at h
    exact h
  have e2 : ∀ᶠ k in Filter.atTop, (T^[2 * n k] x0).1 i = y.1 i := by
    have h := ((coord_cont i).tendsto y).comp h2
    rw [nhds_discrete, Filter.tendsto_pure] at h
    exact h
  have e3 : ∀ᶠ k in Filter.atTop, ∀ j ∈ Finset.range (2 ^ (i + 1 + 1)),
      (T^[n k] x0).1 j = x0.1 j :=
    (Filter.eventually_all_finset _).2 fun j _ => e1 j
  obtain ⟨k, hk3, hk2⟩ := (e3.and e2).exists
  have hdvd : 2 ^ (i + 1) ∣ n k := by
    apply lemB
    intro j hj
    have h := hk3 j (Finset.mem_range.2 hj)
    rw [T_iter] at h
    rw [add_comm]
    exact h
  rw [← hk2, T_iter]
  show t (i + 2 * n k) = t i
  rw [add_comm]
  exact lemA (i + 1) _ (dvd_mul_of_dvd_right hdvd 2) i hi

end OMA.D496436

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496436.main) := by
  intro h
  obtain ⟨y, hy, n, -, h1, h2⟩ := h OMA.D496436.X OMA.D496436.T OMA.D496436.T_cont
    OMA.D496436.T_dense OMA.D496436.T_aper OMA.D496436.T_exp OMA.D496436.x0
  exact hy (OMA.D496436.final y n h1 h2)
