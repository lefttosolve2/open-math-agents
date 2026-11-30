import FormalConjectures.ErdosProblems.«285»

open Filter

open scoped Topology Real

namespace Erdos285

lemma log_sub_le (q : ℕ) (hq : 1 ≤ q) (j : ℕ) :
    Real.log ((q : ℝ) + j) - Real.log q ≤ ∑ i ∈ Finset.range j, (1 : ℝ) / ((q : ℝ) + i) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0 : ℝ) < (q : ℝ) + j := by positivity
    have h1 : Real.log (((q : ℝ) + (j + 1 : ℕ)) / ((q : ℝ) + j)) ≤
        ((q : ℝ) + (j + 1 : ℕ)) / ((q : ℝ) + j) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) hpos.ne'] at h1
    have h2 : ((q : ℝ) + (j + 1 : ℕ)) / ((q : ℝ) + j) - 1 = 1 / ((q : ℝ) + j) := by
      push_cast
      field_simp
      ring
    rw [h2] at h1
    linarith

lemma strictMono_gap {k : ℕ} (n : Fin (k + 1) → ℕ) (hn : StrictMono n) :
    ∀ d i : ℕ, ∀ h : i + d < k + 1, n ⟨i, by omega⟩ + d ≤ n ⟨i + d, h⟩ := by
  intro d
  induction d with
  | zero => intro i h; simp
  | succ d ih =>
    intro i h
    have h1 := ih i (by omega)
    have h2 : n ⟨i + d, by omega⟩ < n ⟨i + (d + 1), h⟩ := hn (by
      rw [Fin.mk_lt_mk]; omega)
    omega

/-- Any representation of `1` as a sum of `k + 1` distinct unit fractions with largest
denominator `m` satisfies `e k + 1 ≤ (e - 1) m`. -/
lemma key {k : ℕ} (n : Fin (k + 1) → ℕ) (hn : StrictMono n) (h0 : 0 ∉ Set.range n)
    (hsum : 1 = ∑ i, (1 : ℝ) / n i) :
    rexp 1 * k + 1 ≤ (n (Fin.last k) : ℝ) * (rexp 1 - 1) := by
  set m := n (Fin.last k) with hm
  have hpos : ∀ i, 0 < n i := fun i => Nat.pos_of_ne_zero (fun h => h0 ⟨i, h⟩)
  have hgap : ∀ i : Fin (k + 1), n i + (k - i) ≤ m := by
    intro i
    have := strictMono_gap n hn (k - i) i (by omega)
    have e : (⟨(i : ℕ) + (k - i), by omega⟩ : Fin (k + 1)) = Fin.last k := by
      ext; simp; omega
    rw [e] at this
    exact this
  have hk0 := hgap 0
  have hp0 := hpos 0
  simp only [Fin.val_zero, Nat.sub_zero] at hk0
  obtain ⟨q, hq⟩ : ∃ q, m = q + k := ⟨m - k, by omega⟩
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hle : ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / ((q : ℝ) + i) ≤ ∑ i, (1 : ℝ) / n i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (1 : ℝ) / ((q : ℝ) + i)) (k + 1)]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 := hgap i
    have h2 : (n i : ℝ) ≤ (q : ℝ) + i := by
      have : n i ≤ q + i := by omega
      exact_mod_cast this
    have h3 : (0 : ℝ) < n i := by exact_mod_cast hpos i
    exact one_div_le_one_div_of_le h3 h2
  have hlog := log_sub_le q hq1 (k + 1)
  have h1 : Real.log ((q : ℝ) + (k + 1 : ℕ)) - Real.log q ≤ 1 := by
    rw [hsum]; exact hlog.trans hle
  rw [← Real.log_div (by positivity) hq0.ne'] at h1
  have h2 : ((q : ℝ) + (k + 1 : ℕ)) / q ≤ rexp 1 := by
    have := Real.exp_le_exp.2 h1
    rwa [Real.exp_log (by positivity)] at this
  rw [div_le_iff₀ hq0] at h2
  have hmq : (m : ℝ) = q + k := by exact_mod_cast hq
  rw [hmq]
  push_cast at h2
  nlinarith

theorem solution (f : ℕ → ℕ)
    (S : Set ℕ)
    (hS : S = {k | ∃ (n : Fin k.succ → ℕ), StrictMono n ∧ 0 ∉ Set.range n ∧
      1 = ∑ i, (1 : ℝ) / n i })
    (h : ∀ k ∈ S,
      IsLeast
        { n (Fin.last k) | (n : Fin k.succ → ℕ) (_ : StrictMono n) (_ : 0 ∉ Set.range n)
          (_ : 1 = ∑ i, (1 : ℝ) / n i) }
        (f k)) :
    ∃ (o : ℕ → ℝ) (_ : o =o[atTop] (1 : ℕ → ℝ)),
      ∀ k ∈ S, (1 + o k) * rexp 1 / (rexp 1 - 1) * (k + 1) ≤ f k := by
  have hE : (2 : ℝ) ≤ rexp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  refine ⟨fun k => -((rexp 1 - 1) / rexp 1) * (1 / ((k : ℝ) + 1)), ?_, fun k hk => ?_⟩
  · have ht : Tendsto (fun k : ℕ => -((rexp 1 - 1) / rexp 1) * (1 / ((k : ℝ) + 1))) atTop
        (𝓝 (-((rexp 1 - 1) / rexp 1) * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at ht
    exact (Asymptotics.isLittleO_one_iff ℝ).2 ht
  · obtain ⟨n, hn, h0, hsum, hlast⟩ := (h k hk).1
    have hkey := key n hn h0 hsum
    rw [hlast] at hkey
    have hE1 : (0 : ℝ) < rexp 1 - 1 := by linarith
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have heq : (1 + -((rexp 1 - 1) / rexp 1) * (1 / ((k : ℝ) + 1))) * rexp 1 / (rexp 1 - 1) *
        ((k : ℝ) + 1) = (rexp 1 * k + 1) / (rexp 1 - 1) := by
      field_simp
      ring
    show (1 + -((rexp 1 - 1) / rexp 1) * (1 / ((k : ℝ) + 1))) * rexp 1 / (rexp 1 - 1) *
        ((k : ℝ) + 1) ≤ f k
    rw [heq, div_le_iff₀ hE1]
    exact hkey

end Erdos285

theorem OMA.solution : type_of% @Erdos285.erdos_285.variants.lb := @Erdos285.solution
