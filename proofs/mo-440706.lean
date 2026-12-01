import OMAStatements.S_mo_440706
import Mathlib

/-! Proof: with K = log₂ p, the sample space is uniform on {0,1}^K × {0,1}^p and the
coordinates are distinct nonzero Walsh characters (±1-valued, hence orthonormal, centered,
with all moments at most 1): the first 2^K - 1 use the binary digits of j + 1 on the first
factor, the rest are single coordinates of the second factor. Row 0 of A_p averages the first
2^K - 1 coordinates with weight (2^K - 1)^(-1/2), so A_p A_pᵀ is diagonal with entries ≤ 1
and ‖A_p‖ ≤ 1. On the event that the first factor is zero, (A_p y)_0 = √(2^K - 1), so its
fourth moment is at least (2^K - 1)²/2^K, unbounded along p = 2^k. -/

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace MO440706

def sgn (b : Bool) : ℝ := if b then -1 else 1

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]

def ch {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) (u : ι → Bool) : ℝ :=
  ∏ i, if i ∈ S then sgn (u i) else 1

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sum_ch (S : Finset ι) (hS : S.Nonempty) : ∑ u : ι → Bool, ch S u = 0 := by
  unfold ch
  rw [← Fintype.prod_sum (fun i b => if i ∈ S then sgn b else 1)]
  obtain ⟨i, hi⟩ := hS
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hi, sgn]

lemma ch_mul (S S' : Finset ι) (u : ι → Bool) : ch S u * ch S' u = ch (symmDiff S S') u := by
  unfold ch
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ S' <;>
    simp [h1, h2, Finset.mem_symmDiff, sgn_mul_self]

lemma abs_ch (S : Finset ι) (u : ι → Bool) : |ch S u| = 1 := by
  unfold ch
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs <;> simp [abs_sgn]

lemma ch_false (S : Finset ι) : ch S (fun _ => false) = 1 := by
  unfold ch
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs <;> simp [sgn]

lemma ch_empty (u : ι → Bool) : ch (∅ : Finset ι) u = 1 := by
  simp [ch]


def D (k m : ℕ) : Finset (Fin k) := Finset.univ.filter (fun i => m.testBit i.val)

lemma D_nonempty {k m : ℕ} (h1 : m ≠ 0) (h2 : m < 2 ^ k) : (D k m).Nonempty := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h1
  have hik : i < k := by
    by_contra h
    push Not at h
    have : m < 2 ^ i := lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h)
    rw [Nat.testBit_eq_false_of_lt this] at hi
    exact Bool.false_ne_true hi
  exact ⟨⟨i, hik⟩, by simp [D, hi]⟩

lemma D_inj {k m m' : ℕ} (h : m < 2 ^ k) (h' : m' < 2 ^ k) (e : D k m = D k m') : m = m' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · have := congrArg (fun s => (⟨i, hi⟩ : Fin k) ∈ s) e
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Bool.eq_iff_iff.mpr (Iff.of_eq this)
  · push Not at hi
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h' (Nat.pow_le_pow_right (by norm_num) hi))]

def K (p : ℕ) : ℕ := Nat.log 2 p
def q (p : ℕ) : ℕ := 2 ^ K p - 1

abbrev Om (p : ℕ) := (Fin (K p) → Bool) × (Fin p → Bool)

def sets (p : ℕ) (j : Fin p) : Finset (Fin (K p)) × Finset (Fin p) :=
  if j.val < q p then (D (K p) (j.val + 1), ∅) else (∅, {j})

lemma q_lt (p : ℕ) : q p < 2 ^ K p := by
  unfold q; have := Nat.one_le_two_pow (n := K p); omega

lemma sets_nonempty (p : ℕ) (j : Fin p) : (sets p j).1.Nonempty ∨ (sets p j).2.Nonempty := by
  unfold sets
  split_ifs with h
  · left; exact D_nonempty (by omega) (by have := q_lt p; omega)
  · right; simp

lemma sets_inj (p : ℕ) (i j : Fin p) (e : sets p i = sets p j) : i = j := by
  unfold sets at e
  have hq := q_lt p
  split_ifs at e with h1 h2 h2
  · have := D_inj (by omega) (by omega) (congrArg Prod.fst e)
    exact Fin.ext (by omega)
  · have := congrArg Prod.snd e; simp at this
  · have := congrArg Prod.snd e; simp at this
  · have := congrArg Prod.snd e; simpa using this

def yy (p : ℕ) (j : Fin p) (ω : Om p) : ℝ := ch (sets p j).1 ω.1 * ch (sets p j).2 ω.2

noncomputable def mu (p : ℕ) : Measure (Om p) := (PMF.uniformOfFintype (Om p)).toMeasure

instance (p : ℕ) : IsProbabilityMeasure (mu p) := by unfold mu; infer_instance

lemma integral_mu (p : ℕ) (f : Om p → ℝ) :
    ∫ ω, f ω ∂(mu p) = (∑ ω, f ω) / (Fintype.card (Om p)) := by
  rw [mu, PMF.integral_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [PMF.uniformOfFintype_apply, smul_eq_mul, div_eq_inv_mul]

lemma sum_ch2 (p : ℕ) (S : Finset (Fin (K p))) (T : Finset (Fin p)) (h : S.Nonempty ∨ T.Nonempty) :
    ∑ ω : Om p, ch S ω.1 * ch T ω.2 = 0 := by
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  rcases h with h | h
  · rw [sum_ch S h, zero_mul]
  · rw [sum_ch T h, mul_zero]

lemma yy_mul (p : ℕ) (i j : Fin p) (ω : Om p) :
    yy p i ω * yy p j ω = ch (symmDiff (sets p i).1 (sets p j).1) ω.1 *
      ch (symmDiff (sets p i).2 (sets p j).2) ω.2 := by
  unfold yy
  rw [← ch_mul, ← ch_mul]; ring

lemma abs_yy (p : ℕ) (j : Fin p) (ω : Om p) : |yy p j ω| = 1 := by
  unfold yy; rw [abs_mul, abs_ch, abs_ch, one_mul]


lemma q_le (p : ℕ) : q p ≤ p := by
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h; simp [q, K]
  · have := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp h)
    unfold q K; omega

lemma card_low (p : ℕ) : (Finset.univ.filter (fun j : Fin p => j.val < q p)).card = q p := by
  rw [Fin.card_filter_val_lt]; exact min_eq_right (q_le p)

noncomputable def cc (p : ℕ) : ℝ := 1 / Real.sqrt (q p)

noncomputable def AA (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => if i.val = 0 ∧ j.val < q p then cc p else 0

lemma qcc (p : ℕ) : (q p : ℝ) * cc p ^ 2 ≤ 1 := by
  unfold cc
  rcases Nat.eq_zero_or_pos (q p) with h | h
  · rw [h]; simp
  · have hq : (0 : ℝ) < q p := by exact_mod_cast h
    rw [div_pow, Real.sq_sqrt hq.le]; field_simp; exact le_refl _

lemma AA_norm (p : ℕ) : ‖AA p‖ ≤ 1 := by
  classical
  let v : Fin p → ℝ := fun i => if i.val = 0 then (q p : ℝ) * cc p ^ 2 else 0
  have hmul : AA p * (AA p)ᴴ = Matrix.diagonal v := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, AA, Matrix.diagonal_apply, v]
    by_cases hi : i.val = 0 <;> by_cases hk : k.val = 0
    · have hik : i = k := Fin.ext (by omega)
      subst hik
      simp only [hi, true_and, if_true]
      have hh : ∀ j : Fin p, ((if j.val < q p then cc p else 0) * if j.val < q p then cc p else 0)
          = if j.val < q p then cc p ^ 2 else 0 := by
        intro j; split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun j _ => hh j), Finset.sum_ite, Finset.sum_const_zero,
        Finset.sum_const, card_low, nsmul_eq_mul, add_zero]
    · have hik : i ≠ k := fun h => hk (h ▸ hi)
      simp [hi, hk, hik]
    · have hik : i ≠ k := fun h => hi (h ▸ hk)
      simp [hi, hk, hik]
    · simp [hi, hk]
  have h2 : ‖AA p‖ * ‖AA p‖ ≤ 1 := by
    have e := Matrix.l2_opNorm_conjTranspose_mul_self (AA p)ᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, hmul,
      Matrix.l2_opNorm_diagonal] at e
    rw [← e]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp only [v]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact qcc p
    · simp
  nlinarith [norm_nonneg (AA p)]


lemma yy_low (p : ℕ) (j : Fin p) (hj : j.val < q p) (v : Fin p → Bool) :
    yy p j ((fun _ => false), v) = 1 := by
  unfold yy sets
  rw [if_pos hj]
  simp [ch_false, ch_empty]

lemma Z_at (p : ℕ) (hp : 0 < p) (v : Fin p → Bool) :
    (AA p *ᵥ fun j => yy p j ((fun _ => false), v)) ⟨0, hp⟩ = q p * cc p := by
  simp only [Matrix.mulVec, dotProduct, AA, true_and]
  have hh : ∀ j : Fin p, (if j.val < q p then cc p else 0) * yy p j ((fun _ => false), v)
      = if j.val < q p then cc p else 0 := by
    intro j; split_ifs with h
    · rw [yy_low p j h, mul_one]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl (fun j _ => hh j), Finset.sum_ite, Finset.sum_const_zero,
    Finset.sum_const, card_low, nsmul_eq_mul, add_zero]

lemma qc4 (p : ℕ) : ((q p : ℝ) * cc p) ^ 4 = (q p : ℝ) ^ 2 := by
  unfold cc
  rcases Nat.eq_zero_or_pos (q p) with h | h
  · rw [h]; simp
  · have hq : (0 : ℝ) < q p := by exact_mod_cast h
    have : ((q p : ℝ) * (1 / Real.sqrt (q p))) ^ 2 = q p := by
      rw [mul_pow, div_pow, Real.sq_sqrt hq.le]; field_simp
    rw [show ((q p : ℝ) * (1 / Real.sqrt (q p))) ^ 4 = (((q p : ℝ) * (1 / Real.sqrt (q p))) ^ 2) ^ 2
      by ring, this]

lemma moment4 (p : ℕ) (hp : 0 < p) :
    (q p : ℝ) ^ 2 / 2 ^ (K p) ≤
      ∫ ω, ((AA p *ᵥ fun j => yy p j ω) ⟨0, hp⟩) ^ 4 ∂(mu p) := by
  rw [integral_mu]
  have hcard : (Fintype.card (Om p) : ℝ) = 2 ^ (K p) * 2 ^ p := by
    simp [Om, Fintype.card_prod]
  rw [hcard, Fintype.sum_prod_type]
  have hle : ∑ v : Fin p → Bool, ((AA p *ᵥ fun j => yy p j ((fun _ => false), v)) ⟨0, hp⟩) ^ 4 ≤
      ∑ u : Fin (K p) → Bool, ∑ v : Fin p → Bool,
        ((AA p *ᵥ fun j => yy p j (u, v)) ⟨0, hp⟩) ^ 4 :=
    Finset.single_le_sum (f := fun u => ∑ v : Fin p → Bool,
        ((AA p *ᵥ fun j => yy p j (u, v)) ⟨0, hp⟩) ^ 4)
      (fun u _ => Finset.sum_nonneg fun v _ => by positivity) (Finset.mem_univ _)
  simp only [Z_at p hp, qc4, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at hle
  rw [le_div_iff₀ (by positivity)]
  calc (q p : ℝ) ^ 2 / 2 ^ K p * (2 ^ K p * 2 ^ p) = (2 : ℝ) ^ p * (q p : ℝ) ^ 2 := by
        field_simp
    _ ≤ _ := by exact_mod_cast hle


theorem final :
    ∃ (Ω : ℕ → Type) (_ : ∀ p, MeasurableSpace (Ω p)) (μ : ∀ p, Measure (Ω p))
      (y : ∀ p, Fin p → Ω p → ℝ) (A : ∀ p, Matrix (Fin p) (Fin p) ℝ),
      (∀ p, IsProbabilityMeasure (μ p)) ∧
      (∀ p i (m : ℕ), Integrable (fun ω => y p i ω ^ m) (μ p)) ∧
      (∀ p i, ∫ ω, y p i ω ∂(μ p) = 0) ∧
      (∀ p i, ∫ ω, y p i ω ^ 2 ∂(μ p) = 1) ∧
      (∀ p i j, i ≠ j → ∫ ω, y p i ω * y p j ω ∂(μ p) = 0) ∧
      (∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ p i, ∫ ω, y p i ω ^ m ∂(μ p) ≤ C) ∧
      (∃ C : ℝ, ∀ p, ‖A p‖ ≤ C) ∧
      ∃ m : ℕ, 1 ≤ m ∧ ∃ i : ℕ, ¬ ∃ C : ℝ, ∀ p (hi : i < p),
        ∫ ω, (A p *ᵥ fun j => y p j ω) ⟨i, hi⟩ ^ m ∂(μ p) ≤ C := by
  refine ⟨Om, fun p => inferInstance, mu, yy, AA, fun p => inferInstance,
    fun p i m => Integrable.of_finite, ?_, ?_, ?_, ?_, ⟨1, AA_norm⟩, 4, by norm_num, 0, ?_⟩
  · intro p i
    rw [integral_mu]
    unfold yy
    rw [sum_ch2 p _ _ (sets_nonempty p i), zero_div]
  · intro p i
    have : ∀ ω, yy p i ω ^ 2 = 1 := fun ω => by rw [← sq_abs, abs_yy, one_pow]
    rw [integral_congr_ae (Filter.Eventually.of_forall this)]
    rw [integral_const]; simp
  · intro p i j hij
    rw [integral_mu]
    rw [Finset.sum_congr rfl fun ω _ => yy_mul p i j ω, sum_ch2, zero_div]
    by_contra h
    push Not at h
    simp only [← Finset.bot_eq_empty, symmDiff_eq_bot] at h
    exact hij (sets_inj p i j (Prod.ext h.1 h.2))
  · intro m _
    refine ⟨1, fun p i => ?_⟩
    calc ∫ ω, yy p i ω ^ m ∂(mu p) ≤ ∫ ω, (1 : ℝ) ∂(mu p) :=
          integral_mono Integrable.of_finite (integrable_const _) fun ω => by
            calc yy p i ω ^ m ≤ |yy p i ω ^ m| := le_abs_self _
              _ = 1 := by rw [abs_pow, abs_yy, one_pow]
      _ = 1 := by simp
  · rintro ⟨C, hC⟩
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 * |C| + 4) (by norm_num : (1 : ℝ) < 2)
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; norm_num at hk; linarith [abs_nonneg C]
      · exact h
    have hp : 0 < 2 ^ k := by positivity
    have h := le_trans (moment4 (2 ^ k) hp) (hC (2 ^ k) hp)
    have hK : K (2 ^ k) = k := Nat.log_pow (by norm_num) k
    have hq : (q (2 ^ k) : ℝ) = 2 ^ k - 1 := by
      unfold q; rw [hK]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      push_cast [Nat.cast_sub this]; ring
    rw [hq, hK] at h
    have hx : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk1
    have hpos : (0 : ℝ) < 2 ^ k := by positivity
    rw [div_le_iff₀ hpos] at h
    nlinarith [abs_nonneg C, le_abs_self C]

end MO440706

theorem OMA.solution : type_of% @OMA.S_mo_440706.main := MO440706.final
