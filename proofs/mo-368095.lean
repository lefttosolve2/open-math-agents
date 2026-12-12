import OMAStatements.S_mo_368095
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open OMA.S_mo_368095 Finset
namespace Blocks
variable {K : ℕ}

-- At least d! arrangements of d blocks, and B! orders within each block.
lemma blocks (B d : ℕ) (hb : 0 < B) :
    d.factorial * B.factorial ^ d ≤ (B*d).factorial := by
  have step (j : ℕ) : j+1 ≤ (j+B).choose B := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain _|b := B
      · contradiction
      rw [show j+1+(b+1) = j+(b+1)+1 by omega, Nat.choose_succ_succ']
      have := Nat.choose_pos (show b ≤ j+(b+1) by omega)
      omega
  induction d with
  | zero => simp
  | succ d ih =>
    have h := (step d).trans (Nat.choose_le_choose B (Nat.add_le_add_right (Nat.le_mul_of_pos_left d hb) B))
    rw [Nat.mul_succ, ← Nat.add_choose_mul_factorial_mul_factorial (B*d) B, Nat.factorial_succ, pow_succ]
    calc
      _ = (d+1) * (d.factorial * B.factorial ^ d) * B.factorial := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul h ih)

-- Insert a new index, or equivalently mark one in the larger subset.
lemma pointed (x : Fin K → ℝ) (m : ℕ) :
    (∑ s ∈ powersetCard m univ, (∏ i ∈ s, x i) * ∑ i ∈ sᶜ, x i) =
    (m+1 : ℝ) * ∑ t ∈ powersetCard (m+1) univ, ∏ i ∈ t, x i := by
  simp only [mul_sum]
  trans ∑ t ∈ powersetCard (m+1) (univ : Finset (Fin K)), ∑ _i ∈ t, ∏ i ∈ t, x i
  · rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun ⟨s,i⟩ _ => ⟨insert i s,i⟩) (fun ⟨t,i⟩ _ => ⟨t.erase i,i⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨s,i⟩ h
      simp [mem_powersetCard] at h
      simp [mem_powersetCard, card_insert_of_notMem h.2, h.1]
    · rintro ⟨t,i⟩ h
      simp [mem_powersetCard] at h
      simp [mem_powersetCard, card_erase_of_mem h.2, h.1]
    · rintro ⟨s,i⟩ h
      simp at h
      simp [h.2]
    · rintro ⟨t,i⟩ h
      simp at h
      simp [h.2]
    · rintro ⟨s,i⟩ h
      simp at h
      simp [prod_insert h.2, mul_comm]
  · apply sum_congr rfl
    intro t ht
    simp [(mem_powersetCard.mp ht).2]

-- After j choices, at least T - j a of the weight remains available.
lemma distinct (x : Fin K → ℝ) (hx : ∀ i, 0 ≤ x i) (a : ℝ) (ha : ∀ i, x i ≤ a) (m : ℕ) :
    (∏ j ∈ range m, max 0 ((∑ i, x i) - j * a)) ≤
    (m.factorial : ℝ) * ∑ s ∈ powersetCard m univ, ∏ i ∈ s, x i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm ((m:ℝ)+1), mul_assoc, ← pointed]
    refine (mul_le_mul_of_nonneg_right ih (le_max_left _ _)).trans ?_
    rw [mul_assoc, sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro s hs
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => hx i)
    refine max_le (sum_nonneg fun i _ => hx i) ?_
    have h := sum_le_sum (s := s) fun i _ => ha i
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hs).2] at h
    linarith only [h, sum_compl_add_sum s x]

-- Compare each coefficient with the corresponding term in the power of T.
lemma upper {B m : ℕ} (hb : 0 < B) (k : Fin K → ℕ) (hk : ∑ i, k i = m) :
    Nat.multinomial univ (fun i => B * k i) * (m.factorial * B.factorial ^ m) ≤
    (B*m).factorial * Nat.multinomial univ k := by
  subst m
  have h := prod_le_prod (s := univ) (fun i _ => Nat.zero_le _) (fun i _ => blocks B (k i) hb)
  rw [prod_mul_distrib, prod_pow_eq_pow_sum] at h
  rw [← Nat.multinomial_spec, mul_sum, ← Nat.multinomial_spec]
  calc
    _ = ((∏ i, (k i).factorial) * B.factorial ^ (∑ i, k i)) *
        Nat.multinomial univ (fun i => B * k i) * Nat.multinomial univ k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

-- Keep just the compositions with entries in {0,1}.
lemma lower (p : Fin K → ℝ) (hp : ∀ i, 0 ≤ p i) (B m : ℕ) :
    ((B*m).factorial : ℝ) * (∑ s ∈ powersetCard m univ, ∏ i ∈ s, p i ^ B) ≤
    (B.factorial : ℝ)^m * S B m p := by
  let f : Finset (Fin K) → Fin K → ℕ := fun s i => if i ∈ s then 1 else 0
  have hf : Function.Injective f := by
    intro s t e
    ext i
    have h := congrFun e i
    simp only [f] at h
    split_ifs at h <;> simp_all
  have hs : (powersetCard m univ).image f ⊆ piAntidiag univ m := by
    intro k hk
    obtain ⟨s,h,rfl⟩ := mem_image.mp hk
    exact mem_piAntidiag.mpr ⟨by simp [f, sum_ite_mem, (mem_powersetCard.mp h).2], fun i _ => mem_univ _⟩
  unfold S
  rw [mul_sum, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · rw [sum_image hf.injOn]
    apply sum_le_sum
    intro s h
    have hcard := (mem_powersetCard.mp h).2
    have e := Nat.multinomial_spec univ (fun i => B * f s i)
    have e' : B.factorial ^ m * Nat.multinomial univ (fun i => B * f s i) = (B*m).factorial := by
      rw [← mul_sum, show ∑ i, f s i = m by simp [f, sum_ite_mem, hcard]] at e
      convert e using 2
      simp [f, mul_ite, apply_ite Nat.factorial, prod_ite_mem, hcard]
    have g : (∏ i, p i ^ (B * f s i)) = (∏ i ∈ s, p i ^ B) := by
      simp [f, mul_ite, prod_ite_mem]
    rw [g, ← mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul, e']
  · intro k _ _
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (prod_nonneg fun i _ => pow_nonneg (hp i) _))

end Blocks

theorem OMA.solution : type_of% @OMA.S_mo_368095.main := by
  intro K B m p hb _ hp _ a ha
  dsimp only
  have hm : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hB : 0 < (B.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  constructor
  · have h := Blocks.distinct (fun i => p i ^ B) (fun i => pow_nonneg (hp i) B) a ha m
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((B*m).factorial : ℝ))).trans ?_
    have l := Blocks.lower p hp B m
    rw [mul_left_comm, mul_comm (S B m p), mul_assoc]
    exact mul_le_mul_of_nonneg_left l hm.le
  · rw [sum_pow_eq_sum_piAntidiag, mul_sum]
    unfold S
    apply sum_le_sum
    intro k hk
    rw [← mul_assoc]
    simp_rw [← pow_mul]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => pow_nonneg (hp i) _)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast Blocks.upper hb k (mem_piAntidiag.mp hk).1
