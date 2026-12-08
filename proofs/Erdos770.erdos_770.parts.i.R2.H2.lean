import OMAReductions.R_Erdos770_erdos_770_parts_i_R2
import Mathlib.Data.Nat.Periodic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.PrimesCongruentOne

/-! Periodic counting proves the finite-prime approximation density in Erdős 770. -/

open Filter
open scoped Topology

namespace OMA.Erdos770FiniteDensity

lemma periodic_hasDensity {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hd : 0 < d) (hp : Function.Periodic p d) :
    {n : ℕ | p n}.HasDensity (Nat.count p d / (d : ℝ)) := by
  classical
  let count := Nat.count p
  let density : ℝ := (count d : ℝ) / (d : ℝ)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdensity : 0 ≤ density := div_nonneg (Nat.cast_nonneg _) hd'.le
  have hdensity_le : density ≤ 1 := by
    apply (div_le_one hd').mpr
    exact_mod_cast Nat.count_le (p := p) (n := d)
  have hshift (n : ℕ) : Nat.count (fun i ↦ p (i + d)) n = count n := by
    change Nat.count (fun i ↦ p (i + d)) n = Nat.count p n
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    ext i
    simp only [Finset.mem_filter, hp i]
  have hblocks (q r : ℕ) : count (q * d + r) = q * count d + count r := by
    induction q with
    | zero => simp
    | succ q ih =>
      change Nat.count p ((q + 1) * d + r) = (q + 1) * count d + count r
      rw [Nat.succ_mul, add_right_comm (q * d) d r, Nat.count_add', hshift]
      change count (q * d + r) + count d = (q + 1) * count d + count r
      rw [ih, Nat.succ_mul, add_right_comm]
  have hncard (n : ℕ) : ({m : ℕ | p m} ∩ Set.Iio n).ncard = count n := by
    rw [show {m : ℕ | p m} ∩ Set.Iio n =
        (↑((Finset.range n).filter p) : Set ℕ) by ext m; simp [and_comm],
      Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
  have herr : ∀ᶠ n : ℕ in atTop, |(count n : ℝ) / (n : ℝ) - density| ≤ (d : ℝ) / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let r := n % d
    let q := n / d
    have hsplit : q * d + r = n := by simpa [q, r, mul_comm] using Nat.div_add_mod n d
    have hcount : q * count d + count r = count n := (hblocks q r).symm.trans (congrArg count hsplit)
    have hsplit' : (q : ℝ) * (d : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hsplit
    have hcount' : (q : ℝ) * (count d : ℝ) + (count r : ℝ) = (count n : ℝ) := by
      exact_mod_cast hcount
    have hd_mul : (d : ℝ) * density = (count d : ℝ) :=
      mul_div_cancel₀ _ hd'.ne'
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn).bot_lt
    have hr : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.mod_lt n hd).le
    have hcount_r : (count r : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.count_le (p := p)
    have herror : (count n : ℝ) / (n : ℝ) - density =
        ((count r : ℝ) - (r : ℝ) * density) / (n : ℝ) := by
      apply (eq_div_iff hn'.ne').mpr
      calc
        _ = (count n : ℝ) - (n : ℝ) * density := by field_simp
        _ = _ := by rw [← hcount', ← hsplit', add_mul, mul_assoc, hd_mul]; ring
    rw [herror, abs_div, abs_of_pos hn']
    apply div_le_div_of_nonneg_right _ hn'.le
    apply abs_le.mpr
    constructor
    · have h := mul_le_mul_of_nonneg_left hdensity_le (Nat.cast_nonneg r)
      linarith [Nat.cast_nonneg (α := ℝ) (count r)]
    · have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hdensity
      linarith
  have ht : Tendsto (fun n : ℕ ↦ (count n : ℝ) / (n : ℝ) - density) atTop (𝓝 0) := by
    have hu := tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)
    have hl : Tendsto (fun n : ℕ ↦ -((d : ℝ) / n)) atTop (𝓝 0) := by
      simpa only [neg_zero] using hu.neg
    refine hl.squeeze' hu ?_ ?_
    · exact herr.mono fun n hn ↦ (abs_le.mp hn).1
    · exact herr.mono fun n hn ↦ (abs_le.mp hn).2
  simpa [Set.HasDensity, Set.partialDensity, hncard, density, count] using ht.add_const density

private def goodQs (m Q : ℕ) : Finset ℕ := (Finset.Icc (m + 1) Q).filter Nat.Prime

private lemma mem_goodQs_iff {m Q q : ℕ} :
    q ∈ goodQs m Q ↔ m < q ∧ q ≤ Q ∧ q.Prime := by
  simp [goodQs, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private noncomputable def orderLcm (m q : ℕ) : ℕ :=
  (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q))

private noncomputable def goodPredicate (m Q n : ℕ) : Prop :=
  m < 3 ∨ ∃ q : ℕ, q ∈ goodQs m Q ∧ orderLcm m q ∣ n

private def commonPeriod (m Q : ℕ) : ℕ := ∏ q ∈ goodQs m Q, (q - 1)

private lemma orderLcm_dvd_sub_one {m Q q : ℕ}
    (hq : q ∈ goodQs m Q) : orderLcm m q ∣ q - 1 := by
  have hq' := mem_goodQs_iff.mp hq
  letI : Fact q.Prime := ⟨hq'.2.2⟩
  unfold orderLcm
  apply Finset.lcm_dvd_iff.mpr
  intro b hb
  have hb_bounds := Finset.mem_Icc.mp hb
  have hb_pos : 0 < b := by omega
  have hb_lt_q : b < q := by omega
  have hcast : (b : ZMod q) ≠ 0 := by
    intro hz
    have hdiv : q ∣ b := (ZMod.natCast_eq_zero_iff b q).mp hz
    have hq_le : q ≤ b := Nat.le_of_dvd hb_pos hdiv
    omega
  exact ZMod.orderOf_dvd_card_sub_one hcast

end OMA.Erdos770FiniteDensity

open OMA.Erdos770FiniteDensity

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_i_R2.H2 := by
  classical
  intro m Q
  by_cases hm : m < 3
  · refine ⟨1, ?_⟩
    simp [hm]
  · have hm' : 3 ≤ m := by omega
    let S := goodQs m Q
    let d := commonPeriod m Q
    let p : ℕ → Prop := fun n => goodPredicate m Q n
    have hd : 0 < d := by
      dsimp [d, commonPeriod, S]
      apply Finset.prod_pos
      intro q hq
      have hmq := (mem_goodQs_iff.mp hq).1
      omega
    have hdiv : ∀ q, q ∈ S → orderLcm m q ∣ d := by
      intro q hq
      have hL := orderLcm_dvd_sub_one (by simpa [S] using hq)
      dsimp [d, commonPeriod, S]
      exact hL.trans (Finset.dvd_prod_of_mem _ (by simpa [S] using hq))
    have hper : Function.Periodic p d := by
      intro n
      apply propext
      change (m < 3 ∨ ∃ q : ℕ, q ∈ S ∧ orderLcm m q ∣ n + d) ↔
        (m < 3 ∨ ∃ q : ℕ, q ∈ S ∧ orderLcm m q ∣ n)
      constructor
      · rintro (hm | ⟨q, hq, hqdiv⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨q, hq, (Nat.dvd_add_left (hdiv q hq)).1 hqdiv⟩
      · rintro (hm | ⟨q, hq, hqdiv⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨q, hq, (Nat.dvd_add_left (hdiv q hq)).2 hqdiv⟩
    have hset : {n : ℕ | p n} =
        {n : ℕ | m < 3 ∨ ∃ q : ℕ, q ≤ Q ∧ q.Prime ∧ m < q ∧
          (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q)) ∣ n} := by
      ext n
      change (m < 3 ∨ ∃ q : ℕ, q ∈ S ∧ orderLcm m q ∣ n) ↔
        (m < 3 ∨ ∃ q : ℕ, q ≤ Q ∧ q.Prime ∧ m < q ∧ orderLcm m q ∣ n)
      constructor
      · rintro (hm | ⟨q, hq, hqdiv⟩)
        · exact Or.inl hm
        · rcases mem_goodQs_iff.mp (by simpa [S] using hq) with ⟨hmq, hqQ, hqp⟩
          exact Or.inr ⟨q, hqQ, hqp, hmq, hqdiv⟩
      · rintro (hm | ⟨q, hqQ, hqp, hmq, hqdiv⟩)
        · exact Or.inl hm
        · have hq : q ∈ S := by
            change q ∈ goodQs m Q
            exact mem_goodQs_iff.mpr ⟨hmq, hqQ, hqp⟩
          exact Or.inr ⟨q, hq, hqdiv⟩
    refine ⟨(Nat.count p d : ℝ) / (d : ℝ), ?_⟩
    rw [← hset]
    exact periodic_hasDensity hd hper
