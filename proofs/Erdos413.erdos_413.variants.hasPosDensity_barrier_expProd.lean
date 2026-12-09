import FormalConjectures.ErdosProblems.«413»
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The product of the prime exponents counts the squarefull divisors. -/

namespace E413

open Finset Filter Finsupp
open scoped Topology Classical

def bv (d : ℕ) : Prop := d ≠ 0 ∧ ∀ p, d.factorization p ≠ 1

lemma bp : bv 1 := by simp [bv]

lemma au {a b : ℕ} (h : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) : bv (a * b) ↔ bv a ∧ bv b := by
  unfold bv
  rw [and_iff_right ha, and_iff_right hb, and_iff_right (mul_ne_zero ha hb), Nat.factorization_mul_of_coprime h]
  have hz (p : ℕ) : a.factorization p = 0 ∨ b.factorization p = 0 := by
    by_contra! hh
    exact Finset.disjoint_left.mp h.disjoint_primeFactors
      (by simpa [← Nat.support_factorization] using hh.1) (by simpa [← Nat.support_factorization] using hh.2)
  refine ⟨fun hh => ⟨fun p => ?_, fun p => ?_⟩, fun ⟨h₁, h₂⟩ p => ?_⟩ <;> rcases hz p with hz | hz
  · omega
  · exact by simpa [Finsupp.add_apply, hz] using hh p
  · exact by simpa [Finsupp.add_apply, hz] using hh p
  · omega
  · simpa [Finsupp.add_apply, hz] using h₂ p
  · simpa [Finsupp.add_apply, hz] using h₁ p

lemma ak {p k : ℕ} (hp : p.Prime) : bv (p ^ k) ↔ k ≠ 1 := by
  unfold bv
  rw [and_iff_right (pow_ne_zero k hp.ne_zero), hp.factorization_pow]
  refine ⟨fun h => by simpa using h p, fun hk q => ?_⟩
  by_cases h : p = q <;> simp [h, hk]

noncomputable def an : ArithmeticFunction ℕ := by
  classical exact ⟨fun d => if bv d then 1 else 0, by simp [bv]⟩

lemma ae (d : ℕ) : an d = if bv d then 1 else 0 := by classical rfl

lemma af : an.IsMultiplicative := by
  classical
  refine ⟨by simp [ae, bp], fun {a b} hab => ?_⟩
  by_cases ha : a = 0; · subst a; simp
  by_cases hb : b = 0; · subst b; simp
  rw [ae, ae, ae, au hab ha hb]
  by_cases A : bv a <;> by_cases B : bv b <;> simp [A, B]

lemma ag {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : (ArithmeticFunction.zeta * an) (p ^ k) = k := by
  classical
  rw [ArithmeticFunction.zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp only [ae, ak hp]
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k; decide
    · rw [Finset.sum_range_succ, ih (by omega)]; simp [h]

lemma ab (m : ℕ) (hm : m ≠ 0) : Erdos413.expProd m = (m.divisors.filter bv).card := by
  classical
  let f : ArithmeticFunction ℕ := ArithmeticFunction.zeta * an
  have hf : f.IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.mul af
  have hprod := Nat.multiplicative_factorization f (fun a b h => hf.map_mul_of_coprime h) hf.map_one hm
  have hcard : f m = (m.divisors.filter bv).card := by
    rw [ArithmeticFunction.zeta_mul_apply, Finset.card_filter]
    exact Finset.sum_congr rfl fun d _ => ae d
  rw [← hcard, hprod, Erdos413.expProd, Finsupp.prod, Finsupp.prod]
  exact Finset.prod_congr rfl fun p hp =>
    (ag (Nat.prime_of_mem_primeFactors (by simpa using hp))
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))).symm

lemma bj (d : ℕ) (hd : bv d) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ d = a ^ 2 * b ^ 3 := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => exact (hd.1 rfl).elim
  | prime_pow p k hp =>
    have hk := (ak hp).mp hd
    by_cases h : k % 2 = 0
    · refine ⟨p ^ (k / 2), 1, pow_pos hp.pos _, by decide, ?_⟩
      rw [one_pow, mul_one, ← pow_mul]; congr 1; omega
    · refine ⟨p ^ ((k - 3) / 2), p, pow_pos hp.pos _, hp.pos, ?_⟩
      rw [← pow_mul, ← pow_add]; congr 1; omega
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨ha', hb'⟩ := (au hab (by omega) (by omega)).mp hd
    obtain ⟨x, y, _, _, e⟩ := iha ha'
    obtain ⟨u, v, _, _, f⟩ := ihb hb'
    exact ⟨x * u, y * v, by positivity, by positivity, by rw [e, f]; ring⟩

noncomputable def bx (q n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ q

lemma ar (q : ℕ) (hq : 1 < q) : Summable (bx q) := by
  unfold bx
  simpa [Nat.cast_add] using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ q) 1).2
    (Real.summable_one_div_nat_pow.2 hq)

lemma ao {f g : ℕ → ℝ} (hf : Summable f) (hg : ∀ n, 0 ≤ g n)
    (h : ∀ n, f n ≤ g n - g (n + 1)) : (∑' n, f n) ≤ g 0 := by
  refine le_of_tendsto' hf.hasSum.tendsto_sum_nat fun n => ?_
  have hp (k : ℕ) : (∑ i ∈ range k, f i) ≤ g 0 - g k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; linarith [h k]
  linarith [hp n, hg n]

lemma am : (∑' n, bx 2 n) ≤ 33 / 20 := by
  have hs := ar 2 (by decide)
  rw [← hs.sum_add_tsum_nat_add 10]
  have ht := ao ((summable_nat_add_iff 10).2 hs) (g := fun n : ℕ => 1 / ((n : ℝ) + 10))
    (fun _ => by positivity) fun n => by
      have hx : (0 : ℝ) < (n : ℝ) + 10 := by positivity
      calc bx 2 (n + 10) = 1 / (((n : ℝ) + 10) + 1) ^ 2 := by simp [bx, Nat.cast_add, add_assoc]
        _ ≤ 1 / (((n : ℝ) + 10) * ((n : ℝ) + 10 + 1)) := by gcongr; nlinarith
        _ = 1 / ((n : ℝ) + 10) - 1 / (((n + 1 : ℕ) : ℝ) + 10) := by push_cast; field_simp; ring
  have hb : (∑ i ∈ range 10, bx 2 i) + 1 / 10 ≤ (33 / 20 : ℝ) := by norm_num [sum_range_succ, bx]
  simp only [Nat.cast_zero, zero_add] at ht; linarith

lemma ax : (∑' n, bx 3 n) ≤ 121 / 100 := by
  have hs := ar 3 (by decide)
  rw [← hs.sum_add_tsum_nat_add 4]
  have ht := ao ((summable_nat_add_iff 4).2 hs) (g := fun n : ℕ => (1 / 2) / ((n : ℝ) + 4) ^ 2)
    (fun _ => by positivity) fun n => by
      let x : ℝ := (n : ℝ) + 4
      have hx : 0 < x := by positivity
      have heq : (1 / 2 : ℝ) / x ^ 2 - (1 / 2) / (((n + 1 : ℕ) : ℝ) + 4) ^ 2 =
          (2 * x + 1) / (2 * x ^ 2 * (x + 1) ^ 2) := by
        rw [show ((n + 1 : ℕ) : ℝ) + 4 = x + 1 by dsimp [x]; push_cast; ring]
        field_simp; ring
      rw [heq, show bx 3 (n + 4) = 1 / (x + 1) ^ 3 by dsimp [bx, x]; push_cast; ring_nf]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (x + 1) ^ 2 * (3 * x + 1) := by positivity
      nlinarith only [this]
  have hb : (∑ i ∈ range 4, bx 3 i) + 1 / 32 ≤ (121 / 100 : ℝ) := by norm_num [sum_range_succ, bx]
  norm_num at ht; linarith

lemma ay : Summable (Set.indicator {d | bv d} (fun d : ℕ => 1 / (d : ℝ))) ∧
    (∑' d, Set.indicator {d | bv d} (fun d : ℕ => 1 / (d : ℝ)) d) ≤ 3993 / 2000 := by
  classical
  have hrepr (d : {d : ℕ // bv d}) : ∃ x : ℕ × ℕ, d.val = (x.1 + 1) ^ 2 * (x.2 + 1) ^ 3 := by
    obtain ⟨a, b, ha, hb, h⟩ := bj d.val d.property
    exact ⟨(a - 1, b - 1), by simp [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, h]⟩
  let e : {d : ℕ // bv d} → ℕ × ℕ := fun d => Classical.choose (hrepr d)
  have he (d : {d : ℕ // bv d}) := Classical.choose_spec (hrepr d)
  have hi : Function.Injective e := fun a b hab =>
    Subtype.ext ((he a).trans ((congrArg (fun x : ℕ × ℕ => (x.1 + 1) ^ 2 * (x.2 + 1) ^ 3) hab).trans (he b).symm))
  let t : ℕ × ℕ → ℝ := fun x => bx 2 x.1 * bx 3 x.2
  have h₂ := ar 2 (by decide); have h₃ := ar 3 (by decide)
  have hbb (q n : ℕ) : 0 ≤ bx q n := by unfold bx; positivity
  have ht : Summable t := h₂.mul_of_nonneg h₃ (hbb 2) (hbb 3)
  have heq (d : {d : ℕ // bv d}) : t (e d) = 1 / (d.val : ℝ) := by
    have h : (d.val : ℝ) = ((e d).1 + 1 : ℝ) ^ 2 * ((e d).2 + 1 : ℝ) ^ 3 := by exact_mod_cast he d
    rw [h]; simp [t, bx, mul_comm]
  have hsub : Summable (fun d : {d : ℕ // bv d} => 1 / (d.val : ℝ)) := (ht.comp_injective hi).congr heq
  refine ⟨summable_subtype_iff_indicator.mp hsub, ?_⟩
  rw [← _root_.tsum_subtype]
  calc _ ≤ ∑' x, t x := hsub.tsum_le_tsum_of_inj e hi (fun x _ => mul_nonneg (hbb 2 _) (hbb 3 _))
          (fun d => (heq d).ge) ht
    _ = (∑' n, bx 2 n) * (∑' n, bx 3 n) := (h₂.tsum_mul_tsum h₃ ht).symm
    _ ≤ (33 / 20 : ℝ) * (121 / 100) := mul_le_mul am ax (tsum_nonneg (hbb 3)) (by norm_num)
    _ = 3993 / 2000 := by norm_num

noncomputable def bf (T m : ℕ) : ℕ := ((Icc 1 T).filter fun d => bv d ∧ d ∣ m).card

lemma ap (T m : ℕ) (hm : 0 < m) : bf T m ≤ Erdos413.expProd m := by
  rw [ab m hm.ne']
  refine card_le_card fun d hd => ?_
  have h := (mem_filter.mp hd).2
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.2, hm.ne'⟩, h.1⟩

lemma bq (T N m : ℕ) (hm : m ∈ Ico 1 N) :
    Erdos413.expProd m - bf T m = ((Ico (T + 1) N).filter fun d => bv d ∧ d ∣ m).card := by
  have hm' := mem_Ico.mp hm
  rw [ab m (by omega)]
  let F := m.divisors.filter bv; let G := (Icc 1 T).filter fun d => bv d ∧ d ∣ m
  have hsub : G ⊆ F := fun d hd => let h := (mem_filter.mp hd).2
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.2, by omega⟩, h.1⟩
  change F.card - G.card = _
  rw [← card_sdiff_of_subset hsub]
  congr 1; ext d
  simp only [F, G, Finset.mem_sdiff, mem_filter, Nat.mem_divisors, mem_Ico, mem_Icc]
  by_cases hg : bv d <;> by_cases hd : d ∣ m
  · have hp : 0 < d := Nat.pos_of_ne_zero hg.1
    have hle : d ≤ m := Nat.le_of_dvd (by omega) hd
    simp only [hg, hd, and_true, true_and]; omega
  · simp [hd]
  · simp [hg]
  · simp [hg]

lemma aw (N d : ℕ) (hd : 0 < d) : (((Ico 1 N).filter fun m => d ∣ m).card : ℝ) ≤ N / (d : ℝ) := by
  have hc : ((Ico 1 N).filter fun m => d ∣ m).card ≤ N / d := by
    rw [← card_range (N / d)]
    refine card_le_card_of_injOn (fun m => m / d - 1) (fun m hm => ?_) (fun a ha b hb he => ?_)
    · obtain ⟨hr, hdvd⟩ := mem_filter.mp hm; obtain ⟨h₁, h₂⟩ := mem_Ico.mp hr
      have hq : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd
      have hq' : m / d ≤ N / d := Nat.div_le_div_right h₂.le
      exact mem_range.mpr (by dsimp; omega)
    · obtain ⟨ha', hda⟩ := mem_filter.mp ha; obtain ⟨hb', hdb⟩ := mem_filter.mp hb
      have ha₁ := (mem_Ico.mp ha').1; have hb₁ := (mem_Ico.mp hb').1
      have ha₂ : 0 < a / d := Nat.div_pos (Nat.le_of_dvd (by omega) hda) hd
      have hb₂ : 0 < b / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdb) hd
      have hf : a / d = b / d := by dsimp at he; omega
      calc a = a / d * d := (Nat.div_mul_cancel hda).symm
        _ = b / d * d := by rw [hf]
        _ = b := Nat.div_mul_cancel hdb
  exact (Nat.cast_le.mpr hc).trans ((le_div_iff₀ (by exact_mod_cast hd)).2 (by exact_mod_cast Nat.div_mul_le_self N d))

noncomputable abbrev bd (d : ℕ) : ℝ := Set.indicator {d | bv d} (fun d : ℕ => 1 / (d : ℝ)) d

lemma br (d : ℕ) : 0 ≤ bd d := by by_cases h : bv d <;> simp [bd, Set.indicator, h]

noncomputable def bw (T : ℕ) : ℝ := ∑' d, bd (d + (T + 1))

lemma bm (T N : ℕ) : (∑ d ∈ Ico (T + 1) N, bd d) ≤ bw T := by
  calc _ = ∑ d ∈ range (N - (T + 1)), bd (d + (T + 1)) := by
        symm
        refine sum_bij (fun d _ => d + (T + 1)) (fun d hd => mem_Ico.mpr ⟨by omega, by have := mem_range.mp hd; omega⟩)
          (fun _ _ _ _ h => by omega) (fun d hd => ⟨d - (T + 1), mem_range.mpr (by have := mem_Ico.mp hd; omega),
            by have := mem_Ico.mp hd; omega⟩) (by simp)
    _ ≤ _ := ((summable_nat_add_iff (T + 1)).2 ay.1).sum_le_tsum _ (fun _ _ => br _)

lemma bt (T N : ℕ) : (∑ m ∈ Ico 1 N, ((Erdos413.expProd m - bf T m : ℕ) : ℝ)) ≤ (N : ℝ) * bw T := by
  calc _ = ∑ d ∈ Ico (T + 1) N, (if bv d then (((Ico 1 N).filter fun m => d ∣ m).card : ℝ) else 0) := by
        calc _ = ∑ m ∈ Ico 1 N, ∑ d ∈ Ico (T + 1) N, (if bv d ∧ d ∣ m then (1 : ℝ) else 0) := by
              refine sum_congr rfl fun m hm => ?_
              rw [bq T N m hm, card_filter, Nat.cast_sum]
              exact sum_congr rfl fun _ _ => by split_ifs <;> simp
          _ = _ := by
              rw [Finset.sum_comm]
              refine sum_congr rfl fun d _ => ?_
              by_cases hg : bv d
              · simp only [hg, true_and, if_true, card_filter, Nat.cast_sum]
                exact sum_congr rfl fun _ _ => by split_ifs <;> simp
              · simp [hg]
    _ ≤ ∑ d ∈ Ico (T + 1) N, (N : ℝ) * bd d := sum_le_sum fun d _ => by
        by_cases h : bv d
        · simpa [h, bd, Set.indicator, div_eq_mul_inv] using aw N d (Nat.pos_of_ne_zero h.1)
        · simp [h, bd, Set.indicator]
    _ = (N : ℝ) * ∑ d ∈ Ico (T + 1) N, bd d := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (bm T N) (by positivity)

noncomputable def bu (P : ℕ → Prop) (N : ℕ) : ℕ := ((range N).filter P).card

lemma bo (P : ℕ → Prop) (N : ℕ) : bu P N ≤ N := (card_filter_le ..).trans_eq (card_range _)

lemma bh (P : ℕ → Prop) (a b : ℕ) : bu P (a + b) = bu P a + bu (fun n => P (n + a)) b := by
  simp only [bu, card_filter, sum_range_add]
  congr 1; exact sum_congr rfl fun n _ => by rw [Nat.add_comm]

lemma bi (P : ℕ → Prop) {q : ℕ} (h : Function.Periodic P q) (k : ℕ) : bu P (k * q) = k * bu P q := by
  induction k with
  | zero => simp [bu]
  | succ k ih => rw [Nat.succ_mul, add_comm (k * q), bh, show (fun n => P (n + q)) = P from funext h, ih, Nat.succ_mul, add_comm]

lemma ai (P : ℕ → Prop) (B q : ℕ) (hq : 0 < q) (h : Function.Periodic (fun n => P (n + B)) q) :
    ∃ c : ℝ, Tendsto (fun n => (bu P n : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
  let Q : ℕ → Prop := fun n => P (n + B)
  let c : ℝ := (bu Q q : ℝ) / (q : ℝ)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := (div_le_one hqR).2 (by exact_mod_cast bo Q q)
  have hcq : (bu Q q : ℝ) = c * q := by dsimp [c]; field_simp
  refine ⟨c, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((tendsto_const_div_atTop_nhds_zero_nat _).eventually (gt_mem_nhds hε))
  refine ⟨max L (B + 1), fun n hn => ?_⟩
  have hnB : B ≤ n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let k := (n - B) / q; let r := (n - B) % q
  have hr : r < q := Nat.mod_lt _ hq
  have hk : k * q + r = n - B := by simpa [k, r, mul_comm] using Nat.div_add_mod (n - B) q
  have hsplit : B + (k * q + r) = n := by omega
  have hcount : bu P n = bu P B + k * bu Q q + bu Q r := by
    calc _ = bu P (B + (k * q + r)) := by rw [hsplit]
      _ = bu P B + bu Q (k * q + r) := bh _ _ _
      _ = _ := by rw [bh, bi Q h k, add_assoc, show (fun n => Q (n + k * q)) = Q from funext (h.nat_mul k)]
  have herr : (bu P n : ℝ) - c * n = (bu P B : ℝ) + bu Q r - (c * B + c * r) := by
    have hsplitR : (B : ℝ) + (k * q + r : ℝ) = n := by exact_mod_cast hsplit
    have hcountR : (bu P n : ℝ) = bu P B + (k : ℝ) * bu Q q + bu Q r := by exact_mod_cast hcount
    rw [hcountR, hcq, ← hsplitR]; ring
  have hBcnt : (bu P B : ℝ) ≤ B := by exact_mod_cast bo P B
  have hRcnt : (bu Q r : ℝ) ≤ r := by exact_mod_cast bo Q r
  have hr' : (r : ℝ) ≤ q := by exact_mod_cast hr.le
  have hcb : c * (B : ℝ) ≤ B := by simpa using mul_le_mul_of_nonneg_right hc₁ (Nat.cast_nonneg B)
  have hcr : c * (r : ℝ) ≤ r := by simpa using mul_le_mul_of_nonneg_right hc₁ (Nat.cast_nonneg r)
  have habs : |(bu P n : ℝ) - c * n| ≤ B + q := by
    rw [herr, abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (bu P B), Nat.cast_nonneg (α := ℝ) (bu Q r),
      mul_nonneg hc₀ (Nat.cast_nonneg (α := ℝ) B), mul_nonneg hc₀ (Nat.cast_nonneg (α := ℝ) r)]
  rw [Real.dist_eq, show (bu P n : ℝ) / n - c = ((bu P n : ℝ) - c * n) / n by field_simp, abs_div, abs_of_pos hnR]
  exact (div_le_div_of_nonneg_right habs hnR.le).trans_lt (hL n (by omega))

def bs (f : ℕ → ℕ) (n : ℕ) : Prop := ∃ m ∈ Ico 1 n, n < m + f m

lemma av (T : ℕ) : Function.Periodic (bf T) (Nat.factorial T) := fun _ => by
  unfold bf; congr 1
  refine filter_congr fun _ hd => and_congr_right fun _ =>
    (Nat.dvd_add_iff_left (Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)).symm

lemma ad (T : ℕ) : Function.Periodic (fun n => bs (bf T) (n + (T + 1))) (Nat.factorial T) := by
  let f := bf T; let q := Nat.factorial T
  have hp : Function.Periodic f q := av T
  change ∀ i : ℕ, bs f (i + q + (T + 1)) = bs f (i + (T + 1))
  intro i; set n := i + (T + 1); rw [show i + q + (T + 1) = n + q by omega]; apply propext
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, _⟩
    have := mem_Ico.mp hm
    have hmf : f m ≤ T := (card_filter_le ..).trans (by simp)
    have hh := hp (m - q); rw [show m - q + q = m by omega] at hh
    exact ⟨m - q, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨m, hm, _⟩
    have := mem_Ico.mp hm; have := hp m
    exact ⟨m + q, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩

lemma aj (T N : ℕ) : bu (bs (bf T)) N ≤ bu (bs Erdos413.expProd) N ∧
    ((bu (bs Erdos413.expProd) N - bu (bs (bf T)) N : ℕ) : ℝ) ≤ (N : ℝ) * bw T := by
  let a := (range N).filter (bs Erdos413.expProd)
  let b := (range N).filter (bs (bf T))
  have hab : b ⊆ a := fun n hn => by
    obtain ⟨hN, m, hm, hmn⟩ := mem_filter.mp hn
    have hf := ap T m (mem_Ico.mp hm).1
    exact mem_filter.mpr ⟨hN, m, hm, by omega⟩
  refine ⟨card_le_card hab, ?_⟩
  change ((a.card - b.card : ℕ) : ℝ) ≤ _
  rw [← card_sdiff_of_subset hab]
  have hsub : a \ b ⊆ (Ico 1 N).biUnion (fun m => Ico (m + bf T m) (m + Erdos413.expProd m)) := fun n hn => by
    obtain ⟨ha, hb⟩ := mem_sdiff.mp hn
    obtain ⟨hN, m, hm, hmn⟩ := mem_filter.mp ha
    have hi := mem_Ico.mp hm; have hN' := mem_range.mp hN
    have hn' : m + bf T m ≤ n := by by_contra! hh; exact hb (mem_filter.mpr ⟨hN, m, hm, hh⟩)
    exact mem_biUnion.mpr ⟨m, mem_Ico.mpr ⟨hi.1, hi.2.trans hN'⟩, mem_Ico.mpr ⟨hn', hmn⟩⟩
  calc _ ≤ ∑ m ∈ Ico 1 N, ((Ico (m + bf T m) (m + Erdos413.expProd m)).card : ℝ) :=
        by exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ = ∑ m ∈ Ico 1 N, ((Erdos413.expProd m - bf T m : ℕ) : ℝ) := by simp only [Nat.card_Ico, Nat.add_sub_add_left]
    _ ≤ _ := bt T N

noncomputable def bg (f : ℕ → ℕ) (n : ℕ) : ℝ := (bu (bs f) n : ℝ) / (n : ℝ)

lemma bn (T n : ℕ) : dist (bg Erdos413.expProd n) (bg (bf T) n) ≤ bw T := by
  by_cases hn : n = 0
  · simp [hn, bg, bw, tsum_nonneg (fun _ => br _)]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨h₁, h₂⟩ := aj T n
  have ha : (bu (bs (bf T)) n : ℝ) ≤ (bu (bs Erdos413.expProd) n : ℝ) := by exact_mod_cast h₁
  rw [Nat.cast_sub h₁] at h₂
  unfold bg; rw [Real.dist_eq, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr ha) hn'.le)]
  exact (div_le_iff₀ hn').2 (by simpa [mul_comm] using h₂)

lemma be : Tendsto bw atTop (𝓝 0) := by
  let total : ℝ := ∑' d, bd d
  have h₀ := (tendsto_const_nhds (x := total)).sub ((ay.1.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at h₀
  refine h₀.congr fun T => ?_
  have h := ay.1.sum_add_tsum_nat_add (T + 1); dsimp [bw, total]; linarith

lemma ba : ∃ c : ℝ, Tendsto (bg Erdos413.expProd) atTop (𝓝 c) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  have h₄ : 0 < ε / 4 := by linarith
  obtain ⟨T, hT⟩ := (be.eventually (gt_mem_nhds h₄)).exists
  obtain ⟨c, hc⟩ := ai (bs (bf T)) (T + 1) (Nat.factorial T) (Nat.factorial_pos _) (ad T)
  change Tendsto (bg (bf T)) atTop (𝓝 c) at hc
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hc (ε / 4) h₄
  refine ⟨N, fun m hm n hn => ?_⟩
  let a := bg Erdos413.expProd; let b := bg (bf T)
  change dist (a m) (a n) < ε
  have h₁ : dist (a m) (b m) < ε / 4 := (bn T m).trans_lt hT
  have h₂ : dist (b n) (a n) < ε / 4 := by rw [dist_comm]; exact (bn T n).trans_lt hT
  have h₃ : dist (b m) c < ε / 4 := hN m hm
  have h₄' : dist c (b n) < ε / 4 := by rw [dist_comm]; exact hN n hn
  linarith [dist_triangle (a m) (b m) (a n), dist_triangle (b m) c (a n), dist_triangle c (b n) (a n)]

lemma aq (n : ℕ) : bg Erdos413.expProd n ≤ 1993 / 2000 := by
  have htail : bw 1 ≤ 1993 / 2000 := by
    have he : (∑ d ∈ range 2, bd d) = 1 := by norm_num [sum_range_succ, bd, bv, Set.indicator]
    have h := ay.1.sum_add_tsum_nat_add 2
    change (∑ d ∈ range 2, bd d) + bw 1 = (∑' d, bd d) at h
    rw [he] at h; linarith [ay.2]
  have hzero : bg (bf 1) n = 0 := by
    have hh (x : ℕ) : ¬ bs (bf 1) x := fun ⟨m, hm, hxm⟩ => by
      have h1 : bf 1 m = 1 := by unfold bf; rw [Icc_self, filter_true_of_mem] <;>
        [simp; exact fun _ hd => mem_singleton.mp hd ▸ ⟨bp, one_dvd m⟩]
      rw [h1] at hxm; have := (mem_Ico.mp hm).2; omega
    simp [bg, bu, hh]
  have h := (bn 1 n).trans htail
  rw [hzero, Real.dist_eq, sub_zero] at h
  exact (le_abs_self _).trans h

lemma aa (n : ℕ) : Erdos413.IsBarrier (fun m => (Erdos413.expProd m : ℝ)) n ↔ ¬ bs Erdos413.expProd n := by
  have hzero : Erdos413.expProd 0 = 1 := by simp [Erdos413.expProd]
  refine ⟨fun h ⟨m, hm, hlt⟩ => ?_, fun h m hmn => ?_⟩
  · have ha := h m (mem_Ico.mp hm).2
    change (m : ℝ) + (Erdos413.expProd m : ℝ) ≤ n at ha
    exact (not_lt_of_ge (by exact_mod_cast ha : m + Erdos413.expProd m ≤ n)) hlt
  · change (m : ℝ) + (Erdos413.expProd m : ℝ) ≤ n
    by_cases hm : m = 0
    · subst m; rw [hzero]; exact_mod_cast (show 0 + 1 ≤ n by omega)
    · exact_mod_cast (le_of_not_gt fun hlt => h ⟨m, mem_Ico.mpr ⟨by omega, hmn⟩, hlt⟩ : m + Erdos413.expProd m ≤ n)

lemma ah (N : ℕ) (hN : 0 < N) :
    {n | Erdos413.IsBarrier (fun m => (Erdos413.expProd m : ℝ)) n}.partialDensity Set.univ N = 1 - bg Erdos413.expProd N := by
  let b := (range N).filter (fun n => ¬ bs Erdos413.expProd n)
  have hB : ((b : Finset ℕ) : Set ℕ) = {n | Erdos413.IsBarrier (fun m => (Erdos413.expProd m : ℝ)) n} ∩ Set.Iio N := by
    ext n; simp [b, aa, and_comm]
  have hb : b.card = N - bu (bs Erdos413.expProd) N := by
    have hsum := card_filter_add_card_filter_not (s := range N) (p := bs Erdos413.expProd)
    rw [card_range] at hsum; unfold bu; dsimp [b]; omega
  rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, ← hB, Set.ncard_coe_finset, Nat.ncard_Iio,
    hb, Nat.cast_sub (bo _ _), sub_div, div_self (by exact_mod_cast hN.ne')]
  rfl

lemma main : type_of% @Erdos413.erdos_413.variants.hasPosDensity_barrier_expProd := by
  obtain ⟨c, hc⟩ := ba
  have hcb : c ≤ 1993 / 2000 := le_of_tendsto' hc aq
  refine ⟨1 - c, by linarith, (tendsto_const_nhds.sub hc).congr' (eventually_atTop.2 ⟨1, fun n hn => (ah n hn).symm⟩)⟩

end E413

theorem OMA.solution : type_of% @Erdos413.erdos_413.variants.hasPosDensity_barrier_expProd :=
  E413.main
