import OMAReductions.R_Erdos1201_erdos_1201_R1_H2_R1

/-! First moment via a logarithmic telescoping bound for reciprocal primes. -/
open Filter Finset Real
open ArithmeticFunction hiding log
open scoped Classical
namespace FirstMoment
noncomputable section

def A (n : ℕ) := ∑ d ∈ Ioc 0 n, vonMangoldt d / (d : ℝ)
def B (n : ℕ) := ∑ d ∈ Ioc 0 n, if d.Prime then log (d : ℝ) / d else 0

lemma logs (n : ℕ) :
    log (n.factorial : ℝ) = ∑ d ∈ Ioc 0 n, (n / d : ℕ) * vonMangoldt d := by
  have e : log (n.factorial : ℝ) = ∑ m ∈ Ioc 0 n, log (m : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity),
        ih, sum_Ioc_succ_top (by omega), add_comm]
  rw [e]
  calc
    _ = ∑ m ∈ Ioc 0 n, ∑ d ∈ Ioc 0 n, if d ∣ m then vonMangoldt d else 0 := by
      apply sum_congr rfl
      intro m hm
      obtain ⟨hm, hmn⟩ := mem_Ioc.mp hm
      rw [← vonMangoldt_sum, ← sum_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm, (Nat.le_of_dvd hm h.1).trans hmn⟩, h.1⟩,
        fun h => ⟨h.2, hm.ne'⟩⟩
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]


lemma floorBound (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / d ≤ (n / d : ℕ) + (1 : ℝ) := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ n hd).le

lemma Abounds (n : ℕ) (hn : 0 < n) :
    log (n : ℝ) - 1 ≤ A n ∧ A n ≤ log (n : ℝ) + (log 4 + 4) := by
  have hn' : (0 : ℝ) < n := by positivity
  have lo := Stirling.le_log_factorial_stirling hn.ne'
  have hi : log (n.factorial : ℝ) ≤ n * log (n : ℝ) := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast Nat.factorial_le_pow n
  have h : log (n.factorial : ℝ) ≤ n * A n := by
    rw [logs, A, mul_sum]
    apply sum_le_sum
    intro d hd
    rw [← mul_div_assoc, mul_comm (n : ℝ), mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg
  have g : (n : ℝ) * A n ≤ log (n.factorial : ℝ) + Chebyshev.psi n := by
    rw [logs, A, mul_sum, Chebyshev.psi, Nat.floor_natCast, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    convert mul_le_mul_of_nonneg_right (floorBound n d (mem_Ioc.mp hd).1)
      (show 0 ≤ vonMangoldt d from vonMangoldt_nonneg) using 1 <;> ring
  constructor
  · apply le_of_mul_le_mul_left _ hn'
    have hl := log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    have hp := log_nonneg (show 1 ≤ 2 * π by linarith [Real.pi_gt_three])
    linarith
  · apply le_of_mul_le_mul_left _ hn'
    linarith [Chebyshev.psi_le_const_mul_self hn'.le]


lemma bounds : ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    log ((n : ℝ) + 1) ≤ B n + C ∧ B n + C ≤ log n + (C + log 4 + 4) := by
  let f := fun n : ℕ => (if n.Prime then 0 else vonMangoldt n) / (n : ℝ)
  have hf : Summable f := by
    convert vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1) using 1
    funext n
    simp [f, vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]
  have hf0 : ∀ n, 0 ≤ f n := fun n => div_nonneg (by split <;> simp [vonMangoldt_nonneg]) (by positivity)
  refine ⟨(∑' n, f n) + 2, fun n hn => ?_⟩
  have e : A n = B n + ∑ d ∈ Ioc 0 n, f d := by
    rw [A, B, ← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    by_cases hd : d.Prime
    · simp [f, hd, vonMangoldt_apply_prime hd]
    · simp [f, hd]
  have hl : log ((n : ℝ) + 1) ≤ log n + 1 := by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc
      _ ≤ log (n * (2 : ℝ)) := log_le_log (by positivity) (by linarith)
      _ ≤ _ := by rw [log_mul (by positivity) (by norm_num)]; linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  constructor
  · linarith [(Abounds n hn).1, hf.sum_le_tsum (Ioc 0 n) (fun i _ => hf0 i)]
  · linarith [(Abounds n hn).2, sum_nonneg (s := Ioc 0 n) (fun i _ => hf0 i)]


def primes (m n : ℕ) := (Ioc m n).filter Nat.Prime

lemma telescope (C : ℝ) (h : ∀ n : ℕ, 0 < n → log ((n : ℝ) + 1) ≤ B n + C)
    (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    log (B n + C) - log (B m + C) ≤ ∑ p ∈ primes m n, 1 / (p : ℝ) := by
  unfold primes
  rw [sum_filter]
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn]
    have step : log (B (n+1) + C) - log (B n + C) ≤
        if (n+1).Prime then 1 / ((n+1 : ℕ) : ℝ) else 0 := by
      have e : B (n+1) = B n + (if (n+1).Prime then log ((n+1 : ℕ) : ℝ) / (n+1 : ℕ) else 0) :=
        sum_Ioc_succ_top (Nat.zero_le n) _
      rw [e]
      split
      · push_cast
        have hl := h n (by omega)
        have hp : 0 < log ((n : ℝ) + 1) := log_pos (by simpa using (show (0 : ℝ) < n by exact_mod_cast hm.trans_le hn))
        have hb := hp.trans_le hl
        have hb' : 0 < B n + log ((n : ℝ)+1) / (n+1) + C := by
          linarith [show 0 < log ((n : ℝ)+1) / (n+1) by positivity]
        rw [← log_div hb'.ne' hb.ne']
        refine (log_le_sub_one_of_pos (div_pos hb' hb)).trans ?_
        rw [sub_le_iff_le_add, div_le_iff₀ hb]
        field_simp
        linarith
      · simp
    linarith


lemma reciprocal (a t : ℝ) (ha : 0 < a) (ha' : a < 1) (ht : 0 < t) :
    ∀ᶠ x : ℕ in atTop, -log a - t ≤ ∑ p ∈ primes ⌊(x : ℝ) ^ a⌋₊ x, 1 / (p : ℝ) := by
  obtain ⟨C,h⟩ := bounds
  let b := a * exp t
  have hab : a < b := lt_mul_of_one_lt_right ha (one_lt_exp_iff.mpr ht)
  have hb := ha.trans hab
  have lim := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (eventually_ge_atTop ((C + log 4 + 4) / (b-a))),
    eventually_gt_atTop 1] with x hx hx1
  change _ ≤ log (x : ℝ) at hx
  have hx' : 1 < (x : ℝ) := by exact_mod_cast hx1
  have hx0 : 0 < (x : ℝ) := by linarith
  let m := ⌊(x : ℝ) ^ a⌋₊
  have hm : 0 < m := Nat.floor_pos.mpr (one_le_rpow hx'.le ha.le)
  have hm' : (m : ℝ) ≤ (x : ℝ) ^ a := Nat.floor_le (by positivity)
  have hmx : m ≤ x := Nat.cast_le.mp (hm'.trans (rpow_le_self_of_one_le hx'.le ha'.le))
  refine le_trans ?_ (telescope C (fun n hn => (h n hn).1) m x hm hmx)
  have hu : B m + C ≤ b * log x := by
    have g := log_le_log (show (0 : ℝ) < m by positivity) hm'
    rw [log_rpow hx0] at g
    linarith [(h m hm).2, (div_le_iff₀ (sub_pos.mpr hab)).mp hx]
  have hl := (log_le_log hx0 (show (x : ℝ) ≤ x + 1 by linarith)).trans (h x (by omega)).1
  have hp : 0 < B m + C := (log_pos (by simpa using (show (0 : ℝ) < m by positivity))).trans_le (h m hm).1
  have g := log_le_log hp hu
  rw [log_mul hb.ne' (log_pos hx').ne', show log b = log a + t by
    rw [show b = a * exp t from rfl, log_mul ha.ne' (exp_pos t).ne', log_exp]] at g
  linarith [log_le_log (log_pos hx') hl]


abbrev hit (a : ℝ) (n i : ℕ) : Prop :=
  0 < n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧ (n : ℝ) ^ a < (p : ℝ)

lemma count (a : ℝ) (ha : 1 / 2 < a) (x i : ℕ) (hx : 1 < x)
    (hi : (i : ℝ) ≤ (x : ℝ) ^ a) :
    (∑ p ∈ primes ⌊(x : ℝ) ^ a⌋₊ x, ((x-1) / p : ℕ)) ≤
      #((range x).filter fun n => hit a n i) := by
  let S := primes ⌊(x : ℝ) ^ a⌋₊ x
  let D := fun p : ℕ => (Ioc 0 (x-1)).filter fun m => p ∣ m
  have big : ∀ p ∈ S, (x : ℝ) ^ a < (p : ℝ) := fun p hp =>
    (Nat.floor_lt (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hp).1).1
  have dis : (S : Set ℕ).PairwiseDisjoint D := by
    intro p hp q hq hpq
    apply disjoint_left.mpr
    intro m hmp hmq
    obtain ⟨hm, hd⟩ := mem_filter.mp hmp
    obtain ⟨hm0,hmx⟩ := mem_Ioc.mp hm
    have hc := (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hpq
    have hle := (Nat.le_of_dvd hm0 (hc.mul_dvd_of_dvd_of_dvd hd (mem_filter.mp hmq).2)).trans
      (hmx.trans (Nat.sub_le x 1))
    have hx' : 1 < (x : ℝ) := by exact_mod_cast hx
    have hlt : (x : ℝ) < p * (q : ℝ) := calc
      _ = (x : ℝ) ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ (x : ℝ) ^ (a+a) := rpow_le_rpow_of_exponent_le hx'.le (by linarith)
      _ = _ := rpow_add (by positivity) a a
      _ < _ := mul_lt_mul (big p hp) (big q hq).le (by positivity) ((show 0 < (x : ℝ) ^ a by positivity).trans (big p hp)).le
    exact hlt.not_ge (by exact_mod_cast hle)
  have e : #(S.biUnion D) = ∑ p ∈ S, (x-1) / p := by
    rw [card_biUnion dis]
    simp [D, Nat.Ioc_filter_dvd_card_eq_div]
  rw [← e]
  have aux : ∀ m ∈ S.biUnion D, i < m ∧ hit a (m-i) i ∧ m-i < x := by
    intro m hm
    obtain ⟨p,hp,hmp⟩ := mem_biUnion.mp hm
    obtain ⟨hm,hd⟩ := mem_filter.mp hmp
    obtain ⟨hm0,hmx⟩ := mem_Ioc.mp hm
    have hip : i < p := by exact_mod_cast hi.trans_lt (big p hp)
    have him := hip.trans_le (Nat.le_of_dvd hm0 hd)
    refine ⟨him, ⟨by omega, p, (mem_filter.mp hp).2, by rwa [Nat.sub_add_cancel him.le], ?_⟩, by omega⟩
    exact lt_of_le_of_lt (rpow_le_rpow (by positivity) (Nat.cast_le.mpr (by omega)) (by linarith)) (big p hp)
  apply card_le_card_of_injOn (fun m => m-i)
  · intro m hm
    exact mem_filter.mpr ⟨mem_range.mpr (aux m hm).2.2, (aux m hm).2.1⟩
  · intro m hm n hn he
    have := (aux m hm).1
    have := (aux n hn).1
    dsimp at he
    omega


lemma small (t : ℝ) (ht : 0 < t) :
    ∀ᶠ x : ℕ in atTop, 2 * (x.primeCounting : ℝ) ≤ t * x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 * (log 4 + 1) / t)), eventually_gt_atTop 1] with x h g hx
  rw [Nat.floor_natCast] at h
  change _ ≤ log (x : ℝ) at g
  have hl := log_pos (show 1 < (x : ℝ) by exact_mod_cast hx)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hl]
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp g) (Nat.cast_nonneg (α := ℝ) x)]

lemma shifts (a t : ℝ) (ha : 1 / 2 < a) (hu : a < 1) (ht : 0 < t) (k : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ i ≤ k, (-log a - 2*t) * x ≤
      (#((range x).filter fun n => hit a n i) : ℝ) := by
  have ha0 : 0 < a := by linarith
  filter_upwards [reciprocal a t ha0 hu ht, small t ht, eventually_gt_atTop 1,
    ((tendsto_rpow_atTop ha0).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (k : ℝ))] with x hr hs hx hk
  intro i hi
  let S := primes ⌊(x : ℝ) ^ a⌋₊ x
  have hc := count a ha x i hx ((Nat.cast_le.mpr hi).trans hk)
  apply le_trans _ (Nat.cast_le.mpr hc)
  rw [Nat.cast_sum]
  have hcard : S.card ≤ x.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card fun p hp => Nat.mem_primesLE.mpr
      ⟨(mem_Ioc.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have h : (∑ p ∈ S, ((x : ℝ) * (1 / (p : ℝ)) - 2)) ≤
      ∑ p ∈ S, (((x-1)/p : ℕ) : ℝ) := by
    apply sum_le_sum
    intro p hp
    have hp0 := (mem_filter.mp hp).2.pos
    have g := floorBound (x-1) p hp0
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div] at g
    rw [← mul_div_assoc, mul_one]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (show (1 : ℝ) ≤ p by exact_mod_cast hp0)]
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  apply le_trans _ h
  linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) x),
    (Nat.cast_le.mpr hcard : (S.card : ℝ) ≤ x.primeCounting)]

end
end FirstMoment
open FirstMoment

theorem OMA.solution : OMA.R_Erdos1201_erdos_1201_R1_H2_R1.H1 := by
  intro ε he hu k δ hd
  let a := 1 - ε
  have ha : 1 / 2 < a := by unfold a; linarith
  have hu' : a < 1 := by unfold a; linarith
  have hl := neg_pos.mpr (log_neg (by linarith : 0 < a) hu')
  let t := δ * (-log a) / 2
  filter_upwards [shifts a t ha hu' (by unfold t; positivity) k] with x h
  change _ ≤ ∑ n ∈ range x, (#((range (k+1)).filter fun i => hit a n i) : ℝ) /
    ((k + 1 : ℝ) * (-log a))
  rw [← sum_div, le_div_iff₀ (by positivity)]
  have e (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
      (#(s.filter P) : ℝ) = ∑ j ∈ s, if P j then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [e]
  rw [sum_comm]
  have g := sum_le_sum (s := range (k+1)) (fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi)))
  simp only [e, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at g
  apply le_trans _ g
  unfold t
  exact le_of_eq (by ring)

