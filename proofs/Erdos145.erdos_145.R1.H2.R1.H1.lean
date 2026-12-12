import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1

/-! Fixed squarefree gaps via finite periodic sieves. -/
open Filter Finset Erdos145
open scoped Topology
noncomputable section
namespace GapDensity
open scoped Classical

def mean (f : ℕ → ℝ) (N : ℕ) := (∑ i ∈ range N, f i) / (N : ℝ)

lemma periodicMean (f : ℕ → ℝ) (p : ℕ) (hp : 0 < p) (hf : Function.Periodic f p) :
    ∃ b, Tendsto (mean f) atTop (𝓝 b) := by
  let b := mean f p
  let F := fun n : ℕ => (∑ i ∈ range n, f i) - n * b
  have per : Function.Periodic F p := by
    intro n
    unfold F
    rw [add_comm n p, sum_range_add, Nat.cast_add]
    have e : (∑ i ∈ range n, f (p + i)) = ∑ i ∈ range n, f i :=
      sum_congr rfl fun i _ => by rw [add_comm, hf i]
    have eb : (p : ℝ) * b = ∑ i ∈ range p, f i := by
      unfold b mean
      field_simp
    rw [e, add_mul, eb]
    ring
  obtain ⟨k, _, hk⟩ := exists_max_image (range p) (fun i => |F i|)
    ⟨0, mem_range.mpr hp⟩
  refine ⟨b, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (|F k| / ε)),
    eventually_gt_atTop 0] with n hn hn'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'
  have h := hk (n % p) (mem_range.mpr (Nat.mod_lt n hp))
  rw [per.map_mod_nat] at h
  rw [Real.dist_eq, show mean f n - b = F n / n by unfold mean F; field_simp,
    abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
  exact h.trans_lt (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hn)

def sieve (S : Finset ℕ) (n : ℕ) := ∀ p ∈ S, Nat.Prime p → ¬ p * p ∣ n

lemma sievePer (S : Finset ℕ) : ∃ P : ℕ, 0 < P ∧ Function.Periodic (sieve S) P := by
  let m := (S.sup id).factorial
  refine ⟨m*m, Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _), ?_⟩
  intro n
  unfold sieve
  apply propext
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun h => ?_
  have hd : p ∣ m := Nat.dvd_factorial h.pos (le_sup (f := id) hp)
  rw [← Nat.dvd_add_iff_left (mul_dvd_mul hd hd)]

def bad (S : Finset ℕ) (M : ℕ) :=
  (range (M+1)).filter fun k => k ≠ 0 ∧ sieve S k ∧ ¬ Squarefree k

lemma badBound (δ : ℝ) (hd : 0 < δ) :
    ∃ S, ∀ M : ℕ, (#(bad S M) : ℝ) ≤ M * δ := by
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)) δ hd
  refine ⟨S, fun M => ?_⟩
  let T := range (M+1) \ S
  let B := fun p : ℕ => (range (M+1)).filter fun k => k ≠ 0 ∧ p*p ∣ k
  have sub : bad S M ⊆ T.biUnion B := by
    intro k hk
    obtain ⟨hk, hk0, hs, hn⟩ := mem_filter.mp hk
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨p, hp, hpk⟩ := hn
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (dvd_trans (dvd_mul_right p p) hpk)
    exact mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨mem_range.mpr (hl.trans_lt (mem_range.mp hk)),
      fun h => hs p h hp hpk⟩, mem_filter.mpr ⟨hk, hk0, hpk⟩⟩
  have ht := hS T (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
  rw [Real.norm_eq_abs] at ht
  calc
    _ ≤ ((∑ p ∈ T, #(B p) : ℕ) : ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ (M : ℝ) * ∑ p ∈ T, 1 / (p : ℝ)^2 := by
      rw [Nat.cast_sum, mul_sum]
      apply sum_le_sum
      intro p _
      unfold B
      rw [Nat.card_multiples', ← mul_div_assoc, mul_one, sq, ← Nat.cast_mul]
      exact Nat.cast_div_le
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_lt.mp ht).2.le (by positivity)

def hit (d : ℕ) (Q : ℕ → Prop) (n : ℕ) : ℝ :=
  if ∀ j ≤ d, Q (n+1+j) ↔ j = 0 ∨ j = d then 1 else 0

lemma hitMean (d : ℕ) : ∃ b, Tendsto (mean (hit d Squarefree)) atTop (𝓝 b) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε he
  let δ := ε / (8 * ((d : ℝ)+1))
  obtain ⟨S, hS⟩ := badBound δ (by unfold δ; positivity)
  obtain ⟨P, hp, hs⟩ := sievePer S
  have per : Function.Periodic (hit d (sieve S)) P := by
    intro n
    have e (j : ℕ) : sieve S (n+P+1+j) = sieve S (n+1+j) := by
      rw [show n+P+1+j = n+1+j+P by omega, hs _]
    simp only [hit, e]
  obtain ⟨b, hb⟩ := periodicMean _ _ hp per
  refine ⟨Metric.ball b (ε/2), ?_, fun x hx y hy => ?_⟩
  · change ∀ᶠ N in atTop, dist (mean (hit d Squarefree) N) b < ε/2
    filter_upwards [eventually_gt_atTop d,
      Metric.tendsto_nhds.mp hb (ε/4) (by positivity)] with N hN h
    refine (dist_triangle _ (mean (hit d (sieve S)) N) _).trans_lt ?_
    suffices dist (mean (hit d Squarefree) N) (mean (hit d (sieve S)) N) ≤ ε/4 by linarith
    let B := bad S (N+d)
    let E := fun j : ℕ => (range N).filter fun n => n+1+j ∈ B
    let U := (range (d+1)).biUnion E
    have hu : (#U : ℝ) ≤ ((d : ℝ)+1) * ((N : ℝ)+d) * δ := by
      have hc : #U ≤ ∑ _j ∈ range (d+1), #B := by
        refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
        exact card_le_card_of_injOn (fun n => n+1+j) (fun n hn => (mem_filter.mp hn).2)
          (fun n _ m _ heq => by dsimp at heq; omega)
      simp only [sum_const, card_range, smul_eq_mul] at hc
      rw [mul_assoc]
      refine (Nat.cast_le.mpr hc).trans ?_
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (by simpa [B] using hS (N+d)) (by positivity)
    have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [Real.dist_eq, mean, mean, ← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn,
      ← sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ range N, |hit d Squarefree i - hit d (sieve S) i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range N, if i ∈ U then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro i hi
        by_cases hiu : i ∈ U
        · rw [if_pos hiu]
          unfold hit
          split <;> split <;> norm_num
        have eq (j : ℕ) (hj : j ≤ d) : Squarefree (i+1+j) ↔ sieve S (i+1+j) := by
          refine ⟨fun hq p _ hpr => Nat.squarefree_iff_prime_squarefree.mp hq p hpr, fun hq => ?_⟩
          by_contra hns
          have hil := mem_range.mp hi
          exact hiu (mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), mem_filter.mpr
            ⟨hi, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hq, hns⟩⟩⟩)
        have ee : hit d Squarefree i = hit d (sieve S) i := by
          unfold hit
          simp +contextual only [eq]
        rw [ee, sub_self, abs_zero, if_neg hiu]
      _ ≤ (#U : ℝ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact Nat.cast_le.mpr (card_le_card fun _ hi => (mem_filter.mp hi).2)
      _ ≤ _ := hu.trans (by
        have hl : (d : ℝ) ≤ N := by exact_mod_cast hN.le
        unfold δ
        field_simp
        nlinarith)
  · rw [Metric.mem_ball] at hx hy
    linarith [dist_triangle_right x y b]

lemma sq (n : ℕ) : Squarefree (s n) := Nat.nth_mem_of_infinite Nat.squarefree_infinite n

lemma occurs {k : ℕ} (hk : Squarefree k) : ∃ n, s n = k :=
  ⟨Nat.count Squarefree k, Nat.nth_count hk⟩

lemma atIndex (n d : ℕ) (hd : 0 < d) :
    hit d Squarefree (s n - 1) = if s (n+1) - s n = d then 1 else 0 := by
  have sm : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite
  have hlt : s n < s (n+1) := sm (Nat.lt_succ_self n)
  have hp := Nat.pos_of_ne_zero (sq n).ne_zero
  unfold hit
  rw [Nat.sub_add_cancel hp]
  have iff' : (∀ j ≤ d, Squarefree (s n+j) ↔ j = 0 ∨ j = d) ↔ s (n+1) - s n = d := by
    constructor
    · intro h
      obtain ⟨m, hm⟩ := occurs ((h d le_rfl).mpr (.inr rfl))
      have hnm : n < m := sm.lt_iff_lt.mp (by omega)
      have hl := sm.monotone (show n+1 ≤ m by omega)
      have hs : Squarefree (s n + (s (n+1) - s n)) := by
        rw [Nat.add_sub_of_le hlt.le]
        exact sq _
      have := (h _ (by omega : s (n+1) - s n ≤ d)).mp hs
      omega
    · intro he j hj
      constructor
      · intro h
        obtain ⟨m, hm⟩ := occurs h
        by_cases hmn : m ≤ n
        · have := sm.monotone hmn
          omega
        have := sm.monotone (show n+1 ≤ m by omega)
        omega
      · rintro (rfl | rfl)
        · exact sq n
        · rw [show s n + j = s (n+1) by omega]
          exact sq _
  simp only [iff']

lemma convertSum (x : ℝ) (d : ℕ) (hd : 0 < d) :
    (∑ n ∈ A x, if s (n+1) - s n = d then (1 : ℝ) else 0) =
      ∑ i ∈ range ⌊x⌋₊, hit d Squarefree i := by
  have ha (n : ℕ) : n ∈ A x ↔ s n ≤ ⌊x⌋₊ := by simp [A]
  let R := range ⌊x⌋₊
  trans ∑ i ∈ R with Squarefree (i+1), hit d Squarefree i
  · refine sum_bij (fun n _ => s n - 1) ?_ ?_ ?_ (fun n _ => (atIndex n d hd).symm)
    · intro n hn
      have := (ha n).mp hn
      have hp := Nat.pos_of_ne_zero (sq n).ne_zero
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hp]; exact sq n⟩
    · intro n _ m _ h
      have := (sq n).ne_zero
      have := (sq m).ne_zero
      exact (Nat.nth_injective Nat.squarefree_infinite) (show s n = s m by omega)
    · intro i hi
      obtain ⟨hr, hq⟩ := mem_filter.mp hi
      obtain ⟨n, hn⟩ := occurs hq
      have := mem_range.mp hr
      exact ⟨n, (ha n).mpr (by omega), by omega⟩
  · rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · rfl
    · rename_i h
      symm
      apply if_neg
      intro he
      exact h ((he 0 (Nat.zero_le _)).mpr (.inl rfl))

end GapDensity

open GapDensity

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R1_H2_R1.H1 := by
  intro a _ K hK
  choose b hb using hitMean
  let D := Icc 1 ⌊K⌋₊
  have h : Tendsto (fun x : ℝ => ∑ d ∈ D, (d : ℝ)^a *
      (1 / x * ∑ i ∈ range ⌊x⌋₊, hit d Squarefree i)) atTop
      (𝓝 (∑ d ∈ D, (d : ℝ)^a * b d)) := by
    apply tendsto_finsetSum
    intro d _
    apply Tendsto.const_mul
    have ht := (tendsto_nat_floor_div_atTop (R := ℝ)).mul
      ((hb d).comp (tendsto_nat_floor_atTop (α := ℝ)))
    rw [one_mul] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hp : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx
    dsimp [mean]
    field_simp
  refine ⟨_, h.congr ?_⟩
  intro x
  trans ∑ d ∈ D, (d : ℝ)^a * (1 / x *
    ∑ n ∈ A x, if s (n+1) - s n = d then (1 : ℝ) else 0)
  · exact sum_congr rfl fun d hd => by rw [convertSum x d (mem_Icc.mp hd).1]
  simp_rw [mul_left_comm (_ ^ a) (1 / x)]
  rw [← mul_sum]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  have hl : s n < s (n+1) := Nat.nth_strictMono Nat.squarefree_infinite (Nat.lt_succ_self n)
  let g := s (n+1) - s n
  have hg : (g : ℝ) = (s (n+1) : ℝ) - s n := Nat.cast_sub hl.le
  have hm : g ∈ D ↔ (g : ℝ) ≤ K := by
    rw [show D = Icc 1 ⌊K⌋₊ from rfl, mem_Icc, Nat.le_floor_iff (by linarith : 0 ≤ K)]
    exact and_iff_right (by unfold g; omega)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq]
  change (if g ∈ D then (g : ℝ)^a else 0) = _
  rw [← hg]
  by_cases hle : (g : ℝ) ≤ K
  · rw [if_pos (hm.mpr hle), if_neg (not_lt.mpr hle)]
  · rw [if_neg (mt hm.mp hle), if_pos (lt_of_not_ge hle)]
