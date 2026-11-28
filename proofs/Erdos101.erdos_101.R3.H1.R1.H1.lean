import OMAReductions.R_Erdos101_erdos_101_R3_H1_R1
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Average

-- Step Erdos101.erdos_101.R3.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H1.R1
-- Credit: @MechaNuggan
-- H1 := ∀ s : ℕ, 0 < s → ∃ a N : ℕ, 0 < a ∧ ∀ S : Finset ℝ², N ≤ S.card →     NonCollinearFor 5 (S : Set ℝ²) →     (∀ A : Finset (AffineSubspace ℝ ℝ²),       (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →       12 * A.card ≤ S.card * (S.card - 1)) →     S.card ^ 2 ≤ s * (linesWithPointsFor 4 (S : Set ℝ²)).ncard →     ∃ T B : Finset ℝ², T ⊆ S ∧ B ⊆ T ∧ S.card ≤ 4 * s * T.card ∧       B.card ^ 2 ≤ 4096 * s ^ 3 * T.card ∧       T.card ^ 2 + a ≤ 4 * s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard ∧       ∀ p ∈ T, p ∈ B ∨ ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, ∃ w ∈ B,         x ≠ y ∧ z ≠ w ∧ line[ℝ,x,y] ≠ line[ℝ,z,w] ∧         p ∈ line[ℝ,x,y] ∧ p ∈ line[ℝ,z,w]

namespace OMA.Erdos101AnchorExtraction

open EuclideanGeometry MeasureTheory ProbabilityTheory
open scoped Classical

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

def kept (points : ι → Finset α) (V : Finset α) (E : Finset ι) : Finset ι :=
  E.filter (fun e => points e ⊆ V)

def incident (points : ι → Finset α) (x : α) (E : Finset ι) : Finset ι :=
  E.filter (fun e => x ∈ points e)

theorem prune (points : ι → Finset α) (k b : ℕ) (V : Finset α) (E : Finset ι)
    (hE : ∀ e ∈ E, points e ⊆ V) :
    ∃ U ⊆ V,
      (∀ x ∈ U, b ≤ k * (incident points x (kept points U E)).card) ∧
      k * E.card ≤ k * (kept points U E).card + b * (V.card - U.card) := by
  classical
  induction hn : V.card using Nat.strong_induction_on generalizing V E with
  | _ n ih =>
    subst n
    by_cases hall : ∀ x ∈ V, b ≤ k * (incident points x E).card
    · have hk : kept points V E = E := Finset.filter_eq_self.mpr hE
      exact ⟨V, fun _ h => h, by simpa only [hk] using hall, by simp [hk]⟩
    · push Not at hall
      obtain ⟨x, hxV, hxLow⟩ := hall
      let E' := E.filter (fun e => x ∉ points e)
      have hE' : ∀ e ∈ E', points e ⊆ V.erase x := by
        intro e he
        obtain ⟨heE, hex⟩ := Finset.mem_filter.mp he
        exact Finset.subset_erase.mpr ⟨hE e heE, hex⟩
      obtain ⟨U, hU, hD, hcost⟩ :=
        ih (V.erase x).card (Finset.card_erase_lt_of_mem hxV) (V.erase x) E' hE' rfl
      have hsub : U ⊆ V := hU.trans (Finset.erase_subset x V)
      have hk : kept points U E' = kept points U E := by
        ext e
        simp only [kept, E', Finset.mem_filter]
        constructor
        · rintro ⟨⟨heE, _⟩, heU⟩
          exact ⟨heE, heU⟩
        · rintro ⟨heE, heU⟩
          exact ⟨⟨heE, fun hex => Finset.notMem_erase x V (hU (heU hex))⟩, heU⟩
      have hsplit : (incident points x E).card + E'.card = E.card :=
        Finset.card_filter_add_card_filter_not (fun e => x ∈ points e)
      have hsubcard : U.card ≤ (V.erase x).card := Finset.card_le_card hU
      have hdel := Finset.card_erase_add_one hxV
      have hdiff : V.card - U.card = (V.erase x).card - U.card + 1 := by omega
      refine ⟨U, hsub, by simpa only [hk] using hD, ?_⟩
      rw [hk] at hcost
      rw [← hsplit, hdiff, mul_add, mul_add, mul_one]
      omega

theorem deletion_cost (points : ι → Finset α) (U T : Finset α) (E : Finset ι)
    (hE : ∀ e ∈ E, points e ⊆ U) (n : ℕ)
    (hdeg : ∀ x ∈ U, 2 * (incident points x E).card ≤ n) :
    2 * E.card ≤ 2 * (kept points T E).card + n * (U \ T).card := by
  classical
  let lost := (U \ T).biUnion (fun x => incident points x E)
  have hcover : E ⊆ kept points T E ∪ lost := by
    intro e he
    by_cases h : points e ⊆ T
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨he, h⟩))
    · change ¬ ∀ x ∈ points e, x ∈ T at h
      push Not at h
      obtain ⟨x, hx, hxT⟩ := h
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_sdiff.mpr ⟨hE e he hx, hxT⟩, Finset.mem_filter.mpr ⟨he, hx⟩⟩))
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hsum : lost.card ≤ ∑ x ∈ U \ T, (incident points x E).card :=
    Finset.card_biUnion_le
  have hbound : (∑ x ∈ U \ T, 2 * (incident points x E).card) ≤
      ∑ _x ∈ U \ T, n := by
    exact Finset.sum_le_sum fun x hx => hdeg x (Finset.mem_sdiff.mp hx).1
  have hconst : (∑ _x ∈ U \ T, n) = (U \ T).card * n :=
    Finset.sum_const_nat (fun _ _ => rfl)
  rw [← Finset.mul_sum, hconst, mul_comm (U \ T).card n] at hbound
  omega

theorem enough_retained (n s t b e f : ℕ) (hn : 2 ≤ n) (ht : t ≤ n)
    (hcore : n ^ 2 ≤ 2 * s * e) (hremove : 2 * e ≤ 2 * f + n * b)
    (hbad : 4 * s * b ≤ n) (hdegree : 2 * f ≤ n * t) :
    n ≤ 4 * s * t ∧ t ^ 2 + 1 ≤ 4 * s * f := by
  have h1 := Nat.mul_le_mul_left (4 * s) hremove
  have h2 := Nat.mul_le_mul_left n hbad
  have h3 := Nat.mul_le_mul_left 4 hcore
  have hdense : 3 * n ^ 2 ≤ 8 * s * f := by nlinarith
  have hinc := Nat.mul_le_mul_left (4 * s) hdegree
  have htot : n * n ≤ n * (4 * s * t) := by nlinarith
  have ht2 := Nat.pow_le_pow_left ht 2
  have hsq : 4 ≤ n ^ 2 := by nlinarith
  exact ⟨Nat.le_of_mul_le_mul_left htot (by omega), by nlinarith⟩

/-- A finite sampling lemma for separate pairs at each vertex. -/
theorem sample_pairs (s n : ℕ) (hs : 0 < s) (hn : 64 * s ^ 2 ≤ n)
    (U : Finset α) (hUn : U.card ≤ n)
    (pairs : α → Finset (Finset α))
    (hpair : ∀ x ∈ U, ∀ p ∈ pairs x, p ⊆ U ∧ p.card = 2)
    (hdisj : ∀ x ∈ U, ((pairs x : Set (Finset α))).PairwiseDisjoint id)
    (hmany : ∀ x ∈ U, n ≤ 2 * s * (pairs x).card) :
    ∃ B ⊆ U, B.card ^ 2 ≤ 256 * s ^ 2 * n ∧
      4 * s * (U.filter (fun x => ((pairs x).filter (fun p => p ⊆ B)).card < 2)).card ≤ n := by
  classical
  let r : ℝ := Real.sqrt n
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (by positivity : 0 < 64 * s ^ 2) hn)
  have hrpos : 0 < r := Real.sqrt_pos.2 hnpos
  have hr2 : r ^ 2 = n := Real.sq_sqrt hnpos.le
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  let p : ℝ := 8 * s / r
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hsizeR : 64 * (s : ℝ) ^ 2 ≤ n := by exact_mod_cast hn
  have hp1 : p ≤ 1 := by
    apply (div_le_iff₀ hrpos).2
    have hle : 8 * (s : ℝ) ≤ r := by
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 8 * (s : ℝ) + r by positivity)]
    simpa using hle
  let θ : Set.Icc (0 : ℝ) 1 := ⟨p, hp0, hp1⟩
  let ν := bernoulliMeasure true false θ
  let Ω := (↥U → Bool)
  let μ : Measure Ω := Measure.pi (fun _ : ↥U => ν)
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have lpf (f : Ω → ℝ) (q : ENNReal) : MemLp f q μ := by
    refine MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable
      (∑ ω : Ω, ‖f ω‖) ?_
    exact Filter.Eventually.of_forall fun ω =>
      Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (Finset.mem_univ ω)
  have int (f : Ω → ℝ) : Integrable f μ := memLp_one_iff_integrable.mp (lpf f 1)
  let c (b : Bool) : ℝ := if b = true then 1 else 0
  let X (v : ↥U) (ω : Ω) : ℝ := c (ω v)
  have hX : iIndepFun X μ := iIndepFun_pi (fun _ => (measurable_of_finite c).aemeasurable)
  have hXmean (v : ↥U) : (∫ ω, X v ω ∂μ) = p := by
    have hev := measurePreserving_eval (μ := fun _ : ↥U => ν) v
    change (∫ ω, c (ω v) ∂μ) = p
    rw [← integral_map hev.aemeasurable (measurable_of_finite c).aestronglyMeasurable, hev.map_eq]
    change (∫ b, c b ∂bernoulliMeasure true false θ) = p
    rw [integral_bernoulliMeasure]
    simp [c, θ]
  let B (ω : Ω) : Finset α :=
    (Finset.univ.filter (fun v : ↥U => ω v = true)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hB (ω : Ω) (v : ↥U) : v.val ∈ B ω ↔ ω v = true := by
    constructor
    · intro hv
      obtain ⟨u, hu, he⟩ := Finset.mem_map.mp hv
      have h := Subtype.ext he
      subst u
      exact (Finset.mem_filter.mp hu).2
    · intro hv
      exact Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩
  have hBU (ω : Ω) : B ω ⊆ U := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
    exact u.prop
  have hBmean : (∫ ω, ((B ω).card : ℝ) ∂μ) = U.card * p := by
    have heq (ω : Ω) : ((B ω).card : ℝ) = ∑ v : ↥U, X v ω := by
      simp [B, X, c]
    simp_rw [heq, integral_finsetSum _ (fun v _ => int (X v)), hXmean,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
  let block (P : Finset α) : Finset ↥U := P.subtype (fun v => v ∈ U)
  have hblock (P : Finset α) (hPU : P ⊆ U) : (block P).card = P.card := by
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr hPU]
  let Y (P : Finset α) (ω : Ω) : ℝ := ∏ v : block P, X (v : ↥U) ω
  have hYform (P : Finset α) (hPU : P ⊆ U) (ω : Ω) :
      Y P ω = if P ⊆ B ω then 1 else 0 := by
    have heq : (∀ v ∈ block P, ω v = true) ↔ P ⊆ B ω := by
      constructor
      · intro h v hv
        exact (hB ω ⟨v, hPU hv⟩).mpr (h _ (Finset.mem_subtype.mpr hv))
      · intro h v hv
        exact (hB ω v).mp (h (Finset.mem_subtype.mp hv))
    change (∏ v : block P, X (v : ↥U) ω) = _
    rw [Finset.prod_coe_sort (s := block P) (f := fun v => X v ω)]
    simp only [X, c, Finset.prod_ite_zero, Finset.prod_const_one, heq]
  have hYmean (P : Finset α) (hpU : P ⊆ U) (hp2 : P.card = 2) :
      (∫ ω, Y P ω ∂μ) = p ^ 2 := by
    have hh := (hX.restrict (block P)).integral_fun_prod_eq_prod_integral
      (fun v => (measurable_of_finite (X v.val)).aestronglyMeasurable)
    simpa only [Y, Finset.restrict, hXmean, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, hblock P hpU, hp2] using hh
  have hYind {P Q : Finset α} (hPQ : Disjoint P Q) : IndepFun (Y P) (Y Q) μ := by
    have hdis : Disjoint (block P) (block Q) := by
      rw [Finset.disjoint_left] at hPQ ⊢
      exact fun v hvP hvQ => hPQ (Finset.mem_subtype.mp hvP) (Finset.mem_subtype.mp hvQ)
    have hh := iIndepFun.indepFun_finset (block P) (block Q) hdis hX
      (fun v => measurable_of_finite (X v))
    have m (T : Finset ↥U) : Measurable (fun z : (↥T → ℝ) => ∏ i, z i) := by fun_prop
    exact hh.comp (m (block P)) (m (block Q))
  let hits (x : α) (ω : Ω) : ℕ := ((pairs x).filter (fun P => P ⊆ B ω)).card
  let L (x : α) (ω : Ω) : ℝ := hits x ω
  let bad (x : α) (ω : Ω) : ℝ := if hits x ω < 2 then 1 else 0
  have hbadMean (x : α) (hx : x ∈ U) :
      (∫ ω, bad x ω ∂μ) ≤ 1 / (16 * (s : ℝ)) := by
    let m : ℝ := (pairs x).card * p ^ 2
    have hfun : L x = ∑ P ∈ pairs x, Y P := by
      funext ω
      simp only [Finset.sum_apply]
      calc
        _ = ∑ P ∈ pairs x, (if P ⊆ B ω then (1 : ℝ) else 0) := by
          simp [L, hits]
        _ = _ := Finset.sum_congr rfl fun P hP => (hYform P (hpair x hx P hP).1 ω).symm
    have hm : (∫ ω, L x ω ∂μ) = m := by
      rw [hfun]
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ (fun P _ => int (Y P))]
      calc
        _ = ∑ _P ∈ pairs x, p ^ 2 :=
          Finset.sum_congr rfl fun P h => hYmean P (hpair x hx P h).1 (hpair x hx P h).2
        _ = m := by simp [m, nsmul_eq_mul]
    have hvar : variance (L x) μ ≤ m := by
      rw [hfun, IndepFun.variance_sum (fun P _ => lpf (Y P) 2)]
      · calc
          _ ≤ ∑ _P ∈ pairs x, p ^ 2 := by
            apply Finset.sum_le_sum
            intro P hP
            have heq : Y P ^ 2 = Y P := by
              funext ω
              change Y P ω ^ 2 = Y P ω
              rw [hYform P (hpair x hx P hP).1]
              split <;> norm_num
            have hle := variance_le_expectation_sq (μ := μ) (measurable_of_finite (Y P)).aestronglyMeasurable
            rwa [heq, hYmean P (hpair x hx P hP).1 (hpair x hx P hP).2] at hle
          _ = m := by simp [m, nsmul_eq_mul]
      · exact fun P hP Q hQ hne => hYind (hdisj x hx hP hQ hne)
    have hpSq : p ^ 2 = 64 * (s : ℝ) ^ 2 / n := by
      dsimp [p]
      rw [div_pow, hr2]
      ring
    have hd := hmany x hx
    have hdR : (n : ℝ) ≤ 2 * (s : ℝ) * (pairs x).card := by exact_mod_cast hd
    have hmlo : 32 * (s : ℝ) ≤ m := by
      dsimp [m]
      rw [hpSq, ← mul_div_assoc, le_div_iff₀ hnpos]
      nlinarith [mul_le_mul_of_nonneg_left hdR (show 0 ≤ 32 * (s : ℝ) by positivity)]
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hm1 : 1 < m := by linarith
    have hineq : 16 * (s : ℝ) * m ≤ (m - 1) ^ 2 := by
      have hpos : 0 ≤ m := by linarith
      have hfirst := mul_le_mul_of_nonneg_right (show 16 * (s : ℝ) ≤ m / 2 by linarith) hpos
      have hsecond := sq_nonneg (m - 4)
      nlinarith
    have hpos : 0 < (m - 1) ^ 2 := by positivity
    have hpoint (ω : Ω) : bad x ω ≤ (L x ω - m) ^ 2 / (m - 1) ^ 2 := by
      by_cases hl : hits x ω < 2
      · have h1 : L x ω ≤ 1 := by
          change (hits x ω : ℝ) ≤ 1
          exact_mod_cast (show hits x ω ≤ 1 by omega)
        rw [show bad x ω = 1 from if_pos hl, le_div_iff₀ hpos, one_mul]
        nlinarith [mul_nonneg (show 0 ≤ 1 - L x ω by linarith)
          (show 0 ≤ 2 * m - 1 - L x ω by linarith)]
      · rw [show bad x ω = 0 from if_neg hl]
        positivity
    calc
      _ ≤ ∫ ω, (L x ω - m) ^ 2 / (m - 1) ^ 2 ∂μ := integral_mono (int _) (int _) hpoint
      _ = variance (L x) μ / (m - 1) ^ 2 := by
        rw [integral_div, variance_eq_integral (measurable_of_finite (L x)).aemeasurable, hm]
      _ ≤ m / (m - 1) ^ 2 := div_le_div_of_nonneg_right hvar hpos.le
      _ ≤ _ := (div_le_div_iff₀ hpos (by positivity)).2 (by simpa [mul_comm] using hineq)
  let D (ω : Ω) : ℝ := (U.filter (fun x => hits x ω < 2)).card
  have hDmean : (∫ ω, D ω ∂μ) ≤ (n : ℝ) / (16 * s) := by
    have heq (ω : Ω) : D ω = ∑ x ∈ U, bad x ω := by simp [D, bad]
    simp_rw [heq]
    rw [integral_finsetSum _ (fun x _ => int (bad x))]
    calc
      _ ≤ ∑ _x ∈ U, 1 / (16 * (s : ℝ)) := Finset.sum_le_sum fun x hx => hbadMean x hx
      _ = (U.card : ℝ) / (16 * s) := by simp [nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hUn) (by positivity)
  let A (ω : Ω) : ℝ := (B ω).card
  let F (ω : Ω) : ℝ := A ω / (16 * s * r) + (4 * s) * D ω / n
  have hF : (∫ ω, F ω ∂μ) ≤ 3 / 4 := by
    dsimp only [F]
    rw [integral_add (int _) (int _), integral_div, integral_div, integral_const_mul]
    change (∫ ω, ((B ω).card : ℝ) ∂μ) / (16 * s * r) +
      (4 * s) * (∫ ω, D ω ∂μ) / n ≤ 3 / 4
    rw [hBmean]
    have hb : ((U.card : ℝ) * p) / (16 * s * r) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity)).2
      dsimp [p]
      have hform : (U.card : ℝ) * (8 * (s : ℝ) / r) = ((U.card : ℝ) * (8 * s)) / r := by
        ring
      rw [hform]
      apply (div_le_iff₀ hrpos).2
      have hU : (U.card : ℝ) ≤ n := by exact_mod_cast hUn
      calc
        _ ≤ (n : ℝ) * (8 * s) := mul_le_mul_of_nonneg_right hU (by positivity)
        _ = _ := by rw [← hr2]; ring
    have hd : (4 * (s : ℝ)) * (∫ ω, D ω ∂μ) / n ≤ 1 / 4 := by
      apply (div_le_iff₀ hnpos).2
      have hi := (le_div_iff₀ (show 0 < 16 * (s : ℝ) by positivity)).1 hDmean
      nlinarith
    linarith
  obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero (measure_le_integral_pos (int F)).ne'
  have hz : F ω ≤ 3 / 4 := hω.trans hF
  have hA : A ω ≤ 16 * (s : ℝ) * r := by
    have hp : 0 ≤ (4 * (s : ℝ)) * D ω / n := by dsimp [D]; positivity
    have hv : A ω / (16 * s * r) ≤ 1 := by dsimp only [F] at hz; linarith
    simpa using (div_le_iff₀ (by positivity : 0 < 16 * (s : ℝ) * r)).1 hv
  have hD : 4 * (s : ℝ) * D ω ≤ n := by
    have hp : 0 ≤ A ω / (16 * s * r) := by dsimp [A]; positivity
    have hv : 4 * (s : ℝ) * D ω / n ≤ 1 := by dsimp only [F] at hz; linarith
    simpa using (div_le_iff₀ hnpos).1 hv
  have hsq : A ω ^ 2 ≤ 256 * (s : ℝ) ^ 2 * n := by
    calc
      _ ≤ (16 * (s : ℝ) * r) ^ 2 :=
        pow_le_pow_left₀ (show 0 ≤ A ω by dsimp [A]; positivity) hA 2
      _ = _ := by rw [mul_pow, hr2]; ring
  dsimp only [A] at hsq
  dsimp only [D, hits] at hD
  exact ⟨B ω, hBU ω, by exact_mod_cast hsq, by exact_mod_cast hD⟩

theorem degree_bound (points : ι → Finset α) (V : Finset α) (E : Finset ι)
    (hE : ∀ L ∈ E, points L ⊆ V ∧ (points L).card = 4)
    (hsep : ∀ L ∈ E, ∀ M ∈ E, L ≠ M → ∀ x : α,
      x ∈ points L → x ∈ points M → Disjoint ((points L).erase x) ((points M).erase x))
    (x : α) : 2 * (incident points x E).card ≤ V.card := by
  let F := incident points x E
  let Z := F.biUnion (fun i => (points i).erase x)
  have hsub : Z ⊆ V := by
    intro y hy
    obtain ⟨L, hLF, hyL⟩ := Finset.mem_biUnion.mp hy
    exact (hE L (Finset.mem_filter.mp hLF).1).1 (Finset.mem_of_mem_erase hyL)
  have hpair : (F : Set ι).PairwiseDisjoint (fun L => (points L).erase x) := by
    intro L hL M hM hne
    obtain ⟨hLE, hxL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hME, hxM⟩ := Finset.mem_filter.mp hM
    exact hsep L hLE M hME hne x hxL hxM
  have hcount : Z.card = F.card * 3 := by
    rw [Finset.card_biUnion hpair]
    apply Finset.sum_const_nat
    intro L hL
    obtain ⟨hLE, hxL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem hxL, (hE L hLE).2]
  have hc := Finset.card_le_card hsub
  change Z.card ≤ V.card at hc
  rw [hcount] at hc
  change 2 * F.card ≤ V.card
  omega

theorem finite_rich (V : Finset ℝ²) : (linesWithPointsFor 4 (V : Set ℝ²)).Finite := by
  classical
  let f (p : ℝ² × ℝ²) := line[ℝ,p.1,p.2]
  refine ((V.product V).finite_toSet.image f).subset ?_
  rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
  exact ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

theorem line_from_two {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    {x y : ℝ²} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    line[ℝ,x,y] = L := by
  obtain ⟨⟨u, _, v, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy

theorem extract_anchors : OMA.R_Erdos101_erdos_101_R3_H1_R1.H1 := by
  classical
  intro s hs
  refine ⟨1, 64 * s ^ 2, by decide, ?_⟩
  intro S hn _ _ hdense
  let n := S.card
  have hn2 : 2 ≤ n := by
    have hi : 1 ≤ s ^ 2 := by simpa using Nat.pow_le_pow_left hs 2
    exact (by decide : 2 ≤ 64 * 1).trans ((Nat.mul_le_mul_left 64 hi).trans hn)
  let E := (finite_rich S).toFinset
  let points (L : AffineSubspace ℝ ℝ²) := S.filter (fun x => x ∈ L)
  have hrich {L : AffineSubspace ℝ ℝ²} (hL : L ∈ E) :
      L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Set.Finite.mem_toFinset _).mp hL
  have hE : ∀ L ∈ E, points L ⊆ S ∧ (points L).card = 4 := by
    intro L hL
    refine ⟨Finset.filter_subset _ _, ?_⟩
    rw [← Set.ncard_coe_finset]
    have heq : ((points L : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
      ext x
      simp [points, and_comm]
    rw [heq]
    exact (hrich hL).2
  have hsep : ∀ L ∈ E, ∀ M ∈ E, L ≠ M → ∀ x : ℝ²,
      x ∈ points L → x ∈ points M → Disjoint ((points L).erase x) ((points M).erase x) := by
    intro L hL M hM hne x hxL hxM
    rw [Finset.disjoint_left]
    intro y hyL hyM
    obtain ⟨hyx, hyL⟩ := Finset.mem_erase.mp hyL
    have h1 := line_from_two (hrich hL) (Finset.mem_filter.mp hxL).2
      (Finset.mem_filter.mp hyL).2 hyx.symm
    have h2 := line_from_two (hrich hM) (Finset.mem_filter.mp hxM).2
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyM)).2 hyx.symm
    exact hne (h1.symm.trans h2)
  have hlarge : n ^ 2 ≤ s * E.card := by
    dsimp only [E]
    rw [← Set.ncard_eq_toFinset_card _ (finite_rich S)]
    exact hdense
  obtain ⟨U, hUS, hmin, hcost⟩ := prune points (2 * s) n S E (fun L hL => (hE L hL).1)
  let F := kept points U E
  have hF : ∀ L ∈ F, points L ⊆ U ∧ (points L).card = 4 := by
    intro L hL
    exact ⟨(Finset.mem_filter.mp hL).2, (hE L (Finset.mem_filter.mp hL).1).2⟩
  have hUn : U.card ≤ n := Finset.card_le_card hUS
  have hcore : n ^ 2 ≤ 2 * s * F.card := by
    have ha := Nat.mul_le_mul_left 2 hlarge
    have hb := Nat.mul_le_mul_left n (show n - U.card ≤ n by omega)
    change 2 * s * E.card ≤ 2 * s * F.card + n * (n - U.card) at hcost
    nlinarith
  let I (x : ℝ²) := incident points x F
  have hpairEx (x : ℝ²) (L : AffineSubspace ℝ ℝ²) :
      ∃ P : Finset ℝ², L ∈ I x → P ⊆ (points L).erase x ∧ P.card = 2 := by
    by_cases h : L ∈ I x
    · obtain ⟨hL, hx⟩ := Finset.mem_filter.mp h
      have hc : 2 ≤ ((points L).erase x).card := by
        rw [Finset.card_erase_of_mem hx, (hF L hL).2]
        decide
      obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq hc
      exact ⟨P, fun _ => ⟨hP, hPc⟩⟩
    · exact ⟨∅, fun hh => (h hh).elim⟩
  choose pair hpair using hpairEx
  let pairs (x : ℝ²) := (I x).image (pair x)
  have hpairDisj (x : ℝ²) (L M : AffineSubspace ℝ ℝ²)
      (hL : L ∈ I x) (hM : M ∈ I x) (hne : L ≠ M) :
      Disjoint (pair x L) (pair x M) := by
    obtain ⟨hLF, hxL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMF, hxM⟩ := Finset.mem_filter.mp hM
    have hdisjoint := hsep L (Finset.mem_filter.mp hLF).1 M (Finset.mem_filter.mp hMF).1 hne x hxL hxM
    exact Disjoint.mono (hpair x L hL).1 (hpair x M hM).1 hdisjoint
  have hpairCard (x : ℝ²) : (pairs x).card = (I x).card := by
    apply Finset.card_image_of_injOn
    intro L hL M hM he
    by_contra hne
    have hd := hpairDisj x L M hL hM hne
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (pair x L).card by rw [(hpair x L hL).2]; decide)
    exact (Finset.disjoint_left.mp hd) hy (he ▸ hy)
  have hpu : ∀ x ∈ U, ∀ P ∈ pairs x, P ⊆ U ∧ P.card = 2 := by
    intro x _ P hP
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hP
    exact ⟨(hpair x L hL).1.trans ((Finset.erase_subset _ _).trans (hF L (Finset.mem_filter.mp hL).1).1),
      (hpair x L hL).2⟩
  have hpd : ∀ x ∈ U, ((pairs x : Set (Finset ℝ²))).PairwiseDisjoint id := by
    intro x _ P hP Q hQ hne
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hQ
    exact hpairDisj x L M hL hM (fun he => hne (congrArg (pair x) he))
  obtain ⟨B, hBU, hBcard, hbad⟩ := sample_pairs s n hs hn U hUn pairs hpu hpd (by
    intro x hx
    rw [hpairCard]
    exact hmin x hx)
  let good := U.filter (fun x => 2 ≤ ((pairs x).filter (fun P => P ⊆ B)).card)
  let T := B ∪ good
  have hTU : T ⊆ U := Finset.union_subset hBU (Finset.filter_subset _ _)
  have hTS : T ⊆ S := hTU.trans hUS
  have hBT : B ⊆ T := Finset.subset_union_left
  let G := kept points T F
  have hG : ∀ L ∈ G, points L ⊆ T ∧ (points L).card = 4 := by
    intro L hL
    obtain ⟨hLF, hLT⟩ := Finset.mem_filter.mp hL
    exact ⟨hLT, (hF L hLF).2⟩
  have hGFE : G ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hdegree (J : Finset (AffineSubspace ℝ ℝ²)) (hJ : J ⊆ E) (x : ℝ²) :
      2 * (incident points x J).card ≤ n :=
    degree_bound points S J (fun L hL => hE L (hJ hL))
      (fun L hL M hM => hsep L (hJ hL) M (hJ hM)) x
  have hremove : 2 * F.card ≤ 2 * G.card + n * (U \ T).card :=
    deletion_cost points U T F (fun L hL => (hF L hL).1) n
      (fun x _ => hdegree F (Finset.filter_subset _ _) x)
  have hbad' : 4 * s * (U \ T).card ≤ n := by
    have hsub : U \ T ⊆ U.filter (fun x => ((pairs x).filter (fun P => P ⊆ B)).card < 2) := by
      intro x hx
      obtain ⟨hxU, hxT⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_filter.mpr ⟨hxU, lt_of_not_ge ?_⟩
      intro hh
      exact hxT (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hxU, hh⟩)))
    exact (Nat.mul_le_mul_left (4 * s) (Finset.card_le_card hsub)).trans hbad
  have hinc : 2 * G.card ≤ n * T.card := by
    have hsub : G ⊆ T.biUnion (fun x => incident points x G) := by
      intro L hL
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (points L).card by rw [(hG L hL).2]; decide)
      exact Finset.mem_biUnion.mpr ⟨x, (hG L hL).1 hx, Finset.mem_filter.mpr ⟨hL, hx⟩⟩
    have hC := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hD : (∑ x ∈ T, 2 * (incident points x G).card) ≤ ∑ _x ∈ T, n :=
      Finset.sum_le_sum fun x _ => hdegree G hGFE x
    have hconst : (∑ _x ∈ T, n) = T.card * n := Finset.sum_const_nat (fun _ _ => rfl)
    rw [← Finset.mul_sum, hconst, mul_comm T.card n] at hD
    omega
  obtain ⟨hTsize, hTdense⟩ :=
    enough_retained n s T.card (U \ T).card F.card G.card hn2 (Finset.card_le_card hTS)
      hcore hremove hbad' hinc
  have hGcount : G.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (finite_rich T)
    intro L hL
    have hfS := hrich (hGFE hL)
    obtain ⟨K, hK, hsize⟩ := Finset.exists_subset_card_eq
      (show 2 ≤ (points L).card by rw [(hG L hL).2]; decide)
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hsize
    have hx : x ∈ points L := hK (by simp)
    have hy : y ∈ points L := hK (by simp)
    have heq := line_from_two hfS (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
    refine ⟨⟨x, (hG L hL).1 hx, y, (hG L hL).1 hy, hxy, heq⟩, ?_⟩
    have he : (L : Set ℝ²) ∩ (T : Set ℝ²) = (points L : Set ℝ²) := by
      ext x
      constructor
      · exact fun h => Finset.mem_filter.mpr ⟨hTS h.2, h.1⟩
      · exact fun h => ⟨(Finset.mem_filter.mp h).2, (hG L hL).1 h⟩
    rw [he, Set.ncard_coe_finset]
    exact (hG L hL).2
  refine ⟨T, B, hTS, hBT, hTsize, ?_, hTdense.trans (Nat.mul_le_mul_left (4 * s) hGcount), ?_⟩
  · exact hBcard.trans (by
      have h := Nat.mul_le_mul_left (256 * s ^ 2) hTsize
      nlinarith)
  · intro x hxT
    rcases Finset.mem_union.mp hxT with h | hg
    · exact Or.inl h
    · right
      have hg' := (Finset.mem_filter.mp hg).2
      obtain ⟨P, hP, Q, hQ, hne⟩ := Finset.one_lt_card.mp (show 1 < _ from hg')
      obtain ⟨hP, hPB⟩ := Finset.mem_filter.mp hP
      obtain ⟨hQ, hQB⟩ := Finset.mem_filter.mp hQ
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hQ
      have hrepr (J : AffineSubspace ℝ ℝ²) (hJ : J ∈ I x) (hJB : pair x J ⊆ B) :
          ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ line[ℝ,p,q] = J ∧ x ∈ J := by
        obtain ⟨p, q, hpq, heq⟩ := Finset.card_eq_two.mp (hpair x J hJ).2
        obtain ⟨hJF, hxJ⟩ := Finset.mem_filter.mp hJ
        have hp : p ∈ pair x J := by simp [heq]
        have hq : q ∈ pair x J := by simp [heq]
        have hp' := Finset.mem_of_mem_erase ((hpair x J hJ).1 hp)
        have hq' := Finset.mem_of_mem_erase ((hpair x J hJ).1 hq)
        exact ⟨p, hJB hp, q, hJB hq, hpq, line_from_two (hrich (Finset.mem_filter.mp hJF).1)
          (Finset.mem_filter.mp hp').2 (Finset.mem_filter.mp hq').2 hpq, (Finset.mem_filter.mp hxJ).2⟩
      obtain ⟨p, hp, q, hq, hpq, hLp, hxL⟩ := hrepr L hL hPB
      obtain ⟨u, hu, v, hv, huv, hMu, hxM⟩ := hrepr M hM hQB
      exact ⟨p, hp, q, hq, u, hu, v, hv, hpq, huv, by
        rw [hLp, hMu]
        exact fun he => hne (congrArg (pair x) he), by simpa only [hLp] using hxL,
        by simpa only [hMu] using hxM⟩

end OMA.Erdos101AnchorExtraction


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H1_R1.H1 :=
  OMA.Erdos101AnchorExtraction.extract_anchors
