import OMAStatements.S_mo_13562

namespace OMA.S_mo_13562
open Finset MvPolynomial Filter
open scoped Topology
noncomputable section
variable {m k : ℕ} {a : Fin m → Fin m → ℂ} {c U : ℝ}

private def box (m L : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun _ => range L)

private lemma memBox {n : Fin m → ℕ} {L : ℕ} :
    n ∈ box m L ↔ ∀ i, n i < L := by
  simp [box, Fintype.mem_piFinset]

private lemma firstBox (hm : 0 < m) : box m (side 0) = ∅ := by
  ext n
  simp only [memBox, side, notMem_empty, iff_false]
  exact fun h => Nat.not_lt_zero _ (h ⟨0,hm⟩)

private lemma nested (m : ℕ) : Monotone (fun h => box m (side h)) := by
  apply monotone_nat_of_le_succ
  intro h n hn
  refine memBox.mpr fun i => (memBox.mp hn i).trans_le ?_
  cases h with
  | zero => exact Nat.zero_le _
  | succ h => simp only [side]; exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma exhaust (m : ℕ) : Tendsto (fun h => box m (side h)) atTop atTop := by
  apply (nested m).tendsto_atTop_finset
  intro n
  refine ⟨univ.sup n + 1, memBox.mpr fun i => ?_⟩
  rw [side]
  exact lt_trans (Nat.lt_succ_of_le (le_sup (f := n) (mem_univ i))) Nat.lt_two_pow_self

private def coords (n : Fin m → ℕ) (i : Fin m) : ℂ := n i + 1


private lemma doubleMoments (L e : ℕ) : powerSum (L+L) e = powerSum L e +
    ∑ i ∈ range (e+1), powerSum L i * (L : ℂ) ^ (e-i) * (e.choose i : ℂ) := by
  unfold powerSum
  rw [sum_range_add]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm (s := range (e+1))]
  refine sum_congr rfl fun j _ => ?_
  rw [show ((↑(L+j : ℕ) : ℂ) + 1) = (j + 1 : ℂ) + L by push_cast; ring]
  exact add_pow _ _ _

private lemma moments (P : MvPolynomial (Fin m) ℂ) (L : ℕ) :
    momentSum P L = ∑ n ∈ box m L, eval (coords n) P := by
  simp_rw [MvPolynomial.eval_eq]
  rw [sum_comm, momentSum]
  unfold powerSum
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum]
  congr 1
  rw [← sum_prod_piFinset (range L) (fun i j => (j + 1 : ℂ) ^ e i)]
  refine sum_congr rfl fun n _ => ?_
  exact (Finsupp.prod_fintype e (fun i p => coords n i ^ p) (fun _ => pow_zero _)).symm

private lemma formBounds (hm : 0 < m) (hc : 0 < c) (hl : ∀ i j, c ≤ (a i j).re)
    (hu : ∀ i, ∑ j, ‖a i j‖ ≤ U) (h : ℕ) (n : Fin m → ℕ)
    (hn : n ∈ box m (side (h+1)) \ box m (side h)) (i : Fin m) :
    c * 2 ^ h ≤ ‖form (a i) n‖ ∧ ‖form (a i) n‖ ≤ U * (2 * 2 ^ h) := by
  obtain ⟨hin, hout⟩ := mem_sdiff.mp hn
  have hex : ∃ j, 2 ^ h ≤ n j + 1 := by
    cases h with
    | zero => exact ⟨⟨0, hm⟩, by simp⟩
    | succ h =>
      rw [memBox, side] at hout
      push Not at hout
      obtain ⟨j,hj⟩ := hout
      exact ⟨j, hj.trans (Nat.le_succ _)⟩
  obtain ⟨j,hj⟩ := hex
  constructor
  · refine le_trans ?_ (Complex.re_le_norm _)
    rw [form, Complex.re_sum]
    simp only [Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
      Complex.add_im, Complex.natCast_im, Complex.one_im, zero_add, mul_zero, sub_zero]
    refine le_trans ?_ (single_le_sum (f := fun l => (a i l).re * ((n l : ℝ)+1))
      (fun l _ => mul_nonneg (hc.le.trans (hl i l)) (by positivity)) (mem_univ j))
    exact mul_le_mul (hl i j) (by exact_mod_cast hj) (by positivity) (hc.le.trans (hl i j))
  · refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hu i) (by positivity : (0:ℝ) ≤ 2*2^h))
    rw [sum_mul]
    refine sum_le_sum fun l _ => ?_
    have hb : n l + 1 ≤ 2 * 2 ^ h := by
      have hh := memBox.mp hin l
      rwa [side, pow_succ, mul_comm] at hh
    rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (norm_nonneg _)

private lemma evalRecip (a : Fin m → ℂ) (n : Fin m → ℕ) (R : ℝ) (N : ℕ)
    (ha : form a n ≠ 0) :
    eval (coords n) (reciprocal a R N) = (form a n)⁻¹ *
      ↑(1 - (1 - (‖form a n‖ / R) ^ 2) ^ N : ℝ) := by
  have p : eval (coords n) (linear a) = form a n := by simp [linear, form, coords]
  have q : eval (coords n) (linear (fun j => (starRingEnd ℂ) (a j))) =
      (starRingEnd ℂ) (form a n) := by simp [linear, form, coords]
  simp only [reciprocal, map_mul, map_sum, map_sub, map_pow, map_one, eval_C, p, q]
  rw [← mul_right_inj' ha, ← mul_assoc, ← mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  push_cast
  rw [div_pow, div_eq_mul_inv, mul_comm]
  convert geom_sum_mul_neg (1 - (↑‖form a n‖ : ℂ) ^ 2 * ((↑R : ℂ) ^ 2)⁻¹) N using 1
  rw [sub_sub_cancel]

private lemma ratioFacts (hc : 0 < c) (hU : c ≤ U) :
    0 ≤ ratio c U ∧ ratio c U < 1 := by
  have hu : 0 < U := hc.trans_le hU
  have hl : 0 < c / (2 * U) := by positivity
  have he : c / (2 * U) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact ⟨sub_nonneg.mpr (pow_le_one₀ hl.le he), sub_lt_self _ (by positivity)⟩

private lemma productError {q : ℝ} (ht : q ≤ 1)
    (e : Fin m → ℝ) (he : ∀ i, 0 ≤ e i ∧ e i ≤ q) :
    0 ≤ 1 - ∏ i, (1 - e i) ^ k ∧
    1 - ∏ i, (1 - e i) ^ k ≤ (↑(k*m) : ℝ) * q := by
  have hs (i : Fin m) : 0 ≤ 1 - e i := sub_nonneg.mpr ((he i).2.trans ht)
  constructor
  · exact sub_nonneg.mpr (prod_le_one (fun i _ => pow_nonneg (hs i) _)
      (fun i _ => pow_le_one₀ (hs i) (sub_le_self _ (he i).1)))
  · have h := prod_le_prod (s := univ) (f := fun _ : Fin m => (1 - q)^k)
        (g := fun i => (1 - e i)^k) (fun _ _ => pow_nonneg (sub_nonneg.mpr ht) k)
        (fun i _ => pow_le_pow_left₀ (sub_nonneg.mpr ht) (sub_le_sub_left (he i).2 1) _)
    rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul] at h
    have hb := one_add_mul_le_pow (show -2 ≤ -q by linarith) (k*m)
    rw [← sub_eq_add_neg] at hb
    linarith

private lemma perTerm (hm : 0 < m) (hc : 0 < c) (hU : c ≤ U)
    (hl : ∀ i j, c ≤ (a i j).re) (hu : ∀ i, ∑ j, ‖a i j‖ ≤ U)
    (k N h : ℕ) (n : Fin m → ℕ) (hn : n ∈ box m (side (h+1)) \ box m (side h)) :
    ‖summand a k n - eval (coords n) (shellPoly a k U N h)‖ ≤
      ‖summand a k n‖ * ((↑(k*m) : ℝ) * ratio c U ^ N) := by
  have hU0 := hc.trans_le hU
  let R := U * (2 * (2:ℝ)^h)
  have hp : 0 < R := by unfold R; positivity
  let e (i : Fin m) := (1 - (‖form (a i) n‖ / R) ^ 2) ^ N
  have hrow := formBounds hm hc hl hu h n hn
  have hne (i) : form (a i) n ≠ 0 :=
    norm_pos_iff.mp ((by positivity : (0 : ℝ) < c * 2^h).trans_le (hrow i).1)
  have he (i) : 0 ≤ e i ∧ e i ≤ ratio c U ^ N := by
    have hi : c / (2 * U) ≤ ‖form (a i) n‖ / R := by
      refine le_trans ?_ (div_le_div_of_nonneg_right (hrow i).1 hp.le)
      unfold R
      exact le_of_eq (by field_simp)
    have hj : ‖form (a i) n‖ / R ≤ 1 := (div_le_one hp).mpr (hrow i).2
    have h0 : 0 ≤ 1 - (‖form (a i) n‖ / R) ^ 2 :=
      sub_nonneg.mpr (pow_le_one₀ (by positivity) hj)
    exact ⟨pow_nonneg h0 _, pow_le_pow_left₀ h0
      (sub_le_sub_left (pow_le_pow_left₀ (by positivity) hi 2) 1) _⟩
  obtain ⟨h0,h1⟩ := ratioFacts hc hU
  have herr := productError (k := k) (pow_le_one₀ h0 h1.le) e he
  have ha : eval (coords n) (shellPoly a k U N h) =
      summand a k n * ↑(∏ i, (1 - e i) ^ k) := by
    rw [shellPoly, map_prod, summand, Complex.ofReal_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [map_pow, evalRecip _ _ _ _ (hne i), mul_pow, Complex.ofReal_pow]
  rw [ha, ← mul_one_sub, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg herr.1]
  exact mul_le_mul_of_nonneg_left herr.2 (norm_nonneg _)

private def mass (a : Fin m → Fin m → ℂ) (k D : ℕ) : ℝ :=
  ∑ n ∈ box m (side D), ‖summand a k n‖

private lemma boundPos (hc : 0 < c) (m k : ℕ) : 0 < bound m k c := by
  unfold bound
  positivity

private lemma massStep (hm : 0 < m) (hk : 2 ≤ k)
    (hc : 0 < c) (hl : ∀ i j, c ≤ (a i j).re) (hu : ∀ i, ∑ j, ‖a i j‖ ≤ U)
    (h : ℕ) :
    mass a k (h+1) - mass a k h ≤ bound m k c * ((1 / 2 : ℝ)^h - (1 / 2 : ℝ)^(h+1)) := by
  let S := box m (side (h+1)) \ box m (side h)
  have hsub : box m (side h) ⊆ box m (side (h+1)) := nested m (Nat.le_succ _)
  have hh : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hmk : m + 1 ≤ k * m := by nlinarith
  have hi (n) (hn : n ∈ S) : ‖summand a k n‖ ≤ ((c * (2:ℝ)^h) ^ (k*m))⁻¹ := by
    rw [summand, norm_prod]
    calc
      _ ≤ ∏ _i : Fin m, ((c * (2:ℝ)^h)⁻¹)^k := by
        apply prod_le_prod (fun _ _ => norm_nonneg _)
        intro i _
        rw [norm_pow, norm_inv]
        apply pow_le_pow_left₀ (by positivity)
        have hi := (formBounds hm hc hl hu h n hn i).1
        exact (inv_le_inv₀ ((by positivity : (0 : ℝ) < c * 2^h).trans_le hi)
          (by positivity)).mpr hi
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, inv_pow]
  have hcard : (S.card : ℝ) ≤ (2 * 2 ^ h : ℝ) ^ m := by
    have hbound := card_le_card (show S ⊆ box m (side (h+1)) from sdiff_subset)
    simp only [box, Fintype.card_piFinset, prod_const, card_range, card_univ,
      Fintype.card_fin, side, pow_succ, mul_comm (2^h)] at hbound
    exact_mod_cast hbound
  rw [mass, mass, ← sum_sdiff_eq_sub hsub]
  refine (sum_le_card_nsmul S (fun n => ‖summand a k n‖) _ hi).trans ?_
  rw [nsmul_eq_mul, mul_pow c]
  refine (mul_le_mul hcard
    ((inv_le_inv₀ (by positivity : 0 < c ^ (k*m) * ((2:ℝ)^h) ^ (k*m))
      (by positivity : 0 < c ^ (k*m) * ((2:ℝ)^h) ^ (m+1))).mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh hmk) (by positivity)))
    (by positivity) (by positivity)).trans ?_
  refine le_of_eq ?_
  rw [bound, mul_pow, pow_succ (2^h : ℝ), pow_succ (2:ℝ) m, pow_succ (1/2:ℝ),
    div_pow, one_pow]
  field_simp
  ring

private lemma massTail (hm : 0 < m) (hk : 2 ≤ k)
    (hc : 0 < c) (hl : ∀ i j, c ≤ (a i j).re) (hu : ∀ i, ∑ j, ‖a i j‖ ≤ U)
    {D E : ℕ} (hDE : D ≤ E) :
    mass a k E - mass a k D ≤ bound m k c * ((1 / 2 : ℝ)^D - (1 / 2 : ℝ)^E) := by
  induction E, hDE using Nat.le_induction with
  | base => simp
  | succ h _ ih =>
    linarith only [ih, massStep hm hk hc hl hu h]

private lemma massBound (hm : 0 < m) (hk : 2 ≤ k)
    (hc : 0 < c) (hl : ∀ i j, c ≤ (a i j).re) (hu : ∀ i, ∑ j, ‖a i j‖ ≤ U)
    (D : ℕ) : mass a k D ≤ bound m k c := by
  have hh := massTail hm hk hc hl hu (Nat.zero_le D)
  have hm0 : mass a k 0 = 0 := by rw [mass, firstBox hm, sum_empty]
  rw [hm0, sub_zero, pow_zero] at hh
  exact hh.trans (mul_le_of_le_one_right (boundPos hc m k).le (sub_le_self _ (by positivity)))

private def partialSum (a : Fin m → Fin m → ℂ) (k D : ℕ) : ℂ :=
  ∑ n ∈ box m (side D), summand a k n

private lemma approxStep (hm : 0 < m) (hc : 0 < c) (hU : c ≤ U)
    (hl : ∀ i j, c ≤ (a i j).re) (hu : ∀ i, ∑ j, ‖a i j‖ ≤ U) (k N D : ℕ) :
    ‖partialSum a k D - approximation a k U N D‖ ≤
      mass a k D * ((↑(k*m) : ℝ) * ratio c U ^ N) := by
  induction D with
  | zero => simp [partialSum, firstBox hm, mass, approximation]
  | succ h ih =>
    let S := box m (side (h+1)) \ box m (side h)
    let p := fun n => eval (coords n) (shellPoly a k U N h)
    have hsub : box m (side h) ⊆ box m (side (h+1)) := nested m (Nat.le_succ _)
    have hs : partialSum a k (h+1) = partialSum a k h + ∑ n ∈ S, summand a k n := by
      rw [add_comm (partialSum a k h)]
      exact (sum_sdiff (f := summand a k) hsub).symm
    have ha : approximation a k U N (h+1) = approximation a k U N h + ∑ n ∈ S, p n := by
      rw [approximation, approximation, sum_range_succ, moments, moments]
      congr 1
      exact (sum_sdiff_eq_sub hsub).symm
    have hb : mass a k (h+1) = mass a k h + ∑ n ∈ S, ‖summand a k n‖ := by
      rw [add_comm (mass a k h)]
      exact (sum_sdiff (f := fun n => ‖summand a k n‖) hsub).symm
    rw [hs, ha, hb, add_sub_add_comm, add_mul, ← sum_sub_distrib, sum_mul]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum (perTerm hm hc hU hl hu k N h))

private lemma absolute (hm : 0 < m) (hk : 2 ≤ k)
    (hc : 0 < c) (hl : ∀ i j, c ≤ (a i j).re) (hu : ∀ i, ∑ j, ‖a i j‖ ≤ U) :
    Summable (summand a k) := by
  refine .of_norm (summable_of_sum_le (c := bound m k c) (fun n => norm_nonneg _) ?_)
  intro s
  obtain ⟨D,hD⟩ := ((exhaust m).eventually (eventually_ge_atTop s)).exists
  exact (sum_le_sum_of_subset_of_nonneg (show s ⊆ box m (side D) from hD)
    (fun _ _ _ => norm_nonneg _)).trans (massBound hm hk hc hl hu D)

private lemma error (hm : 0 < m) (hk : 2 ≤ k) (hc : 0 < c) (hU : c ≤ U)
    (hl : ∀ i j, c ≤ (a i j).re) (hu : ∀ i, ∑ j, ‖a i j‖ ≤ U) (N D : ℕ) :
    ‖(∑' n, summand a k n) - approximation a k U N D‖ ≤
      bound m k c * ((1 / 2 : ℝ)^D + (↑(k*m) : ℝ) * ratio c U ^ N) := by
  have hsum : Tendsto (partialSum a k) atTop (𝓝 (∑' n, summand a k n)) :=
    (absolute hm hk hc hl hu).hasSum.comp (exhaust m)
  have ht : ‖(∑' n, summand a k n) - partialSum a k D‖ ≤ bound m k c * (1/2:ℝ)^D := by
    apply le_of_tendsto (hsum.sub (tendsto_const_nhds (x := partialSum a k D))).norm
    filter_upwards [eventually_ge_atTop D] with E hE
    have hsub : box m (side D) ⊆ box m (side E) := nested m hE
    change ‖partialSum a k E - partialSum a k D‖ ≤ _
    rw [partialSum, partialSum, ← sum_sdiff_eq_sub hsub]
    refine (norm_sum_le _ _).trans ?_
    rw [sum_sdiff_eq_sub hsub]
    exact (massTail hm hk hc hl hu hE).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (by positivity)) (boundPos hc m k).le)
  rw [mul_add]
  have hq := (ratioFacts hc hU).1
  refine (norm_sub_le_norm_sub_add_norm_sub _ (partialSum a k D) _).trans (add_le_add ht ?_)
  exact (approxStep hm hc hU hl hu k N D).trans
    (mul_le_mul_of_nonneg_right (massBound hm hk hc hl hu D) (by positivity))


private lemma critical (hm : 0 < m) (hc : 0 < c) (hU : c ≤ U)
    (hl : ∀ i j, c ≤ (a i j).re) (hu : ∀ i, ∑ j, ‖a i j‖ ≤ U) :
    ¬ Summable (summand a 1) := by
  intro hs
  have hp := hc.trans_le hU
  have hbound (h : ℕ) : ((2 * U)^m)⁻¹ ≤ mass a 1 (h+1) - mass a 1 h := by
    let S := box m (side (h+1)) \ box m (side h)
    have hsub : box m (side h) ⊆ box m (side (h+1)) := nested m (Nat.le_succ _)
    have hcard : ((2:ℝ)^h)^m ≤ S.card := by
      have hcub : ∀ L, (box m L).card = L^m := by
        intro L
        simp [box, Fintype.card_piFinset]
      have hlo : side h ≤ 2^h := by cases h <;> simp [side]
      have hg : (2^h)^m ≤ S.card := by
        unfold S
        rw [card_sdiff_of_subset hsub, hcub, hcub, side, pow_succ, mul_pow]
        have h2 : 2 ≤ (2:ℕ)^m := by
          simpa using Nat.pow_le_pow_right (show (2:ℕ) > 0 by decide) (show 1 ≤ m by omega)
        have h3 := Nat.pow_le_pow_left hlo m
        have hs2 := Nat.mul_le_mul_left ((2^h)^m) h2
        omega
      exact_mod_cast hg
    have hlow (n) (hn : n ∈ S) :
        ((U * (2*2^h))^m)⁻¹ ≤ ‖summand a 1 n‖ := by
      rw [summand, norm_prod]
      calc
        _ = ∏ _i : Fin m, (U * (2*2^h))⁻¹ := by
          rw [prod_const, card_univ, Fintype.card_fin, inv_pow]
        _ ≤ _ := by
          refine prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
          rw [pow_one, norm_inv]
          have hi := formBounds hm hc hl hu h n hn i
          exact (inv_le_inv₀ (by positivity)
            ((by positivity : (0 : ℝ) < c * 2^h).trans_le hi.1)).mpr hi.2
    rw [mass, mass, ← sum_sdiff_eq_sub hsub]
    refine le_trans ?_ (sum_le_sum hlow)
    rw [sum_const, nsmul_eq_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (by positivity))
    rw [show U * (2 * 2 ^ h) = 2 * U * 2 ^ h by ring, mul_pow]
    exact le_of_eq (by field_simp; simp only [mul_pow]; ring)
  have hlim : Tendsto (mass a 1) atTop (𝓝 (∑' n, ‖summand a 1 n‖)) :=
    (summable_norm_iff.mpr hs).hasSum.comp (exhaust m)
  have hz := (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
  have hle := ge_of_tendsto hz (Eventually.of_forall hbound)
  rw [sub_self] at hle
  exact (by positivity : 0 < ((2 * U)^m)⁻¹).not_ge hle

end
end OMA.S_mo_13562

open OMA.S_mo_13562 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_13562.main := by
  intro m k hm hk a c U hc hU hl hu
  obtain ⟨h0,h1⟩ := ratioFacts hc hU
  have hb := error hm hk hc hU hl hu
  refine ⟨doubleMoments, critical hm hc hU hl hu, absolute hm hk hc hl hu, h0, h1, hb, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (g := fun D => bound m k c * ((1/2:ℝ)^D + (↑(k*m) : ℝ) * ratio c U ^ D))
    (fun _ => norm_nonneg _) (fun D => ?_) ?_
  · rw [norm_sub_rev]
    exact hb D D
  · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) < 1 by norm_num)
    have hs := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
    simpa only [mul_zero, add_zero] using
      (ht.add (hs.const_mul (↑(k*m) : ℝ))).const_mul (bound m k c)
