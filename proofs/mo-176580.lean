import OMAStatements.S_mo_176580
import Mathlib

namespace OMA.H176580
open OMA.S_mo_176580 MeasureTheory

lemma rise_succ (a : ℝ) (k : ℕ) : rise a (k + 1) = rise a k * (a + k) := by
  unfold rise; rw [Finset.prod_range_succ]

lemma rise_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < rise a k := by
  unfold rise
  exact Finset.prod_pos fun j _ => by positivity

lemma sum_pos_of {n : ℕ} (hn : 0 < n) {a : Vec n} (ha : ∀ i, 0 < a i) :
    0 < Finset.univ.sum a :=
  Finset.sum_pos (fun i _ => ha i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

lemma mom_pos {n : ℕ} (hn : 0 < n) {a : Vec n} (ha : ∀ i, 0 < a i) (u : Count n) :
    0 < mom n a u := by
  unfold mom
  exact div_pos (Finset.prod_pos fun i _ => rise_pos (ha i) _) (rise_pos (sum_pos_of hn ha) _)

/-- shifted exponent -/
def sh {n : ℕ} (w : Count n) (i : Fin n) : Count n := fun j => w j + if j = i then 1 else 0

lemma mom_sh {n : ℕ} (hn : 0 < n) {a : Vec n} (ha : ∀ i, 0 < a i) (w : Count n) (i : Fin n) :
    mom n a (sh w i) = mom n a w * ((a i + w i) / (Finset.univ.sum a + Finset.univ.sum (fun j => (w j : ℝ)))) := by
  unfold mom
  have h1 : Finset.univ.prod (fun j => rise (a j) (sh w i j))
      = Finset.univ.prod (fun j => rise (a j) (w j)) * (a i + w i) := by
    have : ∀ j, rise (a j) (sh w i j) = rise (a j) (w j) * (if j = i then a j + w j else 1) := by
      intro j
      unfold sh
      split_ifs with h
      · rw [rise_succ]
      · simp
    simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  have h2 : Finset.univ.sum (sh w i) = Finset.univ.sum w + 1 := by
    unfold sh
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  rw [h1, h2, rise_succ]
  have hS := sum_pos_of hn ha
  have hr := rise_pos hS (Finset.univ.sum w)
  have hpos : 0 < Finset.univ.sum a + Finset.univ.sum (fun j => (w j : ℝ)) := by
    have : (0 : ℝ) ≤ Finset.univ.sum (fun j => (w j : ℝ)) := Finset.sum_nonneg fun j _ => by positivity
    linarith
  push_cast
  field_simp

lemma mono_sh {n : ℕ} (w : Count n) (i : Fin n) (x : Vec n) :
    x i * Finset.univ.prod (fun j => x j ^ w j) = Finset.univ.prod (fun j => x j ^ sh w i j) := by
  unfold sh
  simp only [pow_add, Finset.prod_mul_distrib]
  have : ∀ j, x j ^ (if j = i then 1 else 0) = if j = i then x j else 1 := by
    intro j; split_ifs <;> simp
  simp only [this, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  ring

lemma integ_mono {n : ℕ} (hn : 0 < n) {a : Vec n} (ha : ∀ i, 0 < a i) {μ : Measure (Vec n)}
    (hμ : dirLaw n a μ) (w : Count n) :
    Integrable (fun x : Vec n => Finset.univ.prod (fun j => x j ^ w j)) μ := by
  by_contra h
  have h0 := integral_undef h
  rw [hμ.2.2 w] at h0
  exact (mom_pos hn ha w).ne' h0

lemma int_sh {n : ℕ} (hn : 0 < n) {a : Vec n} (ha : ∀ i, 0 < a i) {μ : Measure (Vec n)}
    (hμ : dirLaw n a μ) (w : Count n) (i : Fin n) :
    integral μ (fun x : Vec n => x i * Finset.univ.prod (fun j => x j ^ w j))
      = mom n a w * ((a i + w i) / (Finset.univ.sum a + Finset.univ.sum (fun j => (w j : ℝ)))) := by
  simp only [mono_sh]
  rw [hμ.2.2, mom_sh hn ha]

lemma integ_sh {n : ℕ} (hn : 0 < n) {a : Vec n} (ha : ∀ i, 0 < a i) {μ : Measure (Vec n)}
    (hμ : dirLaw n a μ) (w : Count n) (i : Fin n) :
    Integrable (fun x : Vec n => x i * Finset.univ.prod (fun j => x j ^ w j)) μ := by
  simp only [mono_sh]
  exact integ_mono hn ha hμ _

noncomputable def coef (n : ℕ) (c : Count n) (p : ℝ) (u : Allocation n c) : ℝ :=
  Finset.univ.prod (fun i : Fin n => ((c i).choose (u i).val : ℝ) * p ^ ((u i).val) * (1 - p) ^ (c i - (u i).val))

lemma binom1 (c : ℕ) (p x y : ℝ) :
    (p * x + (1 - p) * y) ^ c = ∑ k : Fin (c + 1),
      ((c.choose k.val : ℝ) * p ^ k.val * (1 - p) ^ (c - k.val)) * (x ^ k.val * y ^ (c - k.val)) := by
  rw [add_pow, Finset.sum_range (fun m => (p * x) ^ m * ((1 - p) * y) ^ (c - m) * (c.choose m : ℝ))]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, mul_pow]; ring

lemma expand {n : ℕ} (c : Count n) (p : ℝ) (x y : Vec n) :
    likelihood n c p x y = ∑ u : Allocation n c, coef n c p u *
      (Finset.univ.prod (fun j => x j ^ first n c u j) * Finset.univ.prod (fun j => y j ^ second n c u j)) := by
  unfold likelihood
  simp only [binom1]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro u _
  unfold coef first second
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_mul_distrib


end OMA.H176580

open OMA.H176580 OMA.S_mo_176580 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_176580.main := by
  intro n a b c p mu nu hn hab hp0 hp1 hmu hnu L Z
  have ha : ∀ i, 0 < a i := fun i => (hab i).1
  have hb : ∀ i, 0 < b i := fun i => (hab i).2
  have _ := hmu.1
  have _ := hnu.1
  have hL : ∀ xy : Vec n × Vec n, L xy = ∑ u : Allocation n c, coef n c p u *
      (Finset.univ.prod (fun j => xy.1 j ^ first n c u j) * Finset.univ.prod (fun j => xy.2 j ^ second n c u j)) :=
    fun xy => expand c p xy.1 xy.2
  have hZ : Z = zsum n a b c p := by
    show integral (mu.prod nu) L = _
    rw [show L = fun xy => L xy from rfl]
    simp only [hL]
    rw [integral_finsetSum _ (fun u _ =>
      ((integ_mono hn ha hmu _).mul_prod (integ_mono hn hb hnu _)).const_mul _)]
    apply Finset.sum_congr rfl
    intro u _
    rw [integral_const_mul, integral_prod_mul (fun x : Vec n => ∏ j, x j ^ first n c u j)
      (fun y : Vec n => ∏ j, y j ^ second n c u j), hmu.2.2, hnu.2.2]
    unfold weight coef; ring
  have hw_nonneg : ∀ u, 0 ≤ weight n a b c p u := fun u => by
    unfold weight
    have h1 : 0 ≤ 1 - p := by linarith
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg h1 _))
      (mom_pos hn ha _).le) (mom_pos hn hb _).le
  have hZpos : 0 < zsum n a b c p := by
    unfold zsum
    have hex : ∃ u, 0 < weight n a b c p u := by
      rcases lt_or_eq_of_le hp1 with hp | hp
      · refine ⟨fun i => ⟨0, Nat.succ_pos _⟩, ?_⟩
        unfold weight
        refine mul_pos (mul_pos (Finset.prod_pos fun i _ => ?_) (mom_pos hn ha _)) (mom_pos hn hb _)
        have : 0 < 1 - p := by linarith
        simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, Nat.sub_zero]
        exact pow_pos this _
      · refine ⟨fun i => Fin.last _, ?_⟩
        unfold weight
        refine mul_pos (mul_pos (Finset.prod_pos fun i _ => ?_) (mom_pos hn ha _)) (mom_pos hn hb _)
        simp [hp]
    obtain ⟨u, hu⟩ := hex
    exact Finset.sum_pos' (fun u _ => hw_nonneg u) ⟨u, Finset.mem_univ _, hu⟩
  have hx : ∀ i, integral (mu.prod nu) (fun xy => xy.1 i * L xy) =
      Finset.univ.sum (fun u : Allocation n c => weight n a b c p u *
          ((a i + ((u i).val : Real)) / (Finset.univ.sum a + (Finset.univ.sum (fun j : Fin n => (first n c u j : Real)))))) := by
    intro i
    have e : (fun xy : Vec n × Vec n => xy.1 i * L xy) = fun xy => ∑ u : Allocation n c, coef n c p u *
        ((xy.1 i * ∏ j, xy.1 j ^ first n c u j) * ∏ j, xy.2 j ^ second n c u j) := by
      funext xy
      rw [hL, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [e, integral_finsetSum _ (fun u _ =>
      ((integ_sh hn ha hmu _ i).mul_prod (integ_mono hn hb hnu _)).const_mul _)]
    apply Finset.sum_congr rfl
    intro u _
    rw [integral_const_mul, integral_prod_mul (fun x : Vec n => x i * ∏ j, x j ^ first n c u j)
      (fun y : Vec n => ∏ j, y j ^ second n c u j), int_sh hn ha hmu, hnu.2.2]
    unfold weight coef first
    ring
  have hy : ∀ i, integral (mu.prod nu) (fun xy => xy.2 i * L xy) =
      Finset.univ.sum (fun u : Allocation n c => weight n a b c p u *
          ((b i + (second n c u i : Real)) / (Finset.univ.sum b + (Finset.univ.sum (fun j : Fin n => (second n c u j : Real)))))) := by
    intro i
    have e : (fun xy : Vec n × Vec n => xy.2 i * L xy) = fun xy => ∑ u : Allocation n c, coef n c p u *
        ((∏ j, xy.1 j ^ first n c u j) * (xy.2 i * ∏ j, xy.2 j ^ second n c u j)) := by
      funext xy
      rw [hL, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [e, integral_finsetSum _ (fun u _ =>
      ((integ_mono hn ha hmu _).mul_prod (integ_sh hn hb hnu _ i)).const_mul _)]
    apply Finset.sum_congr rfl
    intro u _
    rw [integral_const_mul, integral_prod_mul (fun x : Vec n => ∏ j, x j ^ first n c u j)
      (fun y : Vec n => y i * ∏ j, y j ^ second n c u j), int_sh hn hb hnu, hmu.2.2]
    unfold weight coef
    ring
  refine ⟨hZ ▸ hZpos, hZ, fun i => ⟨by rw [hx i], by rw [hy i]⟩⟩
