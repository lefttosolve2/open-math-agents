import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R2
import Mathlib

/-!
Proof of `Erdos67.erdos_67.variants.complex.R1.H2.R2.H2` (Tao 2016, Discrete Analysis, Section 4).

ATTRIBUTION.
Deterministic Borwein-Choi-Coons, Dirichlet L-series, Euler product, and good-residue-class
machinery (namespace `E67H2` below) is reused from the merged proof
`proofs/Erdos67.erdos_67.R1.H2.lean` in this repository.
-/

namespace E67H2
open Finset (Icc Ico Ioc mem_Icc mem_Ico mem_Ioc mem_range mem_filter sum_le_sum sum_congr sum_nonneg sum_add_distrib sum_sub_distrib sum_const mul_sum sum_mul sum_filter sum_union card_le_card sum_eq_zero sum_comm sum_insert mem_insert mem_union sum_map sum_div prod_congr prod_le_prod disjoint_left sum_le_sum_of_subset_of_nonneg sum_mul_sq_le_sq_mul_sq single_le_sum Icc_eq_empty sum_empty sum_image sum_nbij sum_attach mem_attach card_le_univ mem_univ add_sum_erase ne_of_mem_erase filter_subset sum_eq_single prod_eq_one sum_filter_add_sum_filter_not card_le_one image_subset_iff)

section
open Filter Finset Complex Real MeasureTheory
open scoped BigOperators Topology
lemma abel_sum_decreasing_weight {N : ℕ} (hN : 1 ≤ N) {c : ℕ → ℂ} {w : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw_nn : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ w n)
    (hw_anti : ∀ n, 1 ≤ n → n + 1 ≤ N → w (n + 1) ≤ w n)
    (hpart : ∀ m, 1 ≤ m → m ≤ N → ‖∑ n ∈ Icc 1 m, c n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 N, c n * (w n : ℂ)‖ ≤ w 1 * B := by
  let S : ℕ → ℂ := fun m => ∑ n ∈ Icc 1 m, c n
  have habel : ∑ n ∈ Icc 1 N, c n * (w n : ℂ) =
      S N * (w N : ℂ) + ∑ m ∈ Icc 1 (N - 1), S m * ((w m - w (m + 1) : ℝ) : ℂ) := by
    clear hw_nn hw_anti hpart
    induction N, hN using Nat.le_induction with
    | base => simp [S]
    | succ M hM ih =>
      have h1 : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have h2 : Icc 1 (M + 1 - 1) = insert M (Icc 1 (M - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_insert (by simp), ih, h2, sum_insert (by simp; omega)]
      have hSM : S (M + 1) = S M + c (M + 1) := by
        dsimp [S]; rw [h1, sum_insert (by simp), add_comm]
      rw [hSM]
      push_cast
      ring
  rw [habel]
  have htele : w N + ∑ m ∈ Icc 1 (N - 1), (w m - w (m + 1)) = w 1 := by
    clear hw_nn hw_anti hpart habel
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      have h2 : Icc 1 (M + 1 - 1) = insert M (Icc 1 (M - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h2, sum_insert (by simp; omega)]
      linarith
  calc ‖S N * (w N : ℂ) + ∑ m ∈ Icc 1 (N - 1), S m * ((w m - w (m + 1) : ℝ) : ℂ)‖
      ≤ ‖S N * (w N : ℂ)‖ + ‖∑ m ∈ Icc 1 (N - 1), S m * ((w m - w (m + 1) : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ ‖S N‖ * w N + ∑ m ∈ Icc 1 (N - 1), ‖S m * ((w m - w (m + 1) : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn N hN le_rfl)]
        gcongr; exact norm_sum_le _ _
    _ ≤ B * w N + ∑ m ∈ Icc 1 (N - 1), B * (w m - w (m + 1)) := by
        have h1 : ‖S N‖ * w N ≤ B * w N :=
          mul_le_mul_of_nonneg_right (hpart N hN le_rfl) (hw_nn N hN le_rfl)
        have h2 : ∑ m ∈ Icc 1 (N - 1), ‖S m * ((w m - w (m + 1) : ℝ) : ℂ)‖ ≤
            ∑ m ∈ Icc 1 (N - 1), B * (w m - w (m + 1)) := by
          refine sum_le_sum fun m hm => ?_
          rw [mem_Icc] at hm
          have hdiff : 0 ≤ w m - w (m + 1) := sub_nonneg.mpr (hw_anti m hm.1 (by omega))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_right (hpart m hm.1 (by omega)) hdiff
        linarith
    _ = B * (w N + ∑ m ∈ Icc 1 (N - 1), (w m - w (m + 1))) := by
        rw [← mul_sum]; ring
    _ = w 1 * B := by rw [htele, mul_comm]
lemma dirichlet_norm_eq_one_of_isUnit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ZMod q} (hx : IsUnit x) : ‖χ x‖ = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have hord : u ^ Fintype.card (ZMod q)ˣ = 1 := pow_card_eq_one
  have h1 : χ (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hord, Units.val_one, map_one]
  have h2 : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← norm_pow, h1, norm_one]
  have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
  have hnn : 0 ≤ ‖χ (u : ZMod q)‖ := norm_nonneg _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ < 1 ^ Fintype.card (ZMod q)ˣ :=
      pow_lt_pow_left₀ hlt hnn hpos.ne'
    rw [one_pow] at this; linarith
  · have : (1 : ℝ) ^ Fintype.card (ZMod q)ˣ < ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ :=
      pow_lt_pow_left₀ hgt (by norm_num) hpos.ne'
    rw [one_pow] at this; linarith
lemma dirichlet_norm_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    ‖χ x‖ ≤ 1 := by
  by_cases hu : IsUnit x
  · exact (dirichlet_norm_eq_one_of_isUnit χ hu).le
  · rw [MulChar.map_nonunit _ hu, norm_zero]; norm_num
lemma harmonic_sum_le_log_add_one (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (max 1 (N : ℝ)) + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero => simp
    | succ M =>
      have hIcc : Icc 1 (M + 2) = insert (M + 2) (Icc 1 (M + 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      have h1 : max (1 : ℝ) ((M + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ M + 1))
      have h2 : max (1 : ℝ) ((M + 2 : ℕ) : ℝ) = ((M + 2 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ M + 2))
      rw [h1] at ih
      rw [h2]
      have hlog_step : (1 : ℝ) / ((M + 2 : ℕ) : ℝ) ≤
          Real.log ((M + 2 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hpos2.ne' hpos1.ne']
        have hdiv : ((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ) = 1 - 1 / ((M + 2 : ℕ) : ℝ) := by
          have hc : ((M + 2 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          field_simp [hpos2.ne']; linarith
        have hlog_le := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        have hneg : Real.log (((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) =
            -Real.log (((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg]
        linarith [hdiv, hlog_le]
      linarith
end

section
open Filter Finset Complex Real MeasureTheory
open scoped BigOperators Topology
private lemma sum_union_le_add {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := sum_nonneg fun x _ => hf x
  linarith
private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, sum_insert ha]
    exact (sum_union_le_add hf).trans (add_le_add le_rfl ih)
private lemma star_exp_I_mul (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
lemma theta_dyadic_card_le {j : ℕ} (hj : 1 ≤ j) :
    (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) ≤
      (4 : ℝ) * (2 : ℝ) ^ j / (j : ℝ) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htheta_ub := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (j + 1) : ℕ) : ℝ)) (Nat.cast_nonneg _)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have htheta_lb : (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) *
      ((j : ℝ) * Real.log 2) ≤ Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) := by
    unfold Chebyshev.theta
    have hsub : (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime ⊆
        (Finset.Iic ⌊((2 ^ (j + 1) : ℕ) : ℝ)⌋₊).filter Nat.Prime := by
      intro p hp
      simp only [mem_filter, mem_Ioc, Finset.mem_Iic, Nat.floor_natCast] at hp ⊢
      exact ⟨hp.1.2, hp.2⟩
    have hle1 : ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) ≤
        ∑ p ∈ (Finset.Iic ⌊((2 ^ (j + 1) : ℕ) : ℝ)⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
    have hle2 : (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * ((j : ℝ) * Real.log 2) ≤
        ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) := by
      calc (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * ((j : ℝ) * Real.log 2)
          = ∑ _p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, ((j : ℝ) * Real.log 2) := by simp
        _ ≤ ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            have hp_gt : ((2 ^ j : ℕ) : ℝ) < (p : ℝ) := by
              exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
            have hlog_pow : (j : ℝ) * Real.log 2 = Real.log ((2 ^ j : ℕ) : ℝ) := by
              push_cast; rw [Real.log_pow]
            rw [hlog_pow]
            exact Real.log_le_log (by positivity) hp_gt.le
    exact hle2.trans hle1
  have hcomb : (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * ((j : ℝ) * Real.log 2) ≤
      (2 * Real.log 2) * (2 * (2 : ℝ) ^ j) := by
    have hcast : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by
      rw [pow_succ]; push_cast; ring
    rw [hlog4, hcast] at htheta_ub
    rw [hcast] at htheta_lb
    linarith
  rw [le_div_iff₀ hjpos]
  nlinarith [hlog2_pos]
lemma sum_inv_primes_le {X : ℕ} (hX : 3 ≤ X) :
    ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      20 * Real.log (Real.log (X : ℝ)) + 20 := by
  let J : ℕ := Nat.clog 2 X
  have hX_le : X ≤ 2 ^ J := Nat.le_pow_clog (by norm_num) X
  have hJ1 : 1 ≤ J := by
    have : 1 ≤ Nat.clog 2 2 := by decide
    exact this.trans (Nat.clog_mono_right 2 (by omega))
  have hsub : (Icc 1 X).filter Nat.Prime ⊆
      ({2} : Finset ℕ) ∪ (Ico 1 J).biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    simp only [mem_filter, mem_Icc, mem_union, Finset.mem_singleton,
      Finset.mem_biUnion, mem_Ico, mem_Ioc] at hp ⊢
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · right
      have hp3 : 3 ≤ p := by have := hp.2.two_le; omega
      let j := Nat.clog 2 p - 1
      have hclog_ge2 : 2 ≤ Nat.clog 2 p := by
        have : 2 ≤ Nat.clog 2 3 := by decide
        exact this.trans (Nat.clog_mono_right 2 hp3)
      have hj1 : 1 ≤ j := by omega
      have hjJ : j < J := by
        have : Nat.clog 2 p ≤ J := Nat.clog_mono_right 2 hp.1.2
        omega
      refine ⟨j, ⟨hj1, hjJ⟩, ⟨?_, ?_⟩, hp.2⟩
      · exact Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      · have heq : j + 1 = Nat.clog 2 p := by omega
        rw [heq]; exact Nat.le_pow_clog (by norm_num) p
  have hsum_le : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      1 / 2 + ∑ j ∈ Ico 1 J,
        ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    calc ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ ({2} : Finset ℕ) ∪ (Ico 1 J).biUnion
            (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ (Ico 1 J).biUnion
            (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          sum_union_le_add (fun _ => by positivity)
      _ ≤ 1 / 2 + ∑ j ∈ Ico 1 J,
            ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          simp only [Finset.sum_singleton, Nat.cast_ofNat]
          gcongr
          exact sum_biUnion_le_sum (fun _ => by positivity)
  have hblock : ∀ j ∈ Ico 1 J,
      ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 4 / (j : ℝ) := by
    intro j hj
    rw [mem_Ico] at hj
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    calc ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / ((2 : ℝ) ^ j) := by
          refine sum_le_sum fun p hp => ?_
          have hp_gt : (2 : ℝ) ^ j < (p : ℝ) := by
            exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
          exact one_div_le_one_div_of_le h2j hp_gt.le
      _ = (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) / ((2 : ℝ) ^ j) := by
          simp [div_eq_mul_inv]
      _ ≤ ((4 : ℝ) * (2 : ℝ) ^ j / (j : ℝ)) / ((2 : ℝ) ^ j) :=
          div_le_div_of_nonneg_right (theta_dyadic_card_le hj.1) h2j.le
      _ = 4 / (j : ℝ) := by field_simp [h2j.ne']
  have hharm : ∑ j ∈ Ico 1 J, (4 : ℝ) / (j : ℝ) ≤ 4 * (Real.log (max 1 ((J : ℝ))) + 1) := by
    have hsubI : Ico 1 J ⊆ Icc 1 J := fun j hj => by
      simp only [mem_Ico, mem_Icc] at hj ⊢; omega
    calc ∑ j ∈ Ico 1 J, (4 : ℝ) / (j : ℝ)
        ≤ ∑ j ∈ Icc 1 J, (4 : ℝ) / (j : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => by positivity)
      _ = 4 * ∑ j ∈ Icc 1 J, (1 : ℝ) / (j : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
      _ ≤ 4 * (Real.log (max 1 (J : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one J) (by norm_num)
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have h3 : Real.exp 1 ≤ (X : ℝ) := by
      have he := Real.exp_one_lt_d9
      have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hJ_le : (J : ℝ) ≤ 4 * Real.log (X : ℝ) := by
    have h2 : 2 ^ (J - 1) < X := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have h2R : (2 : ℝ) ^ (J - 1) < (X : ℝ) := by exact_mod_cast h2
    have hlog := Real.log_lt_log (by positivity) h2R
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hJsub : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by rw [Nat.cast_sub hJ1, Nat.cast_one]
    rw [hJsub] at hlog
    nlinarith
  have hmaxJ : max 1 (J : ℝ) = (J : ℝ) := max_eq_right (by exact_mod_cast hJ1)
  have hlogJ : Real.log (max 1 (J : ℝ)) ≤ Real.log 4 + Real.log (Real.log (X : ℝ)) := by
    rw [hmaxJ]
    calc Real.log (J : ℝ) ≤ Real.log (4 * Real.log (X : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < J)) hJ_le
      _ = Real.log 4 + Real.log (Real.log (X : ℝ)) := Real.log_mul (by norm_num) (by linarith)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h1 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h1
    rwa [Real.log_exp] at this
  have hloglog_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlogX_ge1
  have hsum_blk : ∑ j ∈ Ico 1 J,
      ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ j ∈ Ico 1 J, (4 : ℝ) / (j : ℝ) := sum_le_sum hblock
  linarith
lemma summable_primes_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ)) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
  exact h1.comp_injective Subtype.val_injective
lemma tsum_primes_gt_rpow_le {Y : ℕ} (hY : 3 ≤ Y) :
    ∑' p : Nat.Primes,
      (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log (Y : ℝ)))) ≤ 20 := by
  have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
    have h3 : Real.exp 1 ≤ (Y : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  let σ : ℝ := 1 + 1 / Real.log (Y : ℝ)
  have hσ : 1 < σ := by dsimp [σ]; linarith [show (0 : ℝ) < 1 / Real.log (Y : ℝ) by positivity]
  have hfin : ∀ F : Finset Nat.Primes,
      ∑ p ∈ F, (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ)) ≤ 20 := by
    intro F
    let M : ℕ := F.sup (fun p => (p : ℕ)) + 1
    let K : ℕ := Nat.clog 2 M + 1
    have hK_pow : ∀ p ∈ F, (p : ℕ) ≤ 2 ^ K * Y := by
      intro p hp
      have h1 : (p : ℕ) ≤ M := Nat.le_succ_of_le (Finset.le_sup (f := fun p : Nat.Primes => (p : ℕ)) hp)
      have h2 : M ≤ 2 ^ (Nat.clog 2 M) := Nat.le_pow_clog (by norm_num) M
      have h3 : 2 ^ (Nat.clog 2 M) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have hle_nat : ∑ p ∈ F, (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ)) ≤
        ∑ p ∈ (Ioc Y (2 ^ K * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ) := by
      rw [← Finset.sum_filter_not_add_sum_filter F (fun p : Nat.Primes => (p : ℕ) ≤ Y)]
      have hzero : ∑ p ∈ F.filter (fun p : Nat.Primes => (p : ℕ) ≤ Y),
          (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ)) = 0 :=
        sum_eq_zero fun p hp => if_pos (mem_filter.mp hp).2
      rw [hzero, add_zero]
      have hrew : ∑ p ∈ F.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ Y),
          (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ)) =
          ∑ p ∈ F.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ Y), ((p : ℕ) : ℝ) ^ (-σ) :=
        sum_congr rfl fun p hp => if_neg (mem_filter.mp hp).2
      rw [hrew]
      have himg : ∑ p ∈ F.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ Y), ((p : ℕ) : ℝ) ^ (-σ) =
          ∑ n ∈ (F.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ Y)).image (fun p : Nat.Primes => (p : ℕ)),
            (n : ℝ) ^ (-σ) := by
        symm
        exact sum_image (f := fun n : ℕ => (n : ℝ) ^ (-σ))
          (fun _ _ _ _ h => Subtype.ext h)
      rw [himg]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
      rw [mem_filter] at hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hK_pow p hp.1⟩, p.prop⟩
    have hpart : (Ioc Y (2 ^ K * Y)).filter Nat.Prime ⊆
        (Finset.range K).biUnion (fun j => (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime) := by
      intro p hp
      simp only [mem_filter, mem_Ioc, Finset.mem_biUnion, mem_range] at hp ⊢
      let q0 := (p - 1) / Y
      have hq0_ge1 : 1 ≤ q0 := by dsimp [q0]; rw [Nat.le_div_iff_mul_le (by omega)]; omega
      let j := Nat.log 2 q0
      have hj_pow : 2 ^ j ≤ q0 := Nat.pow_log_le_self 2 (by omega)
      have hj_lt : q0 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) q0
      have hj_lt_K : j < K := by
        by_contra hge; push Not at hge
        have h1 : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hge
        have h2 : 2 ^ K * Y ≤ q0 * Y := Nat.mul_le_mul_right Y (h1.trans hj_pow)
        have h3 : q0 * Y ≤ p - 1 := Nat.div_mul_le_self (p - 1) Y
        omega
      refine ⟨j, hj_lt_K, ⟨?_, ?_⟩, hp.2⟩
      · have h1 : 2 ^ j * Y ≤ q0 * Y := Nat.mul_le_mul_right Y hj_pow
        have h2 : q0 * Y ≤ p - 1 := Nat.div_mul_le_self (p - 1) Y
        omega
      · have h1 : p - 1 < (q0 + 1) * Y := by
          have := Nat.lt_mul_div_succ (p - 1) (by omega : 0 < Y); rw [mul_comm] at this; exact this
        have h2 : (q0 + 1) * Y ≤ 2 ^ (j + 1) * Y := Nat.mul_le_mul_right Y (by omega)
        omega
    have hblk : ∀ j ∈ Finset.range K,
        ∑ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ) ≤
          (4 / (Real.exp 1 * Real.log (Y : ℝ))) * (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j := by
      intro j _
      have h2jY_pos : (0 : ℝ) < (2 : ℝ) ^ j * (Y : ℝ) := by positivity
      have htheta := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (j + 1) * Y : ℕ) : ℝ)) (Nat.cast_nonneg _)
      have hcard_le : (((Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime).card : ℝ) ≤
          (4 * (2 : ℝ) ^ j * (Y : ℝ)) / Real.log (Y : ℝ) := by
        have hlb : (((Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime).card : ℝ) * Real.log (Y : ℝ) ≤
            Chebyshev.theta ((2 ^ (j + 1) * Y : ℕ) : ℝ) := by
          unfold Chebyshev.theta
          have hsub : (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime ⊆
              (Finset.Iic ⌊((2 ^ (j + 1) * Y : ℕ) : ℝ)⌋₊).filter Nat.Prime := by
            intro p hp
            simp only [mem_filter, mem_Ioc, Finset.mem_Iic, Nat.floor_natCast] at hp ⊢
            exact ⟨hp.1.2, hp.2⟩
          calc (((Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime).card : ℝ) * Real.log (Y : ℝ)
              = ∑ _p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, Real.log (Y : ℝ) := by simp
            _ ≤ ∑ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, Real.log (p : ℝ) := by
                refine sum_le_sum fun p hp => ?_
                have hp_gt : (Y : ℝ) < (p : ℝ) := by
                  have h1 : Y ≤ 2 ^ j * Y := Nat.le_mul_of_pos_left Y (by positivity)
                  have h2 : 2 ^ j * Y < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
                  exact_mod_cast (by omega : Y < p)
                exact Real.log_le_log (by positivity) hp_gt.le
            _ ≤ ∑ p ∈ (Finset.Iic ⌊((2 ^ (j + 1) * Y : ℕ) : ℝ)⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
                sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
                  Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
        have hlog4_le2 : Real.log 4 ≤ 2 := by
          have h1 : (4 : ℝ) ≤ Real.exp 2 := by
            have := Real.add_one_le_exp (1 : ℝ)
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith [Real.exp_pos (1 : ℝ)]
          have := Real.log_le_log (by norm_num) h1
          rwa [Real.log_exp] at this
        have hcast : ((2 ^ (j + 1) * Y : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j * (Y : ℝ) := by
          rw [pow_succ]; push_cast; ring
        rw [hcast] at htheta hlb
        rw [le_div_iff₀ hlogY_pos]
        nlinarith [hlb, htheta, hlog4_le2]
      have hterm_le : ∀ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime,
          (p : ℝ) ^ (-σ) ≤ ((2 : ℝ) ^ j * (Y : ℝ)) ^ (-σ) := by
        intro p hp
        have hp_gt : (2 : ℝ) ^ j * (Y : ℝ) < (p : ℝ) := by
          exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
        exact Real.rpow_le_rpow_of_nonpos h2jY_pos hp_gt.le (by linarith)
      have hpow_simp : ((2 : ℝ) ^ j * (Y : ℝ)) ^ (-σ) =
          (1 / ((2 : ℝ) ^ j * (Y : ℝ))) * (1 / Real.exp 1) * (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j := by
        dsimp [σ]
        rw [show -(1 + 1 / Real.log (Y : ℝ)) = -1 + (-(1 / Real.log (Y : ℝ))) by ring,
          Real.rpow_add h2jY_pos, Real.rpow_neg_one, Real.mul_rpow (by positivity) (by positivity)]
        have hY_exp : (Y : ℝ) ^ (-(1 / Real.log (Y : ℝ))) = 1 / Real.exp 1 := by
          rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (Y : ℝ))]
          have : Real.log (Y : ℝ) * -(1 / Real.log (Y : ℝ)) = -1 := by field_simp [hlogY_pos.ne']
          rw [this, Real.exp_neg, one_div]
        have h2_pow : ((2 : ℝ) ^ j) ^ (-(1 / Real.log (Y : ℝ))) = (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j := by
          rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast (2 ^ (-(1 / Real.log (Y : ℝ)))) j,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        rw [hY_exp, h2_pow, one_div]; ring
      calc ∑ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ)
          ≤ ∑ _p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, ((2 : ℝ) ^ j * (Y : ℝ)) ^ (-σ) :=
            sum_le_sum hterm_le
        _ = (((Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime).card : ℝ) *
              ((2 : ℝ) ^ j * (Y : ℝ)) ^ (-σ) := by simp
        _ ≤ ((4 * (2 : ℝ) ^ j * (Y : ℝ)) / Real.log (Y : ℝ)) *
              ((1 / ((2 : ℝ) ^ j * (Y : ℝ))) * (1 / Real.exp 1) * (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j) := by
            rw [hpow_simp]; exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (4 / (Real.exp 1 * Real.log (Y : ℝ))) * (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j := by
            field_simp [h2jY_pos.ne', hlogY_pos.ne', (Real.exp_pos 1).ne']
    let r : ℝ := 2 ^ (-(1 / Real.log (Y : ℝ)))
    have hr_lt1 : r < 1 := by
      dsimp [r]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    have h1_sub_r : (1 / 4 : ℝ) / Real.log (Y : ℝ) ≤ 1 - r := by
      let u : ℝ := Real.log 2 / Real.log (Y : ℝ)
      have hu_pos : 0 < u := div_pos (Real.log_pos (by norm_num)) hlogY_pos
      have hu_le1 : u ≤ 1 := by
        dsimp [u]; rw [div_le_one hlogY_pos]; linarith [Real.log_two_lt_d9]
      have hr_eq : r = Real.exp (-u) := by
        dsimp [r, u]; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      have hexp_le : Real.exp (-u) ≤ 1 / (1 + u) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
      have h1u : u / 2 ≤ 1 - 1 / (1 + u) := by
        have h1 : 1 - 1 / (1 + u) = u / (1 + u) := by field_simp [(by linarith : 1 + u ≠ 0)]; ring
        rw [h1]; exact div_le_div_of_nonneg_left hu_pos.le (by linarith) (by linarith)
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hu_ge : (1 / 2 : ℝ) / Real.log (Y : ℝ) ≤ u :=
        div_le_div_of_nonneg_right hlog2_ge hlogY_pos.le
      have hdiv2 : (1 / 4 : ℝ) / Real.log (Y : ℝ) = ((1 / 2 : ℝ) / Real.log (Y : ℝ)) / 2 := by ring
      rw [hr_eq]; linarith
    have hgeom : ∑ j ∈ Finset.range K, r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr_lt1.ne]
      have heq : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
        have hne : 1 - r ≠ 0 := by linarith
        field_simp [hne, (by linarith : r - 1 ≠ 0)]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn K]) (by linarith)
    calc ∑ p ∈ F, (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ))
        ≤ ∑ p ∈ (Ioc Y (2 ^ K * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ) := hle_nat
      _ ≤ ∑ p ∈ (Finset.range K).biUnion
            (fun j => (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime), (p : ℝ) ^ (-σ) :=
          sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ∑ j ∈ Finset.range K,
            ∑ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ) :=
          sum_biUnion_le_sum (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ∑ j ∈ Finset.range K, (4 / (Real.exp 1 * Real.log (Y : ℝ))) * r ^ j :=
          sum_le_sum hblk
      _ = (4 / (Real.exp 1 * Real.log (Y : ℝ))) * ∑ j ∈ Finset.range K, r ^ j := (mul_sum _ _ _).symm
      _ ≤ (4 / (Real.exp 1 * Real.log (Y : ℝ))) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ (4 / (Real.exp 1 * Real.log (Y : ℝ))) * (1 / ((1 / 4 : ℝ) / Real.log (Y : ℝ))) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h1_sub_r) (by positivity)
      _ = 16 / Real.exp 1 := by field_simp [hlogY_pos.ne', (Real.exp_pos 1).ne']; ring
      _ ≤ 20 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
  exact Real.tsum_le_of_sum_le (fun p => by split_ifs <;> positivity) hfin
lemma norm_inv_one_sub_ge_exp {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    Real.exp (w.re - ‖w‖ ^ 2) ≤ ‖(1 - w)⁻¹‖ := by
  have h1w_ne : 1 - w ≠ 0 := by
    intro h
    have : w = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hw; linarith
  have hsq : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, neg_mul,
      mul_neg, neg_neg]
    ring
  have hexp_ge : ‖1 - w‖ ^ 2 ≤ Real.exp (-2 * w.re + ‖w‖ ^ 2) := by
    rw [hsq]; linarith [Real.add_one_le_exp (-2 * w.re + ‖w‖ ^ 2)]
  have hnorm_le : ‖1 - w‖ ≤ Real.exp (-w.re + ‖w‖ ^ 2 / 2) := by
    have h1 := Real.sqrt_le_sqrt hexp_ge
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow, ← Real.exp_mul] at h1
    convert h1 using 2; ring
  have hnorm_le2 : ‖1 - w‖ ≤ Real.exp (-(w.re - ‖w‖ ^ 2)) :=
    hnorm_le.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w‖]))
  rw [norm_inv]
  have hinv_eq : Real.exp (w.re - ‖w‖ ^ 2) = (Real.exp (-(w.re - ‖w‖ ^ 2)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [hinv_eq]
  exact inv_anti₀ (norm_pos_iff.mpr h1w_ne) hnorm_le2
lemma norm_inv_one_sub_le_exp {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 - w)⁻¹‖ ≤ Real.exp (w.re + 2 * ‖w‖ ^ 2) := by
  have hre_le : w.re ≤ 1 / 2 := (Complex.re_le_norm w).trans hw
  have hre_ge : -(1 / 2 : ℝ) ≤ w.re := by linarith [(abs_le.mp ((Complex.abs_re_le_norm w).trans hw)).1]
  have h1_sub_re_pos : 0 < 1 - w.re := by linarith
  have hpoly : (1 : ℝ) ≤ (1 + w.re + 2 * w.re ^ 2) * (1 - w.re) := by
    have : (1 + w.re + 2 * w.re ^ 2) * (1 - w.re) - 1 = w.re ^ 2 * (1 - 2 * w.re) := by ring
    nlinarith [sq_nonneg w.re]
  have hexp_ge : 1 ≤ Real.exp (w.re + 2 * w.re ^ 2) * (1 - w.re) := by
    have h1 := Real.add_one_le_exp (w.re + 2 * w.re ^ 2); nlinarith
  have h1w_ge : Real.exp (-(w.re + 2 * ‖w‖ ^ 2)) ≤ ‖1 - w‖ := by
    have hre_sq : w.re ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← sq_abs w.re]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm w) 2
    have h1 : Real.exp (-(w.re + 2 * ‖w‖ ^ 2)) ≤ Real.exp (-(w.re + 2 * w.re ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(w.re + 2 * w.re ^ 2)) ≤ 1 - w.re := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1_sub_re_pos,
        inv_le_iff_one_le_mul₀' h1_sub_re_pos]
      linarith
    have h3 : 1 - w.re ≤ ‖1 - w‖ := by
      have : (1 - w).re = 1 - w.re := by simp
      rw [← this]; exact Complex.re_le_norm _
    exact h1.trans (h2.trans h3)
  rw [norm_inv]
  have := inv_anti₀ (Real.exp_pos _) h1w_ge
  rwa [Real.exp_neg, inv_inv] at this
lemma tsum_primes_inv_sq_le_two :
    ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-2 : ℝ) ≤ 2 := by
  refine Real.tsum_le_of_sum_le (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun F => ?_
  let M : ℕ := F.sup (fun p => (p : ℕ)) + 2
  have himg : ∑ p ∈ F, ((p : ℕ) : ℝ) ^ (-2 : ℝ) =
      ∑ n ∈ F.image (fun p : Nat.Primes => (p : ℕ)), (n : ℝ) ^ (-2 : ℝ) := by
    symm
    exact sum_image (f := fun n : ℕ => (n : ℝ) ^ (-2 : ℝ))
      (fun _ _ _ _ h => Subtype.ext h)
  rw [himg]
  have hsub : F.image (fun p : Nat.Primes => (p : ℕ)) ⊆ Icc 2 M := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    exact mem_Icc.mpr ⟨p.prop.two_le, le_trans (Finset.le_sup (f := fun p : Nat.Primes => (p : ℕ)) hp) (by omega)⟩
  calc ∑ n ∈ F.image (fun p : Nat.Primes => (p : ℕ)), (n : ℝ) ^ (-2 : ℝ)
      ≤ ∑ n ∈ Icc 2 M, (n : ℝ) ^ (-2 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ ∑ n ∈ Icc 2 M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
        refine sum_le_sum fun n hn => ?_
        rw [mem_Icc] at hn
        have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hn2 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hpow : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := by
          rw [Real.rpow_neg hn2.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
        rw [hpow]
        have hdiff : 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
          have hs : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
          field_simp [hn1.ne', hn2.ne']; linarith
        rw [hdiff]
        exact one_div_le_one_div_of_le (by positivity)
          (by nlinarith [show ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.sub_le n 1])
    _ = 1 - 1 / (M : ℝ) := by
        have htele : ∀ K : ℕ, 2 ≤ K →
            ∑ n ∈ Icc 2 K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 - 1 / (K : ℝ) := by
          intro K hK
          induction K, hK using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
              ext k; simp only [mem_Icc, mem_insert]; omega
            rw [hIcc, sum_insert (by simp), ih]
            simp only [Nat.add_sub_cancel]; ring
        exact htele M (by omega)
    _ ≤ 2 := by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
lemma euler_norm_bounds {f : ℕ →*₀ ℂ} {σ : ℝ} (hσ : 1 < σ)
    (hbd : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (n : ℝ) ^ (-σ)) :
    Real.exp ((∑' p : Nat.Primes, (f p).re) - 2) ≤ ‖∑' n : ℕ, f n‖ ∧
    ‖∑' n : ℕ, f n‖ ≤ Real.exp ((∑' p : Nat.Primes, (f p).re) + 4) := by
  have hsum_f : Summable (fun n => ‖f n‖) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [map_zero, Real.zero_rpow (by linarith : -σ ≠ 0)]
    · exact hbd n (by omega)
  have heuler := EulerProduct.eulerProduct_completely_multiplicative hsum_f
  have hfp_half : ∀ p : Nat.Primes, ‖f p‖ ≤ 1 / 2 := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    calc ‖f p‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := hbd p p.prop.one_le
      _ ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
  have hprod_bounds : ∀ N : ℕ,
      Real.exp ((∑ p ∈ N.primesBelow, (f p).re) - 2) ≤ ‖∏ p ∈ N.primesBelow, (1 - f p)⁻¹‖ ∧
      ‖∏ p ∈ N.primesBelow, (1 - f p)⁻¹‖ ≤ Real.exp ((∑ p ∈ N.primesBelow, (f p).re) + 4) := by
    intro N
    rw [norm_prod]
    have hsq_le2 : ∑ p ∈ N.primesBelow, ‖f p‖ ^ 2 ≤ 2 := by
      have hsub : ∑ p ∈ N.primesBelow, ‖f p‖ ^ 2 ≤ ∑ p ∈ N.primesBelow, ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have hp_p := Nat.prime_of_mem_primesBelow hp
        have h1 : ‖f p‖ ≤ (p : ℝ) ^ (-1 : ℝ) :=
          (hbd p hp_p.one_le).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_p.one_le) (by linarith))
        have h2 : ((p : ℝ) ^ (-1 : ℝ)) ^ 2 = (p : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        rw [← h2]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hlift : ∑ p ∈ N.primesBelow, ((p : ℕ) : ℝ) ^ (-2 : ℝ) ≤
          ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
        let S : Finset Nat.Primes := N.primesBelow.attach.map
          ⟨fun p => ⟨p.1, Nat.prime_of_mem_primesBelow p.2⟩,
           fun _ _ h => Subtype.ext (by injection h)⟩
        have heqS : ∑ p ∈ S, ((p : ℕ) : ℝ) ^ (-2 : ℝ) = ∑ p ∈ N.primesBelow, ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
          rw [sum_map]
          exact sum_attach N.primesBelow (fun p => ((p : ℕ) : ℝ) ^ (-2 : ℝ))
        rw [← heqS]
        exact Summable.sum_le_tsum S (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (summable_primes_rpow (by norm_num))
      exact hsub.trans (hlift.trans tsum_primes_inv_sq_le_two)
    constructor
    · calc Real.exp ((∑ p ∈ N.primesBelow, (f p).re) - 2)
          ≤ Real.exp (∑ p ∈ N.primesBelow, ((f p).re - ‖f p‖ ^ 2)) := by
            rw [sum_sub_distrib]; exact Real.exp_le_exp.mpr (by linarith)
        _ = ∏ p ∈ N.primesBelow, Real.exp ((f p).re - ‖f p‖ ^ 2) := Real.exp_sum _ _
        _ ≤ ∏ p ∈ N.primesBelow, ‖(1 - f p)⁻¹‖ :=
            prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp =>
              norm_inv_one_sub_ge_exp (hfp_half ⟨p, Nat.prime_of_mem_primesBelow hp⟩)
    · calc ∏ p ∈ N.primesBelow, ‖(1 - f p)⁻¹‖
          ≤ ∏ p ∈ N.primesBelow, Real.exp ((f p).re + 2 * ‖f p‖ ^ 2) :=
            prod_le_prod (fun _ _ => norm_nonneg _) fun p hp =>
              norm_inv_one_sub_le_exp (hfp_half ⟨p, Nat.prime_of_mem_primesBelow hp⟩)
        _ = Real.exp (∑ p ∈ N.primesBelow, ((f p).re + 2 * ‖f p‖ ^ 2)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp ((∑ p ∈ N.primesBelow, (f p).re) + 4) := by
            rw [sum_add_distrib, ← mul_sum]
            exact Real.exp_le_exp.mpr (by linarith)
  have htend_re : Tendsto (fun N : ℕ => ∑ p ∈ N.primesBelow, (f p).re) atTop
      (𝓝 (∑' p : Nat.Primes, (f p).re)) := by
    have hsum_nat : Summable (fun n : ℕ => if n.Prime then (f n).re else 0) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
      refine h1.of_norm_bounded fun n => ?_
      by_cases hn : n.Prime
      · rw [if_pos hn, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hbd n hn.one_le)
      · rw [if_neg hn, norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have htsum_eq : ∑' p : Nat.Primes, (f p).re = ∑' n : ℕ, if n.Prime then (f n).re else 0 := by
      have hsub := tsum_subtype_eq_of_support_subset
        (f := fun n : ℕ => if n.Prime then (f n).re else 0)
        (s := {n : ℕ | n.Prime}) (fun n hn => by
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hn
          exact hn.1)
      rw [← hsub]
      refine tsum_congr fun p => (if_pos p.prop).symm
    rw [htsum_eq]
    have ht := hsum_nat.hasSum.tendsto_sum_nat
    refine ht.congr fun N => ?_
    rw [← sum_filter]; rfl
  have htend_norm := heuler.norm
  constructor
  · exact le_of_tendsto_of_tendsto
      (Real.continuous_exp.continuousAt.tendsto.comp (htend_re.sub (tendsto_const_nhds (x := (2 : ℝ)))))
      htend_norm (Eventually.of_forall fun N => (hprod_bounds N).1)
  · exact le_of_tendsto_of_tendsto htend_norm
      (Real.continuous_exp.continuousAt.tendsto.comp (htend_re.add (tendsto_const_nhds (x := (4 : ℝ)))))
      (Eventually.of_forall fun N => (hprod_bounds N).2)
lemma tsum_primes_rpow_ge {σ : ℝ} (hσ : 1 < σ) :
    Real.log (1 / (σ - 1)) - 4 ≤ ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) := by
  let f : ℕ →*₀ ℂ :=
    { toFun := fun n => if n = 0 then 0 else (((n : ℝ) ^ (-σ) : ℝ) : ℂ)
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun a b => by
        by_cases ha : a = 0
        · simp [ha]
        by_cases hb : b = 0
        · simp [hb]
        rw [if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb]
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b), Complex.ofReal_mul] }
  have hbd : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (n : ℝ) ^ (-σ) := by
    intro n hn
    dsimp [f]; rw [if_neg (by omega), Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hup := (euler_norm_bounds hσ hbd).2
  have hre : (fun p : Nat.Primes => (f p).re) = fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) := by
    ext p; dsimp [f]; rw [if_neg p.prop.ne_zero, Complex.ofReal_re]
  rw [hre] at hup
  have hzeta_ge : 1 / (σ - 1) ≤ ‖∑' n : ℕ, f n‖ := by
    have hsum_R : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
      refine h1.congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
      · rw [if_neg hn]
    have hcast_eq : ∑' n : ℕ, f n = ((∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      dsimp [f]; split_ifs <;> simp
    rw [hcast_eq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun n => by split_ifs <;> positivity)]
    have hpart : ∀ N : ℕ, (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤
        ∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
      intro N
      have h1 : ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
          ∑ n ∈ Icc 1 N, (n : ℝ) ^ (-σ) := by
        rw [Finset.sum_range_succ', if_pos rfl, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
        · intro k1 _ k2 _ h; omega
        · intro n hn; rw [mem_Icc] at hn; exact ⟨n - 1, mem_range.mpr (by omega), by omega⟩
        · intro k _; rw [if_neg (by omega)]
      rw [h1]
      have hstep : ∀ n ∈ Icc 1 N,
          (((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) ≤ (n : ℝ) ^ (-σ) := by
        intro n hn
        rw [mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            HasDerivAt (fun t : ℝ => -(t ^ (1 - σ)) / (σ - 1)) (x ^ (-σ)) x := by
          intro x hx
          have hx_pos : 0 < x := by
            rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
            exact lt_of_lt_of_le hn_pos hx.1
          have h1' := (Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hx_pos.ne')).neg.div_const (σ - 1)
          have hval : -((1 - σ) * x ^ (1 - σ - 1)) / (σ - 1) = x ^ (-σ) := by
            rw [show 1 - σ - 1 = -σ by ring]
            have hne : σ - 1 ≠ 0 := by linarith
            field_simp [hne]; ring
          exact hval ▸ h1'
        have hint_c : IntervalIntegrable (fun x : ℝ => x ^ (-σ)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          intro x hx
          rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
          exact (Real.continuousAt_rpow_const x (-σ) (Or.inl (lt_of_lt_of_le hn_pos hx.1).ne')).continuousWithinAt
        have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c
        have hle_int : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (-σ) ≤
            ∫ _x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (n : ℝ) ^ (-σ) :=
          intervalIntegral.integral_mono_on (by push_cast; linarith) hint_c intervalIntegrable_const
            fun x hx => Real.rpow_le_rpow_of_nonpos hn_pos hx.1 (by linarith)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
        have hlen : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
        rw [hlen, one_mul, hint_eq] at hle_int
        have hlhs : -(((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) - -((n : ℝ) ^ (1 - σ)) / (σ - 1) =
            ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by ring
        linarith
      have htele : ∀ K : ℕ, ∑ n ∈ Icc 1 K, (((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) =
          (1 - ((K + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        intro K
        induction K with
        | zero => simp
        | succ m ih =>
          have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
            ext k; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, sum_insert (by simp), ih]
          ring
      calc (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)
          = ∑ n ∈ Icc 1 N, (((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) := (htele N).symm
        _ ≤ ∑ n ∈ Icc 1 N, (n : ℝ) ^ (-σ) := sum_le_sum hstep
    have ht1 : Tendsto (fun N : ℕ => (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1))
        atTop (𝓝 (1 / (σ - 1))) := by
      have h0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) atTop (𝓝 0) := by
        have htop : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        exact (tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1)).comp htop |>.congr fun N => by
          simp [show -(σ - 1) = 1 - σ by ring]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const (σ - 1)
    have ht2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))
        atTop (𝓝 (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))) :=
      hsum_R.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall hpart)
  have hlog_le := Real.log_le_log (by positivity : 0 < 1 / (σ - 1)) (hzeta_ge.trans hup)
  rw [Real.log_exp] at hlog_le
  linarith
lemma euler_ratio_norm_le {f₁ f₂ : ℕ →*₀ ℂ} {σ : ℝ} (hσ : 1 < σ)
    (hbd₁ : ∀ n : ℕ, 1 ≤ n → ‖f₁ n‖ ≤ (n : ℝ) ^ (-σ))
    (hbd₂ : ∀ n : ℕ, 1 ≤ n → ‖f₂ n‖ ≤ (n : ℝ) ^ (-σ)) :
    ‖∑' n : ℕ, f₁ n‖ ≤
      ‖∑' n : ℕ, f₂ n‖ * Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖) := by
  have hsum1 : Summable (fun n => ‖f₁ n‖) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [map_zero, Real.zero_rpow (by linarith : -σ ≠ 0)]
    · exact hbd₁ n (by omega)
  have hsum2 : Summable (fun n => ‖f₂ n‖) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [map_zero, Real.zero_rpow (by linarith : -σ ≠ 0)]
    · exact hbd₂ n (by omega)
  have he1 := EulerProduct.eulerProduct_completely_multiplicative hsum1
  have he2 := EulerProduct.eulerProduct_completely_multiplicative hsum2
  have hsum_diff : Summable (fun p : Nat.Primes => 2 * ‖f₁ p - f₂ p‖) := by
    refine ((summable_primes_rpow hσ).mul_left 4).of_nonneg_of_le (fun _ => by positivity) fun p => ?_
    have htri : ‖f₁ p - f₂ p‖ ≤ ‖f₁ p‖ + ‖f₂ p‖ := norm_sub_le _ _
    have h1 := hbd₁ p p.prop.one_le
    have h2 := hbd₂ p p.prop.one_le
    linarith
  have hfin : ∀ N : ℕ,
      ‖∏ p ∈ N.primesBelow, (1 - f₁ p)⁻¹‖ ≤
        ‖∏ p ∈ N.primesBelow, (1 - f₂ p)⁻¹‖ *
          Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖) := by
    intro N
    have hfp1 : ∀ p ∈ N.primesBelow, ‖f₁ p‖ ≤ 1 / 2 := by
      intro p hp
      have hp_p := Nat.prime_of_mem_primesBelow hp
      calc ‖f₁ p‖ ≤ (p : ℝ) ^ (-σ) := hbd₁ p hp_p.one_le
        _ ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp_p.two_le) (by linarith)
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
    have hne1 : ∀ p ∈ N.primesBelow, 1 - f₁ p ≠ 0 := by
      intro p hp h
      have h1 : f₁ p = 1 := (sub_eq_zero.mp h).symm
      have hfp := hfp1 p hp
      rw [h1, norm_one] at hfp; linarith
    have hne2 : ∀ p ∈ N.primesBelow, 1 - f₂ p ≠ 0 := by
      intro p hp h
      have hp_p := Nat.prime_of_mem_primesBelow hp
      have h2eq : f₂ p = 1 := (sub_eq_zero.mp h).symm
      have h1 : ‖f₂ p‖ ≤ 1 / 2 := by
        calc ‖f₂ p‖ ≤ (p : ℝ) ^ (-σ) := hbd₂ p hp_p.one_le
          _ ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp_p.two_le) (by linarith)
          _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
      rw [h2eq, norm_one] at h1; linarith
    have hfactor : ∏ p ∈ N.primesBelow, (1 - f₁ p)⁻¹ =
        (∏ p ∈ N.primesBelow, (1 - f₂ p)⁻¹) * ∏ p ∈ N.primesBelow, ((1 - f₂ p) * (1 - f₁ p)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      rw [← mul_assoc, inv_mul_cancel₀ (hne2 p hp), one_mul]
    rw [hfactor, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_prod]
    have hstep : ∀ p ∈ N.primesBelow, ‖(1 - f₂ p) * (1 - f₁ p)⁻¹‖ ≤ Real.exp (2 * ‖f₁ p - f₂ p‖) := by
      intro p hp
      have hid : (1 - f₂ p) * (1 - f₁ p)⁻¹ = 1 + (f₁ p - f₂ p) * (1 - f₁ p)⁻¹ := by
        field_simp [hne1 p hp]; ring
      rw [hid]
      have h1_sub : 1 / 2 ≤ ‖1 - f₁ p‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (f₁ p)
        rw [norm_one] at htri
        linarith [hfp1 p hp]
      have hinv : ‖(1 - f₁ p)⁻¹‖ ≤ 2 := by
        rw [norm_inv]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1_sub
        linarith
      calc ‖1 + (f₁ p - f₂ p) * (1 - f₁ p)⁻¹‖
          ≤ ‖(1 : ℂ)‖ + ‖(f₁ p - f₂ p) * (1 - f₁ p)⁻¹‖ := norm_add_le _ _
        _ = 1 + ‖f₁ p - f₂ p‖ * ‖(1 - f₁ p)⁻¹‖ := by rw [norm_one, norm_mul]
        _ ≤ 1 + ‖f₁ p - f₂ p‖ * 2 := by gcongr
        _ = 2 * ‖f₁ p - f₂ p‖ + 1 := by ring
        _ ≤ Real.exp (2 * ‖f₁ p - f₂ p‖) := Real.add_one_le_exp _
    calc ∏ p ∈ N.primesBelow, ‖(1 - f₂ p) * (1 - f₁ p)⁻¹‖
        ≤ ∏ p ∈ N.primesBelow, Real.exp (2 * ‖f₁ p - f₂ p‖) :=
          prod_le_prod (fun _ _ => norm_nonneg _) hstep
      _ = Real.exp (∑ p ∈ N.primesBelow, 2 * ‖f₁ p - f₂ p‖) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖) := by
          apply Real.exp_le_exp.mpr
          let S : Finset Nat.Primes := N.primesBelow.attach.map
            ⟨fun p => ⟨p.1, Nat.prime_of_mem_primesBelow p.2⟩,
             fun _ _ h => Subtype.ext (by injection h)⟩
          have heqS : ∑ p ∈ S, 2 * ‖f₁ p - f₂ p‖ = ∑ p ∈ N.primesBelow, 2 * ‖f₁ p - f₂ p‖ := by
            rw [sum_map]
            exact sum_attach N.primesBelow (fun p => 2 * ‖f₁ p - f₂ p‖)
          rw [← heqS]
          exact Summable.sum_le_tsum S (fun _ _ => by positivity) hsum_diff
  exact le_of_tendsto_of_tendsto he1.norm (he2.norm.mul_const _) (Eventually.of_forall hfin)
end
section
open Filter Finset Complex Real Classical
open scoped BigOperators
private lemma granville_unit_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : (ZMod q)ˣ) : χ (u : ZMod q) ≠ 0 := by
  intro h0
  have h1 : χ (u : ZMod q) * χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1
private lemma granville_norm_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ZMod q) : ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hord : u ^ Fintype.card (ZMod q)ˣ = 1 := pow_card_eq_one
    have h1 : χ (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hord, Units.val_one, map_one]
    have h2 : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, h1, norm_one]
    have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    by_contra hgt
    push Not at hgt
    have : (1 : ℝ) ^ Fintype.card (ZMod q)ˣ < ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ :=
      pow_lt_pow_left₀ hgt (by norm_num) hpos.ne'
    rw [one_pow] at this
    linarith
  · rw [MulChar.map_nonunit _ hx, norm_zero]; norm_num
lemma primitive_exists_unit_mod_div_prime {q p : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hp : p.Prime) (hpdvd : p ∣ q) :
    ∃ u : (ZMod q)ˣ, ZMod.castHom (Nat.div_dvd_of_dvd hpdvd) (ZMod (q / p)) (u : ZMod q) = 1 ∧
      χ (u : ZMod q) ≠ 1 := by
  have hqpos : 0 < q := NeZero.pos q
  have hqp_pos : 0 < q / p := Nat.div_pos (Nat.le_of_dvd hqpos hpdvd) hp.pos
  have : NeZero (q / p) := ⟨hqp_pos.ne'⟩
  have hnot_ft : ¬ χ.FactorsThrough (q / p) := by
    intro hft
    have hle : χ.conductor ≤ q / p := Nat.sInf_le hft
    have hcond : χ.conductor = q := hprim
    have hlt : q / p < q := Nat.div_lt_self hqpos hp.one_lt
    omega
  by_contra hno
  push Not at hno
  apply hnot_ft
  refine ⟨Nat.div_dvd_of_dvd hpdvd, ?_⟩
  let φ : (ZMod q)ˣ →* (ZMod (q / p))ˣ := ZMod.unitsMap (Nat.div_dvd_of_dvd hpdvd)
  have hsurj : Function.Surjective φ := ZMod.unitsMap_surjective (Nat.div_dvd_of_dvd hpdvd)
  have hker : ∀ u : (ZMod q)ˣ, φ u = 1 → χ (u : ZMod q) = 1 := by
    intro u hu
    have h1 : ZMod.castHom (Nat.div_dvd_of_dvd hpdvd) (ZMod (q / p)) (u : ZMod q) = 1 := by
      have := congrArg Units.val hu
      simpa [φ, ZMod.unitsMap] using this
    exact hno u h1
  let fU : (ZMod (q / p))ˣ →* ℂˣ :=
    { toFun := fun v =>
        let u := (hsurj v).choose
        Units.mk0 (χ (u : ZMod q)) (granville_unit_ne_zero χ u)
      map_one' := by
        apply Units.ext
        dsimp only [Units.val_mk0, Units.val_one]
        exact hker _ (hsurj 1).choose_spec
      map_mul' := fun v1 v2 => by
        apply Units.ext
        dsimp only [Units.val_mk0, Units.val_mul]
        let u1 := (hsurj v1).choose
        let u2 := (hsurj v2).choose
        let u12 := (hsurj (v1 * v2)).choose
        have hrel : φ (u12 * (u1 * u2)⁻¹) = 1 := by
          rw [map_mul, map_inv, map_mul, (hsurj (v1 * v2)).choose_spec,
            (hsurj v1).choose_spec, (hsurj v2).choose_spec, mul_inv_cancel]
        have hχ1 : χ ((u12 * (u1 * u2)⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := hker _ hrel
        have hu_eq : u12 = (u12 * (u1 * u2)⁻¹) * (u1 * u2) := (inv_mul_cancel_right u12 (u1 * u2)).symm
        have hmul : (u12 : ZMod q) = ((u12 * (u1 * u2)⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u1 : ZMod q) * (u2 : ZMod q)) := by
          have := congrArg Units.val hu_eq
          simpa [Units.val_mul] using this
        rw [hmul, map_mul, hχ1, one_mul, map_mul] }
  let χ₀ : DirichletCharacter ℂ (q / p) := MulChar.ofUnitHom fU
  refine ⟨χ₀, ?_⟩
  ext u
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
  have hcast_u : ZMod.cast (u : ZMod q) = (φ u : ZMod (q / p)) := by
    simp [φ, ZMod.unitsMap, ZMod.castHom_apply]
  rw [hcast_u]
  have hχ₀_u : χ₀ (φ u : ZMod (q / p)) = (fU (φ u) : ℂ) := by
    have h1 : MulChar.equivToUnitHom χ₀ = fU := by
      dsimp [χ₀]; exact Equiv.apply_symm_apply _ _
    exact congrArg (fun g => ((g (φ u) : ℂˣ) : ℂ)) h1
  rw [hχ₀_u]
  dsimp [fU]
  let u' := (hsurj (φ u)).choose
  have hrel : φ (u' * u⁻¹) = 1 := by
    rw [map_mul, map_inv, (hsurj (φ u)).choose_spec, mul_inv_cancel]
  have hχ1 : χ ((u' * u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := hker _ hrel
  have hu_eq : u' = (u' * u⁻¹) * u := (inv_mul_cancel_right u' u).symm
  have heq : (u' : ZMod q) = ((u' * u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q) := by
    have := congrArg Units.val hu_eq
    simpa [Units.val_mul] using this
  rw [heq, map_mul, hχ1, one_mul]
lemma primitive_sum_coset_eq_zero {q p M : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hp : p.Prime) (hpdvd : p ∣ q) (hMp : Nat.Coprime M p) (x : ℕ) :
    ∑ t ∈ Finset.range p, χ (((x + t * M * (q / p) : ℕ) : ZMod q)) = 0 := by
  have hqpos : 0 < q := NeZero.pos q
  have hqp_pos : 0 < q / p := Nat.div_pos (Nat.le_of_dvd hqpos hpdvd) hp.pos
  have : NeZero (q / p) := ⟨hqp_pos.ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u, hu_mod, hu_ne⟩ := primitive_exists_unit_mod_div_prime χ hprim hp hpdvd
  by_cases hcop : Nat.Coprime x (q / p)
  swap
  · refine sum_eq_zero fun t _ => ?_
    apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime]
    intro hcu
    apply hcop
    have hdvd_qp : q / p ∣ q := Nat.div_dvd_of_dvd hpdvd
    have hcu' : Nat.Coprime (x + t * M * (q / p)) (q / p) := hcu.coprime_dvd_right hdvd_qp
    rwa [Nat.coprime_add_mul_right_left] at hcu'
  have hperm : ∃ σ : ℕ → ℕ, (∀ t ∈ Finset.range p, σ t ∈ Finset.range p) ∧
      (∀ t1 ∈ Finset.range p, ∀ t2 ∈ Finset.range p, σ t1 = σ t2 → t1 = t2) ∧
      (∀ t ∈ Finset.range p, (u : ZMod q) * ((x + t * M * (q / p) : ℕ) : ZMod q) =
        ((x + σ t * M * (q / p) : ℕ) : ZMod q)) := by
    have hu_val_mod : ((u : ZMod q).val : ZMod (q / p)) = 1 := by
      have h1 : ZMod.castHom (Nat.div_dvd_of_dvd hpdvd) (ZMod (q / p)) (((u : ZMod q).val : ℕ) : ZMod q) = 1 := by
        simpa [ZMod.natCast_zmod_val] using hu_mod
      simpa using h1
    have hdiv_u : (q / p) ∣ ((u : ZMod q).val + q - 1) := by
      have h1 : ((((u : ZMod q).val : ℤ) - 1 : ℤ) : ZMod (q / p)) = 0 := by
        push_cast; rw [hu_val_mod, sub_self]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      have h2 : (((q / p : ℕ) : ℤ)) ∣ (((u : ZMod q).val + q - 1 : ℕ) : ℤ) := by
        have hcast : (((u : ZMod q).val + q - 1 : ℕ) : ℤ) = (((u : ZMod q).val : ℤ) - 1) + (q : ℤ) := by
          omega
        rw [hcast]
        exact dvd_add h1 (by exact_mod_cast Nat.div_dvd_of_dvd hpdvd)
      exact_mod_cast h2
    obtain ⟨c, hc⟩ := hdiv_u
    have hM_unit : IsUnit (M : ZMod p) := (ZMod.isUnit_iff_coprime M p).mpr hMp
    let Minv : ℕ := ((hM_unit.unit⁻¹ : (ZMod p)ˣ) : ZMod p).val
    have hMinv : (M : ZMod p) * (Minv : ZMod p) = 1 := by
      dsimp [Minv]
      rw [ZMod.natCast_zmod_val]
      have hM_eq : (M : ZMod p) = (hM_unit.unit : ZMod p) := hM_unit.unit_spec.symm
      exact (congrArg (· * ((hM_unit.unit⁻¹ : (ZMod p)ˣ) : ZMod p)) hM_eq).trans
        (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    let σ : ℕ → ℕ := fun t => ((x * c + (u : ZMod q).val * t * M) * Minv) % p
    have hσ_mem : ∀ t ∈ Finset.range p, σ t ∈ Finset.range p := fun t _ =>
      mem_range.mpr (Nat.mod_lt _ hp.pos)
    have hσ_eq : ∀ t ∈ Finset.range p,
        (u : ZMod q) * ((x + t * M * (q / p) : ℕ) : ZMod q) =
        ((x + σ t * M * (q / p) : ℕ) : ZMod q) := by
      intro t _
      have hu_cast : (u : ZMod q) = (((u : ZMod q).val + q : ℕ) : ZMod q) := by
        push_cast; simp [ZMod.natCast_zmod_val]
      have hu_eq : (u : ZMod q).val + q = 1 + c * (q / p) := by
        have hge : 1 ≤ (u : ZMod q).val + q := by omega
        have := Nat.sub_add_cancel hge
        linarith [hc]
      have hMσ : ((σ t * M : ℕ) : ZMod p) = ((x * c + (u : ZMod q).val * t * M : ℕ) : ZMod p) := by
        dsimp [σ]
        push_cast
        rw [ZMod.natCast_mod]
        push_cast
        rw [mul_assoc, mul_comm (Minv : ZMod p) (M : ZMod p), hMinv, mul_one]
      have hge_p : σ t * M ≤ (x * c + (u : ZMod q).val * t * M) + p * (σ t * M) := by
        have : σ t * M ≤ p * (σ t * M) := Nat.le_mul_of_pos_left _ hp.pos
        omega
      have hdiff_p : p ∣ ((x * c + (u : ZMod q).val * t * M) + p * (σ t * M) - σ t * M) := by
        have h1 : (((x * c + (u : ZMod q).val * t * M : ℕ) : ZMod p) - ((σ t * M : ℕ) : ZMod p)) = 0 := by
          rw [hMσ, sub_self]
        have h2 : (((((x * c + (u : ZMod q).val * t * M) + p * (σ t * M) - σ t * M : ℕ) : ℕ) : ZMod p)) = 0 := by
          have hcast : (((x * c + (u : ZMod q).val * t * M) + p * (σ t * M) - σ t * M : ℕ) : ZMod p) =
              ((x * c + (u : ZMod q).val * t * M : ℕ) : ZMod p) + (p : ZMod p) * ((σ t * M : ℕ) : ZMod p) -
              ((σ t * M : ℕ) : ZMod p) := by
            rw [Nat.cast_sub hge_p]; push_cast; ring
          rw [hcast, ZMod.natCast_self, zero_mul, add_zero, h1]
        exact (ZMod.natCast_eq_zero_iff _ _).mp h2
      have hmul_qp : ((x * c + (u : ZMod q).val * t * M : ℕ) : ZMod q) * ((q / p : ℕ) : ZMod q) =
          ((σ t * M : ℕ) : ZMod q) * ((q / p : ℕ) : ZMod q) := by
        obtain ⟨k, hk⟩ := hdiff_p
        have hnat : (x * c + (u : ZMod q).val * t * M) + p * (σ t * M) = σ t * M + p * k := by omega
        have hnat2 := congrArg (· * (q / p)) hnat
        have hq_eq : p * (q / p) = q := Nat.mul_div_cancel' hpdvd
        have hC : (((x * c + (u : ZMod q).val * t * M) * (q / p) + (σ t * M) * q : ℕ) : ZMod q) =
            (((σ t * M) * (q / p) + k * q : ℕ) : ZMod q) := by
          congr 1
          calc (x * c + (u : ZMod q).val * t * M) * (q / p) + σ t * M * q
              = (x * c + (u : ZMod q).val * t * M) * (q / p) + (σ t * M) * (p * (q / p)) := by rw [hq_eq]
            _ = ((x * c + (u : ZMod q).val * t * M) + p * (σ t * M)) * (q / p) := by ring
            _ = (σ t * M + p * k) * (q / p) := hnat2
            _ = σ t * M * (q / p) + k * (p * (q / p)) := by ring
            _ = σ t * M * (q / p) + k * q := by rw [hq_eq]
        push_cast at hC ⊢
        simp only [ZMod.natCast_self, mul_zero, add_zero] at hC
        exact hC
      rw [hu_cast]
      have h1 : (((u : ZMod q).val + q : ℕ) : ZMod q) * ((x + t * M * (q / p) : ℕ) : ZMod q) =
          ((x : ZMod q) + (((x * c + (u : ZMod q).val * t * M : ℕ) : ZMod q) * ((q / p : ℕ) : ZMod q))) := by
        have hq_zero : (q : ZMod q) = 0 := ZMod.natCast_self q
        have hl : (((u : ZMod q).val + q : ℕ) : ZMod q) * (x : ZMod q) =
            (x : ZMod q) + ((x * c : ℕ) : ZMod q) * ((q / p : ℕ) : ZMod q) := by
          rw [hu_eq]; push_cast; ring
        have hr : (((u : ZMod q).val + q : ℕ) : ZMod q) * (((t * M * (q / p) : ℕ) : ZMod q)) =
            (((u : ZMod q).val * t * M : ℕ) : ZMod q) * ((q / p : ℕ) : ZMod q) := by
          push_cast; rw [hq_zero, add_zero]; ring
        push_cast at hl hr ⊢
        calc (((u : ZMod q).val : ZMod q) + (q : ZMod q)) * ((x : ZMod q) + (t : ZMod q) * (M : ZMod q) * ((q / p : ℕ) : ZMod q))
            = (((u : ZMod q).val : ZMod q) + (q : ZMod q)) * (x : ZMod q) +
              (((u : ZMod q).val : ZMod q) + (q : ZMod q)) * ((t : ZMod q) * (M : ZMod q) * ((q / p : ℕ) : ZMod q)) := by ring
          _ = ((x : ZMod q) + (x : ZMod q) * (c : ZMod q) * ((q / p : ℕ) : ZMod q)) +
              ((u : ZMod q).val : ZMod q) * (t : ZMod q) * (M : ZMod q) * ((q / p : ℕ) : ZMod q) := by
              rw [hl, hr]
          _ = (x : ZMod q) + ((x : ZMod q) * (c : ZMod q) + ((u : ZMod q).val : ZMod q) * (t : ZMod q) * (M : ZMod q)) *
              ((q / p : ℕ) : ZMod q) := by ring
      rw [h1, hmul_qp]
      push_cast; ring
    have hσ_inj : ∀ t1 ∈ Finset.range p, ∀ t2 ∈ Finset.range p, σ t1 = σ t2 → t1 = t2 := by
      intro t1 ht1 t2 ht2 hEq
      have h1 := hσ_eq t1 ht1
      have h2 := hσ_eq t2 ht2
      rw [hEq] at h1
      have heq_mul : (u : ZMod q) * ((x + t1 * M * (q / p) : ℕ) : ZMod q) =
          (u : ZMod q) * ((x + t2 * M * (q / p) : ℕ) : ZMod q) := h1.trans h2.symm
      have heq_z := congrArg (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ·) heq_mul
      simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at heq_z
      have hsub : ((t1 * M * (q / p) : ℕ) : ZMod q) = ((t2 * M * (q / p) : ℕ) : ZMod q) := by
        push_cast at heq_z ⊢
        exact add_left_cancel heq_z
      have hdiv_q : (q : ℤ) ∣ (((t1 : ℤ) - (t2 : ℤ)) * (M : ℤ) * ((q / p : ℕ) : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
        have hsub' : (t1 : ZMod q) * (M : ZMod q) * ((q / p : ℕ) : ZMod q) =
            (t2 : ZMod q) * (M : ZMod q) * ((q / p : ℕ) : ZMod q) := by
          simpa using hsub
        linear_combination hsub'
      have hq_eq : (q : ℤ) = (p : ℤ) * ((q / p : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hpdvd).symm
      rw [hq_eq] at hdiv_q
      have hdiv_p : (p : ℤ) ∣ (((t1 : ℤ) - (t2 : ℤ)) * (M : ℤ)) := by
        have hne : ((q / p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hqp_pos.ne'
        rcases hdiv_q with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have h1' : (((t1 : ℤ) - (t2 : ℤ)) * (M : ℤ)) * ((q / p : ℕ) : ℤ) = ((p : ℤ) * k) * ((q / p : ℕ) : ℤ) := by
          linarith
        exact mul_right_cancel₀ hne h1'
      have hcopZ : IsCoprime (p : ℤ) (M : ℤ) := by exact_mod_cast hMp.symm
      have hdiv_diff : (p : ℤ) ∣ ((t1 : ℤ) - (t2 : ℤ)) := hcopZ.dvd_of_dvd_mul_right hdiv_p
      rw [mem_range] at ht1 ht2
      rcases hdiv_diff with ⟨k, hk⟩
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      omega
    exact ⟨σ, hσ_mem, hσ_inj, hσ_eq⟩
  obtain ⟨σ, hσ_mem, hσ_inj, hσ_eq⟩ := hperm
  have hbij : ∑ t ∈ Finset.range p, χ (((x + σ t * M * (q / p) : ℕ) : ZMod q)) =
      ∑ t ∈ Finset.range p, χ (((x + t * M * (q / p) : ℕ) : ZMod q)) := by
    refine Finset.sum_bij (fun t _ => σ t) hσ_mem hσ_inj ?_ (fun _ _ => rfl)
    have himg : (Finset.range p).image σ = Finset.range p := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩; exact hσ_mem t ht) ?_
      rw [Finset.card_image_of_injOn (fun a ha b hb h => hσ_inj a ha b hb h)]
    intro b hb
    rw [← himg] at hb
    rcases Finset.mem_image.mp hb with ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  have hmul_eq : χ (u : ZMod q) * ∑ t ∈ Finset.range p, χ (((x + t * M * (q / p) : ℕ) : ZMod q)) =
      ∑ t ∈ Finset.range p, χ (((x + t * M * (q / p) : ℕ) : ZMod q)) := by
    rw [mul_sum]
    have hstep : ∑ t ∈ Finset.range p, χ (u : ZMod q) * χ (((x + t * M * (q / p) : ℕ) : ZMod q)) =
        ∑ t ∈ Finset.range p, χ (((x + σ t * M * (q / p) : ℕ) : ZMod q)) := by
      refine sum_congr rfl fun t ht => ?_
      rw [← map_mul, hσ_eq t ht]
    rw [hstep, hbij]
  exact eq_zero_of_mul_eq_self_left hu_ne hmul_eq
lemma granville_off_diag_zero {q k d₁ d₂ m₁ m₂ : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hk : 2 ≤ k)
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hd1 : d₁ ∣ q ^ (k - 1)) (hd2 : d₂ ∣ q ^ (k - 1)) (hne : d₁ ≠ d₂) :
    ∑ a ∈ (Icc 1 (q ^ k)).filter (fun a : ℕ => d₁ ∣ a + m₁ ∧ d₂ ∣ a + m₂),
      χ (((a + m₁) / d₁ : ℕ) : ZMod q) * star (χ (((a + m₂) / d₂ : ℕ) : ZMod q)) = 0 := by
  have hqpos : 0 < q := by omega
  have hqk_pos : 0 < q ^ k := pow_pos hqpos k
  have : NeZero (q ^ k) := ⟨hqk_pos.ne'⟩
  have hd1_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd1 (pow_pos hqpos _)
  have hd2_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd2 (pow_pos hqpos _)
  suffices hWLOG : ∀ {d₁ d₂ m₁ m₂ : ℕ} (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → d₁ ∣ q ^ (k - 1) → d₂ ∣ q ^ (k - 1) →
      (∃ p, p.Prime ∧ p ∣ q ∧ d₁.factorization p < d₂.factorization p) →
      ∑ a ∈ (Icc 1 (q ^ k)).filter (fun a : ℕ => d₁ ∣ a + m₁ ∧ d₂ ∣ a + m₂),
        χ (((a + m₁) / d₁ : ℕ) : ZMod q) * star (χ (((a + m₂) / d₂ : ℕ) : ZMod q)) = 0 by
    have hex_p : ∃ p, p.Prime ∧ p ∣ q ∧ d₁.factorization p ≠ d₂.factorization p := by
      by_contra hall
      push Not at hall
      apply hne
      apply Nat.eq_of_factorization_eq hd1_pos.ne' hd2_pos.ne'
      intro p
      by_cases hp : p.Prime ∧ p ∣ q
      · exact hall p hp.1 hp.2
      · have hzero : ∀ d, d ∣ q ^ (k - 1) → d.factorization p = 0 := by
          intro d hd
          by_cases hpr : p.Prime
          · have hnd : ¬ p ∣ q := fun h => hp ⟨hpr, h⟩
            have hnd2 : ¬ p ∣ d := fun h => hnd (hpr.dvd_of_dvd_pow (h.trans hd))
            exact Nat.factorization_eq_zero_of_not_dvd hnd2
          · exact Nat.factorization_eq_zero_of_not_prime d hpr
        rw [hzero d₁ hd1, hzero d₂ hd2]
    obtain ⟨p, hp, hpdvd, hvp_ne⟩ := hex_p
    rcases lt_or_gt_of_ne hvp_ne with hlt | hgt
    · exact hWLOG χ hprim hd1 hd2 ⟨p, hp, hpdvd, hlt⟩
    · have hconj :
          star (∑ a ∈ (Icc 1 (q ^ k)).filter (fun a : ℕ => d₁ ∣ a + m₁ ∧ d₂ ∣ a + m₂),
            χ (((a + m₁) / d₁ : ℕ) : ZMod q) * star (χ (((a + m₂) / d₂ : ℕ) : ZMod q))) =
          ∑ a ∈ (Icc 1 (q ^ k)).filter (fun a : ℕ => d₂ ∣ a + m₂ ∧ d₁ ∣ a + m₁),
            χ (((a + m₂) / d₂ : ℕ) : ZMod q) * star (χ (((a + m₁) / d₁ : ℕ) : ZMod q)) := by
        rw [Complex.star_def, map_sum (starRingEnd ℂ)]
        have hflt : (Icc 1 (q ^ k)).filter (fun a : ℕ => d₁ ∣ a + m₁ ∧ d₂ ∣ a + m₂) =
            (Icc 1 (q ^ k)).filter (fun a : ℕ => d₂ ∣ a + m₂ ∧ d₁ ∣ a + m₁) := by
          ext a; simp only [mem_filter]; tauto
        rw [hflt]
        refine sum_congr rfl fun a _ => ?_
        rw [map_mul, ← Complex.star_def, star_star, mul_comm]
      have h0 := hWLOG (m₁ := m₂) (m₂ := m₁) χ hprim hd2 hd1 ⟨p, hp, hpdvd, hgt⟩
      rw [← hconj] at h0
      have := congrArg star h0
      simpa using this
  intro d₁ d₂ m₁ m₂ χ hprim hd1 hd2 ⟨p, hp, hpdvd, hv_lt⟩
  have hd1_pos' : 0 < d₁ := Nat.pos_of_dvd_of_pos hd1 (pow_pos hqpos _)
  have hd2_pos' : 0 < d₂ := Nat.pos_of_dvd_of_pos hd2 (pow_pos hqpos _)
  let M : ℕ := q ^ k / p ^ ((q ^ k).factorization p)
  have hM_dvd : M ∣ q ^ k := Nat.div_dvd_of_dvd (Nat.ordProj_dvd (q ^ k) p)
  have hM_pos : 0 < M := Nat.pos_of_dvd_of_pos hM_dvd hqk_pos
  have hMp : Nat.Coprime M p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_ordCompl hp hqk_pos.ne'
  let Δ : ℕ := M * d₂ * (q / p)
  have hΔ_d2 : d₂ ∣ Δ := ⟨M * (q / p), by dsimp [Δ]; ring⟩
  have hΔ_d1q : d₁ * q ∣ Δ := by
    rw [← Nat.factorization_le_iff_dvd (Nat.mul_pos hd1_pos' hqpos).ne' (by
      have hqp : 0 < q / p := Nat.div_pos (Nat.le_of_dvd hqpos hpdvd) hp.pos
      dsimp [Δ]; positivity)]
    intro r
    by_cases hr : r.Prime
    · rw [Nat.factorization_mul hd1_pos'.ne' hqpos.ne', Finsupp.add_apply]
      have hqp_pos : 0 < q / p := Nat.div_pos (Nat.le_of_dvd hqpos hpdvd) hp.pos
      have hΔ_fac : Δ.factorization r = M.factorization r + d₂.factorization r + (q / p).factorization r := by
        dsimp [Δ]
        rw [Nat.factorization_mul (Nat.mul_pos hM_pos hd2_pos').ne' hqp_pos.ne',
          Nat.factorization_mul hM_pos.ne' hd2_pos'.ne', Finsupp.add_apply, Finsupp.add_apply]
      rw [hΔ_fac]
      by_cases hrp : r = p
      · rw [hrp]
        have hqp_f : (q / p).factorization p = q.factorization p - 1 := by
          rw [Nat.factorization_div hpdvd, Finsupp.tsub_apply, hp.factorization_self]
        have hq_vp : 1 ≤ q.factorization p := Nat.Prime.factorization_pos_of_dvd hp hqpos.ne' hpdvd
        rw [hqp_f]; omega
      · have hM_f : M.factorization r = (q ^ k).factorization r := by
          dsimp [M]
          rw [Nat.factorization_div (Nat.ordProj_dvd (q ^ k) p), Finsupp.tsub_apply,
            hp.factorization_pow, Finsupp.single_apply, if_neg (Ne.symm hrp), Nat.sub_zero]
        have hd1_f : d₁.factorization r ≤ (q ^ (k - 1)).factorization r :=
          (Nat.factorization_le_iff_dvd hd1_pos'.ne' (pow_pos hqpos _).ne').mpr hd1 r
        rw [hM_f, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hd1_f
        have hk_eq : k * q.factorization r = (k - 1) * q.factorization r + q.factorization r := by
          cases k with
          | zero => omega
          | succ m => simp [Nat.add_mul]
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
  let F : ℕ → ℂ := fun a =>
    if d₁ ∣ a + m₁ ∧ d₂ ∣ a + m₂ then
      χ (((a + m₁) / d₁ : ℕ) : ZMod q) * star (χ (((a + m₂) / d₂ : ℕ) : ZMod q))
    else 0
  have hF_per : ∀ a : ℕ, F (a + q ^ k) = F a := by
    intro a
    have hd1_qk : d₁ ∣ q ^ k := hd1.trans (pow_dvd_pow q (by omega))
    have hd2_qk : d₂ ∣ q ^ k := hd2.trans (pow_dvd_pow q (by omega))
    have hd1q_qk : d₁ * q ∣ q ^ k := by
      have : q ^ k = q ^ (k - 1) * q := by
        cases k with
        | zero => omega
        | succ m => simp [pow_succ]
      rw [this]; exact Nat.mul_dvd_mul_right hd1 q
    have hd2q_qk : d₂ * q ∣ q ^ k := by
      have : q ^ k = q ^ (k - 1) * q := by
        cases k with
        | zero => omega
        | succ m => simp [pow_succ]
      rw [this]; exact Nat.mul_dvd_mul_right hd2 q
    dsimp [F]
    have hiff1 : d₁ ∣ (a + q ^ k + m₁) ↔ d₁ ∣ (a + m₁) := by
      rw [show a + q ^ k + m₁ = (a + m₁) + q ^ k by ring]
      exact Nat.dvd_add_left hd1_qk
    have hiff2 : d₂ ∣ (a + q ^ k + m₂) ↔ d₂ ∣ (a + m₂) := by
      rw [show a + q ^ k + m₂ = (a + m₂) + q ^ k by ring]
      exact Nat.dvd_add_left hd2_qk
    by_cases hc : d₁ ∣ a + m₁ ∧ d₂ ∣ a + m₂
    · rw [if_pos ⟨hiff1.mpr hc.1, hiff2.mpr hc.2⟩, if_pos hc]
      have hq1 : ((a + q ^ k + m₁) / d₁ : ℕ) = (a + m₁) / d₁ + (q ^ k / d₁) := by
        rw [show a + q ^ k + m₁ = (a + m₁) + q ^ k by ring, Nat.add_div_of_dvd_left hd1_qk]
      have hq2' : ((a + q ^ k + m₂) / d₂ : ℕ) = (a + m₂) / d₂ + (q ^ k / d₂) := by
        rw [show a + q ^ k + m₂ = (a + m₂) + q ^ k by ring, Nat.add_div_of_dvd_left hd2_qk]
      have hdvd1 : q ∣ (q ^ k / d₁) := by
        obtain ⟨c, hc'⟩ := hd1q_qk
        refine ⟨c, ?_⟩
        have : q ^ k = d₁ * (q * c) := by linarith
        rw [this, Nat.mul_div_cancel_left _ hd1_pos']
      have hdvd2 : q ∣ (q ^ k / d₂) := by
        obtain ⟨c, hc'⟩ := hd2q_qk
        refine ⟨c, ?_⟩
        have : q ^ k = d₂ * (q * c) := by linarith
        rw [this, Nat.mul_div_cancel_left _ hd2_pos']
      rw [hq1, hq2']
      push_cast
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd1, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2,
        add_zero, add_zero]
    · rw [if_neg (by tauto), if_neg hc]
  have hshift_eq : ∀ t : ℕ, ∑ a ∈ Icc 1 (q ^ k), F (a + t * Δ) = ∑ a ∈ Icc 1 (q ^ k), F a := by
    intro t
    have hF_mod : ∀ a : ℕ, F (a % q ^ k) = F a := by
      intro a
      have hdiv := Nat.div_add_mod a (q ^ k)
      have hstep : ∀ s : ℕ, F (a % q ^ k + s * q ^ k) = F (a % q ^ k) := by
        intro s
        induction s with
        | zero => simp
        | succ s ih =>
          rw [show a % q ^ k + (s + 1) * q ^ k = (a % q ^ k + s * q ^ k) + q ^ k by ring,
            hF_per, ih]
      have htmp := hstep (a / q ^ k)
      rw [show a % q ^ k + a / q ^ k * q ^ k = q ^ k * (a / q ^ k) + a % q ^ k by ring, hdiv] at htmp
      exact htmp.symm
    refine Finset.sum_bij (fun a _ => if (a + t * Δ) % q ^ k = 0 then q ^ k else (a + t * Δ) % q ^ k)
      ?_ ?_ ?_ ?_
    · intro a _; rw [mem_Icc]
      have hlt := Nat.mod_lt (a + t * Δ) hqk_pos
      split_ifs with h0
      · exact ⟨hqk_pos, le_rfl⟩
      · exact ⟨Nat.pos_of_ne_zero h0, hlt.le⟩
    · intro a1 ha1 a2 ha2 heq
      rw [mem_Icc] at ha1 ha2
      have hmod : (a1 + t * Δ) % q ^ k = (a2 + t * Δ) % q ^ k := by
        have h1 := Nat.mod_lt (a1 + t * Δ) hqk_pos
        have h2 := Nat.mod_lt (a2 + t * Δ) hqk_pos
        split_ifs at heq with c1 c2 <;> omega
      have hz : ((a1 + t * Δ : ℕ) : ZMod (q ^ k)) = ((a2 + t * Δ : ℕ) : ZMod (q ^ k)) := by
        rw [← ZMod.natCast_mod (a1 + t * Δ), ← ZMod.natCast_mod (a2 + t * Δ), hmod]
      push_cast at hz
      have ha_z : (a1 : ZMod (q ^ k)) = (a2 : ZMod (q ^ k)) := add_right_cancel hz
      have hma : a1 % q ^ k = a2 % q ^ k := by
        have := congrArg ZMod.val ha_z
        simpa [ZMod.val_natCast] using this
      have hlt1 : a1 < q ^ k ∨ a1 = q ^ k := by omega
      have hlt2 : a2 < q ^ k ∨ a2 = q ^ k := by omega
      rcases hlt1 with h1 | rfl <;> rcases hlt2 with h2 | rfl
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hma; exact hma
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_self] at hma; omega
      · rw [Nat.mod_self, Nat.mod_eq_of_lt h2] at hma; omega
      · rfl
    · intro b hb
      rw [mem_Icc] at hb
      let a0 := (b + q ^ k * (t * Δ + 1) - t * Δ) % q ^ k
      let a := if a0 = 0 then q ^ k else a0
      refine ⟨a, mem_Icc.mpr (by
        dsimp [a]; have hlt := Nat.mod_lt (b + q ^ k * (t * Δ + 1) - t * Δ) hqk_pos
        split_ifs with h0
        · exact ⟨hqk_pos, le_rfl⟩
        · exact ⟨Nat.pos_of_ne_zero h0, hlt.le⟩), ?_⟩
      have hmod_a : (a + t * Δ) % q ^ k = b % q ^ k := by
        have hza : (a : ZMod (q ^ k)) = (a0 : ZMod (q ^ k)) := by
          dsimp [a]; split_ifs with h0
          · rw [h0, ZMod.natCast_self, Nat.cast_zero]
          · rfl
        have hza0 : (a0 : ZMod (q ^ k)) = (b : ZMod (q ^ k)) - ((t * Δ : ℕ) : ZMod (q ^ k)) := by
          dsimp [a0]
          rw [ZMod.natCast_mod]
          have hge1 : t * Δ ≤ q ^ k * (t * Δ + 1) := by
            calc t * Δ ≤ t * Δ + 1 := Nat.le_succ _
              _ = 1 * (t * Δ + 1) := (one_mul _).symm
              _ ≤ q ^ k * (t * Δ + 1) := Nat.mul_le_mul_right _ hqk_pos
          have hge : t * Δ ≤ b + q ^ k * (t * Δ + 1) := le_add_of_le_right hge1
          rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
        have hz_sum : ((a + t * Δ : ℕ) : ZMod (q ^ k)) = (b : ZMod (q ^ k)) := by
          rw [Nat.cast_add, hza, hza0]; ring
        have hval := congrArg ZMod.val hz_sum
        rw [ZMod.val_natCast, ZMod.val_natCast] at hval
        exact hval
      rw [hmod_a]
      by_cases hbq : b = q ^ k
      · subst hbq; simp
      · rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega)]
    · intro a _
      split_ifs with h0
      · have h1 := hF_mod (a + t * Δ)
        rw [h0] at h1
        have h2 : F (q ^ k) = F 0 := by simpa using hF_per 0
        rw [h2, h1]
      · exact (hF_mod (a + t * Δ)).symm
  have hinner_zero : ∀ a : ℕ, ∑ t ∈ Finset.range p, F (a + t * Δ) = 0 := by
    intro a
    have hd1_Δ : d₁ ∣ Δ := dvd_trans (dvd_mul_right d₁ q) hΔ_d1q
    by_cases hc : d₁ ∣ a + m₁ ∧ d₂ ∣ a + m₂
    · have hterm : ∀ t ∈ Finset.range p,
          F (a + t * Δ) = χ (((a + m₁) / d₁ : ℕ) : ZMod q) *
            star (χ ((((a + m₂) / d₂ + t * M * (q / p) : ℕ) : ZMod q))) := by
        intro t _
        dsimp [F]
        have h1 : d₁ ∣ a + t * Δ + m₁ := by
          rw [show a + t * Δ + m₁ = (a + m₁) + t * Δ by ring]
          exact dvd_add hc.1 (dvd_mul_of_dvd_right hd1_Δ t)
        have h2 : d₂ ∣ a + t * Δ + m₂ := by
          rw [show a + t * Δ + m₂ = (a + m₂) + t * Δ by ring]
          exact dvd_add hc.2 (dvd_mul_of_dvd_right hΔ_d2 t)
        rw [if_pos ⟨h1, h2⟩]
        have hdiv1 : ((a + t * Δ + m₁) / d₁ : ℕ) = (a + m₁) / d₁ + t * (Δ / d₁) := by
          rw [show a + t * Δ + m₁ = (a + m₁) + t * Δ by ring,
            Nat.add_div_of_dvd_left (dvd_mul_of_dvd_right hd1_Δ t), Nat.mul_div_assoc t hd1_Δ]
        have hq_dvd_Δd1 : q ∣ (Δ / d₁) := by
          obtain ⟨c, hc'⟩ := hΔ_d1q
          refine ⟨c, ?_⟩
          have : Δ = d₁ * (q * c) := by linarith
          rw [this, Nat.mul_div_cancel_left _ hd1_pos']
        have hχ1 : χ (((a + t * Δ + m₁) / d₁ : ℕ) : ZMod q) = χ (((a + m₁) / d₁ : ℕ) : ZMod q) := by
          rw [hdiv1]; push_cast
          rw [(ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd_Δd1, mul_zero, add_zero]
        have hdiv2 : ((a + t * Δ + m₂) / d₂ : ℕ) = (a + m₂) / d₂ + t * M * (q / p) := by
          rw [show a + t * Δ + m₂ = (a + m₂) + t * Δ by ring,
            Nat.add_div_of_dvd_left (dvd_mul_of_dvd_right hΔ_d2 t)]
          congr 1
          have hmul : t * Δ = d₂ * (t * M * (q / p)) := by dsimp [Δ]; ring
          rw [hmul, Nat.mul_div_cancel_left _ hd2_pos']
        rw [hχ1, hdiv2]
      rw [sum_congr rfl hterm, ← mul_sum]
      have hstar_sum : ∑ t ∈ Finset.range p, star (χ ((((a + m₂) / d₂ + t * M * (q / p) : ℕ) : ZMod q))) =
          star (∑ t ∈ Finset.range p, χ ((((a + m₂) / d₂ + t * M * (q / p) : ℕ) : ZMod q))) := by
        rw [Complex.star_def, map_sum (starRingEnd ℂ)]
      rw [hstar_sum, primitive_sum_coset_eq_zero χ hprim hp hpdvd hMp ((a + m₂) / d₂),
        star_zero, mul_zero]
    · refine sum_eq_zero fun t _ => ?_
      dsimp [F]
      have hneg : ¬ (d₁ ∣ a + t * Δ + m₁ ∧ d₂ ∣ a + t * Δ + m₂) := by
        rintro ⟨h1, h2⟩
        apply hc
        rw [show a + t * Δ + m₁ = (a + m₁) + t * Δ by ring] at h1
        rw [show a + t * Δ + m₂ = (a + m₂) + t * Δ by ring] at h2
        exact ⟨(Nat.dvd_add_left (dvd_mul_of_dvd_right hd1_Δ t)).mp h1,
               (Nat.dvd_add_left (dvd_mul_of_dvd_right hΔ_d2 t)).mp h2⟩
      exact if_neg hneg
  have hpS : (p : ℂ) * ∑ a ∈ Icc 1 (q ^ k), F a = 0 := by
    calc (p : ℂ) * ∑ a ∈ Icc 1 (q ^ k), F a
        = ∑ _t ∈ Finset.range p, ∑ a ∈ Icc 1 (q ^ k), F a := by
          rw [sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ t ∈ Finset.range p, ∑ a ∈ Icc 1 (q ^ k), F (a + t * Δ) :=
          sum_congr rfl fun t _ => (hshift_eq t).symm
      _ = ∑ a ∈ Icc 1 (q ^ k), ∑ t ∈ Finset.range p, F (a + t * Δ) := sum_comm
      _ = 0 := sum_eq_zero fun a _ => hinner_zero a
  have hS0 : ∑ a ∈ Icc 1 (q ^ k), F a = 0 := by
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact (mul_eq_zero.mp hpS).resolve_left hp_ne
  rw [← sum_filter] at hS0
  exact hS0
def isGoodRes (q k H a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ q → ∀ m ∈ Icc 1 (2 * H), ¬ (p ^ k ∣ a + m)
noncomputable def goodClasses (q k H : ℕ) : Finset ℕ :=
  (Icc 1 (q ^ k)).filter (fun a => isGoodRes q k H a)
lemma tildeChi_good_factor {q k H a m : ℕ} [NeZero q] (hk : 2 ≤ k)
    (χ : DirichletCharacter ℂ q) (tildeχ : ℕ →*₀ ℂ)
    (htilde_cop : ∀ p, p.Prime → ¬ p ∣ q → tildeχ p = χ (p : ZMod q))
    (hgood : isGoodRes q k H a) (hm : m ∈ Icc 1 (2 * H)) :
    let d := Nat.gcd (a + m) (q ^ k)
    d ∣ q ^ (k - 1) ∧ tildeχ (a + m) = tildeχ d * χ (((a + m) / d : ℕ) : ZMod q) := by
  have hqpos : 0 < q := NeZero.pos q
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have ham_pos : 0 < a + m := by omega
  let d := Nat.gcd (a + m) (q ^ k)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ ham_pos
  have hd_dvd_am : d ∣ a + m := Nat.gcd_dvd_left _ _
  have hd_dvd_qk : d ∣ q ^ k := Nat.gcd_dvd_right _ _
  have hd_dvd_qk1 : d ∣ q ^ (k - 1) := by
    rw [← Nat.factorization_le_iff_dvd hd_pos.ne' (pow_pos hqpos _).ne']
    intro p
    by_cases hp : p.Prime
    · by_cases hpdvd : p ∣ q
      · have hnot : ¬ (p ^ k ∣ a + m) := hgood p hp hpdvd m hm
        have hlt : (a + m).factorization p < k := by
          by_contra hge; push Not at hge
          exact hnot ((pow_dvd_pow p hge).trans (Nat.ordProj_dvd (a + m) p))
        have hd_le_am : d.factorization p ≤ (a + m).factorization p :=
          (Nat.factorization_le_iff_dvd hd_pos.ne' ham_pos.ne').mpr hd_dvd_am p
        have hq_vp : 1 ≤ q.factorization p := Nat.Prime.factorization_pos_of_dvd hp hqpos.ne' hpdvd
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hle_k1 : d.factorization p ≤ k - 1 := by omega
        exact hle_k1.trans (Nat.le_mul_of_pos_right _ hq_vp)
      · have hnd : ¬ p ∣ d := fun h => hpdvd (hp.dvd_of_dvd_pow (h.trans hd_dvd_qk))
        rw [Nat.factorization_eq_zero_of_not_dvd hnd]
        exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  refine ⟨hd_dvd_qk1, ?_⟩
  let u := (a + m) / d
  have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd ham_pos hd_dvd_am) hd_pos
  have ham_eq : a + m = d * u := (Nat.mul_div_cancel' hd_dvd_am).symm
  have hu_cop : Nat.Coprime u q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hp_u : p ∣ u := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hp_q : p ∣ q := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hdp_am : d * p ∣ a + m := by rw [ham_eq]; exact Nat.mul_dvd_mul_left d hp_u
    have hdp_qk : d * p ∣ q ^ k := by
      have : q ^ k = q ^ (k - 1) * q := by
        cases k with
        | zero => omega
        | succ m => simp [pow_succ]
      rw [this]; exact Nat.mul_dvd_mul hd_dvd_qk1 hp_q
    have hle : d * p ≤ d := Nat.le_of_dvd hd_pos (Nat.dvd_gcd hdp_am hdp_qk)
    have := hp.two_le
    nlinarith
  have htilde_u : tildeχ u = χ (u : ZMod q) := by
    have hprod_eq : ∀ n : ℕ, 1 ≤ n → Nat.Coprime n q → tildeχ n = χ (n : ZMod q) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn1 hncop
        by_cases hn_eq1 : n = 1
        · subst hn_eq1; simp
        · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn_eq1
          obtain ⟨r, rfl⟩ := hpn
          have hr1 : 1 ≤ r := by
            by_contra h0; push Not at h0
            have : r = 0 := by omega
            subst this; simp at hn1
          have hr_lt : r < p * r := by have := hp.two_le; nlinarith
          have hp_cop : Nat.Coprime p q := hncop.coprime_dvd_left (dvd_mul_right p r)
          have hr_cop : Nat.Coprime r q := hncop.coprime_dvd_left (dvd_mul_left r p)
          have hp_nd : ¬ p ∣ q := hp.coprime_iff_not_dvd.mp hp_cop
          rw [map_mul, Nat.cast_mul, map_mul, htilde_cop p hp hp_nd, ih r hr_lt hr1 hr_cop]
    exact hprod_eq u hu_pos hu_cop
  conv_lhs => rw [ham_eq]
  rw [map_mul, htilde_u]
private lemma granville_badSet_card_le {q k H : ℕ} (hqpos : 0 < q) :
    (((Icc 1 (q ^ k)).filter (fun a : ℕ => ¬ isGoodRes q k H a)).card : ℝ) ≤
      (2 * (H : ℝ) * (q : ℝ)) * (((q ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ k)) := by
  have hqk_pos : (0 : ℝ) < ((q ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hqpos k
  let badSet := (Icc 1 (q ^ k)).filter (fun a : ℕ => ¬ isGoodRes q k H a)
  have hsub : badSet ⊆
      ((Icc 1 q).filter (fun p : ℕ => p.Prime ∧ p ∣ q)).biUnion fun p =>
        (Icc 1 (2 * H)).biUnion fun m =>
          (Icc 1 (q ^ k)).filter (fun a : ℕ => p ^ k ∣ a + m) := by
    intro a ha
    rw [mem_filter] at ha
    have ha_Icc := ha.1
    have ha_not := ha.2
    unfold isGoodRes at ha_not
    push Not at ha_not
    obtain ⟨p, hp, hpdvd, m, hm, hpk⟩ := ha_not
    rw [Finset.mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, Nat.le_of_dvd hqpos hpdvd⟩, hp, hpdvd⟩, ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨m, hm, mem_filter.mpr ⟨ha_Icc, hpk⟩⟩
  have hper_pm : ∀ p ∈ (Icc 1 q).filter (fun p : ℕ => p.Prime ∧ p ∣ q),
      ∀ m ∈ Icc 1 (2 * H),
        (((Icc 1 (q ^ k)).filter (fun a : ℕ => p ^ k ∣ a + m)).card : ℝ) ≤
          ((q ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ k) := by
    intro p hp m _
    have hpr := (mem_filter.mp hp).2.1
    have hpdvd := (mem_filter.mp hp).2.2
    have hpk_dvd : p ^ k ∣ q ^ k := pow_dvd_pow_of_dvd hpdvd k
    have hpk_pos : 0 < p ^ k := pow_pos hpr.pos k
    have hcard_le : ((Icc 1 (q ^ k)).filter (fun a : ℕ => p ^ k ∣ a + m)).card ≤ q ^ k / p ^ k := by
      let S := (Icc 1 (q ^ k)).filter (fun a : ℕ => p ^ k ∣ a + m)
      let f : ℕ → ℕ := fun a => (a - 1) / p ^ k
      have hmaps : ∀ a ∈ S, f a ∈ Finset.range (q ^ k / p ^ k) := by
        intro a ha
        rw [mem_filter, mem_Icc] at ha
        rw [mem_range, Nat.div_lt_iff_lt_mul hpk_pos]
        have : q ^ k / p ^ k * p ^ k = q ^ k := Nat.div_mul_cancel hpk_dvd
        omega
      have hinj : Set.InjOn f S := by
        intro a1 ha1 a2 ha2 heq
        rw [Finset.mem_coe, mem_filter, mem_Icc] at ha1 ha2
        have hd1 := Nat.div_add_mod (a1 - 1) (p ^ k)
        have hd2 := Nat.div_add_mod (a2 - 1) (p ^ k)
        have hm1 := Nat.mod_lt (a1 - 1) hpk_pos
        have hm2 := Nat.mod_lt (a2 - 1) hpk_pos
        dsimp [f] at heq
        rw [heq] at hd1
        set Q0 : ℕ := p ^ k * ((a2 - 1) / p ^ k)
        have hge_d1 : Q0 ≤ a1 - 1 := Nat.le.intro hd1
        have hge_d2 : Q0 ≤ a2 - 1 := Nat.le.intro hd2
        have hlt_d1 : a1 - 1 < Q0 + p ^ k := by rw [← hd1]; exact Nat.add_lt_add_left hm1 Q0
        have hlt_d2 : a2 - 1 < Q0 + p ^ k := by rw [← hd2]; exact Nat.add_lt_add_left hm2 Q0
        have ha1_1 : 1 ≤ a1 := ha1.1.1
        have ha2_1 : 1 ≤ a2 := ha2.1.1
        rcases le_total a1 a2 with hle12 | hle21
        · have hdiff : p ^ k ∣ a2 - a1 := by
            have : (a2 + m) - (a1 + m) = a2 - a1 := by omega
            rw [← this]; exact Nat.dvd_sub ha2.2 ha1.2
          by_contra hne'
          have hge := Nat.le_of_dvd (by omega) hdiff
          have hdiff_lt : a2 - a1 < p ^ k := by omega
          omega
        · have hdiff : p ^ k ∣ a1 - a2 := by
            have : (a1 + m) - (a2 + m) = a1 - a2 := by omega
            rw [← this]; exact Nat.dvd_sub ha1.2 ha2.2
          by_contra hne'
          have hge := Nat.le_of_dvd (by omega) hdiff
          have hdiff_lt : a1 - a2 < p ^ k := by omega
          omega
      calc S.card ≤ (Finset.range (q ^ k / p ^ k)).card := Finset.card_le_card_of_injOn f hmaps hinj
        _ = q ^ k / p ^ k := Finset.card_range _
    have hdiv_le : ((q ^ k / p ^ k : ℕ) : ℝ) ≤ ((q ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ k) := by
      have h1 : ((q ^ k / p ^ k : ℕ) : ℝ) = ((q ^ k : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) := by
        rw [Nat.cast_div hpk_dvd (by positivity)]
      rw [h1]
      have h2p : (2 : ℝ) ^ k ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_left hpr.two_le k
      exact div_le_div_of_nonneg_left hqk_pos.le (by positivity) h2p
    exact (Nat.cast_le.mpr hcard_le).trans hdiv_le
  have hcard_union : (badSet.card : ℝ) ≤
      ∑ p ∈ (Icc 1 q).filter (fun p : ℕ => p.Prime ∧ p ∣ q),
        ∑ m ∈ Icc 1 (2 * H),
          (((Icc 1 (q ^ k)).filter (fun a : ℕ => p ^ k ∣ a + m)).card : ℝ) := by
    have hnat : badSet.card ≤
        ∑ p ∈ (Icc 1 q).filter (fun p : ℕ => p.Prime ∧ p ∣ q),
          ∑ m ∈ Icc 1 (2 * H),
            ((Icc 1 (q ^ k)).filter (fun a : ℕ => p ^ k ∣ a + m)).card :=
      (card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (sum_le_sum fun _ _ => Finset.card_biUnion_le))
    exact_mod_cast hnat
  calc (badSet.card : ℝ)
      ≤ ∑ p ∈ (Icc 1 q).filter (fun p : ℕ => p.Prime ∧ p ∣ q),
          ∑ m ∈ Icc 1 (2 * H), (((q ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ k)) :=
        hcard_union.trans (sum_le_sum fun p hp => sum_le_sum fun m hm => hper_pm p hp m hm)
    _ = (((Icc 1 q).filter (fun p : ℕ => p.Prime ∧ p ∣ q)).card : ℝ) *
          (2 * (H : ℝ)) * (((q ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ k)) := by
        simp [Nat.card_Icc, show 2 * H + 1 - 1 = 2 * H by omega, mul_assoc]
    _ ≤ (q : ℝ) * (2 * (H : ℝ)) * (((q ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ k)) := by
        have hc : (((Icc 1 q).filter (fun p : ℕ => p.Prime ∧ p ∣ q)).card : ℝ) ≤ (q : ℝ) := by
          have : ((Icc 1 q).filter (fun p : ℕ => p.Prime ∧ p ∣ q)).card ≤ (Icc 1 q).card :=
            Finset.card_filter_le _ _
          rw [Nat.card_Icc, show q + 1 - 1 = q by omega] at this
          exact_mod_cast this
        have hnn : 0 ≤ (2 * (H : ℝ)) * (((q ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ k)) := by positivity
        have := mul_le_mul_of_nonneg_right hc hnn
        linarith
    _ = (2 * (H : ℝ) * (q : ℝ)) * (((q ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ k)) := by ring
private lemma granville_Sfull_diag_eq {q k H' : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hk2 : 2 ≤ k)
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (tildeχ : ℕ →*₀ ℂ)
    (htilde_norm : ∀ n, 1 ≤ n → ‖tildeχ n‖ = 1) :
    let Sd : ℕ → ℕ → ℂ := fun d a =>
      ∑ m ∈ (Icc 1 H').filter (fun m : ℕ => d ∣ a + m), χ (((a + m) / d : ℕ) : ZMod q)
    let Sfull : ℕ → ℂ := fun a => ∑ d ∈ (q ^ (k - 1)).divisors, tildeχ d * Sd d a
    ∑ a ∈ Icc 1 (q ^ k), ‖Sfull a‖ ^ 2 =
      ∑ d ∈ (q ^ (k - 1)).divisors, ∑ a ∈ Icc 1 (q ^ k), ‖Sd d a‖ ^ 2 := by
  intro Sd Sfull
  have hqpos : 0 < q := by omega
  apply Complex.ofReal_injective
  have hprod_m : ∀ (a d1 d2 : ℕ),
      Sd d1 a * star (Sd d2 a) =
      ∑ m1 ∈ Icc 1 H', ∑ m2 ∈ Icc 1 H',
        if d1 ∣ a + m1 ∧ d2 ∣ a + m2 then
          χ (((a + m1) / d1 : ℕ) : ZMod q) * star (χ (((a + m2) / d2 : ℕ) : ZMod q))
        else 0 := by
    intro a d1 d2
    dsimp [Sd]
    rw [map_sum (starRingEnd ℂ), sum_filter, sum_filter, sum_mul]
    refine sum_congr rfl fun m1 _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun m2 _ => ?_
    by_cases h1 : d1 ∣ a + m1 <;> by_cases h2 : d2 ∣ a + m2 <;> simp [h1, h2]
  have hlhs : ((∑ a ∈ Icc 1 (q ^ k), ‖Sfull a‖ ^ 2 : ℝ) : ℂ) =
      ∑ d1 ∈ (q ^ (k - 1)).divisors, ∑ d2 ∈ (q ^ (k - 1)).divisors,
        tildeχ d1 * star (tildeχ d2) *
          ∑ m1 ∈ Icc 1 H', ∑ m2 ∈ Icc 1 H',
            ∑ a ∈ (Icc 1 (q ^ k)).filter (fun a : ℕ => d1 ∣ a + m1 ∧ d2 ∣ a + m2),
              χ (((a + m1) / d1 : ℕ) : ZMod q) * star (χ (((a + m2) / d2 : ℕ) : ZMod q)) := by
    rw [Complex.ofReal_sum]
    have hpt : ∀ a ∈ Icc 1 (q ^ k),
        ((‖Sfull a‖ ^ 2 : ℝ) : ℂ) =
        ∑ d1 ∈ (q ^ (k - 1)).divisors, ∑ d2 ∈ (q ^ (k - 1)).divisors,
          tildeχ d1 * star (tildeχ d2) *
            ∑ m1 ∈ Icc 1 H', ∑ m2 ∈ Icc 1 H',
              if d1 ∣ a + m1 ∧ d2 ∣ a + m2 then
                χ (((a + m1) / d1 : ℕ) : ZMod q) * star (χ (((a + m2) / d2 : ℕ) : ZMod q))
              else 0 := by
      intro a _
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      dsimp [Sfull]
      rw [map_sum (starRingEnd ℂ), sum_mul]
      refine sum_congr rfl fun d1 _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun d2 _ => ?_
      rw [map_mul, ← Complex.star_def, ← hprod_m a d1 d2]
      ring
    rw [sum_congr rfl hpt, sum_comm]
    refine sum_congr rfl fun d1 _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d2 _ => ?_
    rw [← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun m1 _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun m2 _ => ?_
    rw [sum_filter]
  rw [hlhs]
  have hdiag_only :
      ∑ d1 ∈ (q ^ (k - 1)).divisors, ∑ d2 ∈ (q ^ (k - 1)).divisors,
        tildeχ d1 * star (tildeχ d2) *
          ∑ m1 ∈ Icc 1 H', ∑ m2 ∈ Icc 1 H',
            ∑ a ∈ (Icc 1 (q ^ k)).filter (fun a : ℕ => d1 ∣ a + m1 ∧ d2 ∣ a + m2),
              χ (((a + m1) / d1 : ℕ) : ZMod q) * star (χ (((a + m2) / d2 : ℕ) : ZMod q)) =
      ∑ d ∈ (q ^ (k - 1)).divisors,
        ∑ m1 ∈ Icc 1 H', ∑ m2 ∈ Icc 1 H',
          ∑ a ∈ (Icc 1 (q ^ k)).filter (fun a : ℕ => d ∣ a + m1 ∧ d ∣ a + m2),
            χ (((a + m1) / d : ℕ) : ZMod q) * star (χ (((a + m2) / d : ℕ) : ZMod q)) := by
    refine sum_congr rfl fun d1 hd1 => ?_
    rw [sum_eq_single d1]
    · have hd1_pos : 1 ≤ d1 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd1).1 (pow_pos hqpos _)
      have hunit : tildeχ d1 * star (tildeχ d1) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', htilde_norm d1 hd1_pos]; simp
      rw [hunit, one_mul]
    · intro d2 hd2 hdne
      have h0 : ∑ m1 ∈ Icc 1 H', ∑ m2 ∈ Icc 1 H',
          ∑ a ∈ (Icc 1 (q ^ k)).filter (fun a : ℕ => d1 ∣ a + m1 ∧ d2 ∣ a + m2),
            χ (((a + m1) / d1 : ℕ) : ZMod q) * star (χ (((a + m2) / d2 : ℕ) : ZMod q)) = 0 := by
        refine sum_eq_zero fun m1 _ => sum_eq_zero fun m2 _ => ?_
        exact granville_off_diag_zero hq2 hk2 χ hprim (Nat.mem_divisors.mp hd1).1
          (Nat.mem_divisors.mp hd2).1 hdne.symm
      rw [h0, mul_zero]
    · intro h; exact (h hd1).elim
  rw [hdiag_only, Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Complex.ofReal_sum]
  simp_rw [sum_filter]
  trans ∑ a ∈ Icc 1 (q ^ k), ∑ m1 ∈ Icc 1 H', ∑ m2 ∈ Icc 1 H',
      if d ∣ a + m1 ∧ d ∣ a + m2 then
        χ (((a + m1) / d : ℕ) : ZMod q) * star (χ (((a + m2) / d : ℕ) : ZMod q))
      else 0
  · trans ∑ m1 ∈ Icc 1 H', ∑ a ∈ Icc 1 (q ^ k), ∑ m2 ∈ Icc 1 H',
        if d ∣ a + m1 ∧ d ∣ a + m2 then
          χ (((a + m1) / d : ℕ) : ZMod q) * star (χ (((a + m2) / d : ℕ) : ZMod q))
        else 0
    · refine sum_congr rfl fun _ _ => sum_comm
    · exact sum_comm
  · refine sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, hprod_m a d d]
private lemma granville_single_i_lower {q k i H0' : ℕ} [NeZero q] (hqpos : 0 < q) (hki1 : 1 ≤ k - i)
    (χ : DirichletCharacter ℂ q) :
    let Sd : ℕ → ℕ → ℕ → ℂ := fun d a H' =>
      ∑ m ∈ (Icc 1 H').filter (fun m : ℕ => d ∣ a + m), χ (((a + m) / d : ℕ) : ZMod q)
    ((q ^ k : ℕ) : ℝ) / (2 * (q : ℝ)) ≤
      ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a (H0' + q ^ i) - Sd (q ^ i) a H0'‖ ^ 2 := by
  intro Sd
  have hqk_pos : (0 : ℝ) < ((q ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hqpos k
  have : NeZero (q ^ k) := ⟨(pow_pos hqpos k).ne'⟩
  let qi := q ^ i
  have hqi_pos : 0 < qi := pow_pos hqpos i
  have hterm_eq : ∀ a : ℕ,
      Sd qi a (H0' + qi) - Sd qi a H0' = χ ((((a + H0') / qi + 1 : ℕ) : ZMod q)) := by
    intro a
    dsimp [Sd]
    have hsub : (Icc 1 (H0' + qi)).filter (fun m : ℕ => qi ∣ a + m) =
        ((Icc 1 H0').filter (fun m : ℕ => qi ∣ a + m)) ∪
        ((Ioc H0' (H0' + qi)).filter (fun m : ℕ => qi ∣ a + m)) := by
      ext m; simp only [mem_filter, mem_union, mem_Icc, mem_Ioc]; omega
    have hdisj : Disjoint ((Icc 1 H0').filter (fun m : ℕ => qi ∣ a + m))
        ((Ioc H0' (H0' + qi)).filter (fun m : ℕ => qi ∣ a + m)) := by
      rw [disjoint_left]; intro m h1 h2
      simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega
    rw [hsub, sum_union hdisj, add_sub_cancel_left]
    let m0 := ((a + H0') / qi + 1) * qi - a
    have hm0_mul : a + m0 = ((a + H0') / qi + 1) * qi := by
      have hlt : a + H0' < ((a + H0') / qi + 1) * qi := by
        have := Nat.lt_mul_div_succ (a + H0') hqi_pos
        rw [mul_comm] at this; exact this
      omega
    have hm0_mem : m0 ∈ (Ioc H0' (H0' + qi)).filter (fun m : ℕ => qi ∣ a + m) := by
      rw [mem_filter, mem_Ioc]
      have hdiv := Nat.div_add_mod (a + H0') qi
      have hmod := Nat.mod_lt (a + H0') hqi_pos
      have hmul_eq : ((a + H0') / qi + 1) * qi = qi * ((a + H0') / qi) + qi := by ring
      have hgt : a + H0' < a + m0 := by omega
      have hle : a + m0 ≤ a + (H0' + qi) := by omega
      refine ⟨⟨by omega, by omega⟩, ⟨(a + H0') / qi + 1, by rw [hm0_mul, mul_comm]⟩⟩
    have hsing : (Ioc H0' (H0' + qi)).filter (fun m : ℕ => qi ∣ a + m) = {m0} := by
      ext m; rw [Finset.mem_singleton]
      constructor
      · intro hm
        rw [mem_filter, mem_Ioc] at hm
        obtain ⟨c, hc⟩ := hm.2
        have h1 : (a + H0') / qi < c := by
          by_contra hle; push Not at hle
          have : qi * c ≤ qi * ((a + H0') / qi) := Nat.mul_le_mul_left qi hle
          have := Nat.div_mul_le_self (a + H0') qi
          nlinarith
        have h2 : c ≤ (a + H0') / qi + 1 := by
          by_contra hgt; push Not at hgt
          have : qi * ((a + H0') / qi + 2) ≤ qi * c := Nat.mul_le_mul_left qi (by omega)
          have hlt := Nat.lt_mul_div_succ (a + H0') hqi_pos
          nlinarith
        have hc_eq : c = (a + H0') / qi + 1 := by omega
        rw [hc_eq, mul_comm] at hc
        omega
      · rintro rfl; exact hm0_mem
    rw [hsing, Finset.sum_singleton, hm0_mul, Nat.mul_div_cancel _ hqi_pos]
  dsimp only [qi] at hterm_eq
  simp_rw [hterm_eq]
  let M := q ^ (k - i - 1)
  have hM_mul : M * q * qi = q ^ k := by
    dsimp [M, qi]; rw [← pow_succ, ← pow_add]; congr 1; omega
  let g : ℕ × ℕ → ℕ := fun p =>
    let target := (q * p.1) * qi + p.2
    let s := (target + q ^ k * (H0' + 1) - H0') % q ^ k
    if s = 0 then q ^ k else s
  have hg_maps : ∀ p ∈ Finset.range M ×ˢ Finset.range qi, g p ∈ Icc 1 (q ^ k) := by
    intro p _
    dsimp [g]
    have hlt := Nat.mod_lt ((q * p.1) * qi + p.2 + q ^ k * (H0' + 1) - H0') (pow_pos hqpos k)
    rw [mem_Icc]
    split_ifs with h0
    · exact ⟨pow_pos hqpos k, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero h0, hlt.le⟩
  have hg_mod : ∀ p ∈ Finset.range M ×ˢ Finset.range qi,
      (g p + H0') % q ^ k = (q * p.1) * qi + p.2 := by
    intro p hp
    rw [Finset.mem_product, mem_range, mem_range] at hp
    have htarget_lt : (q * p.1) * qi + p.2 < q ^ k := by
      have h1 : (q * p.1 + 1) * qi ≤ M * q * qi :=
        Nat.mul_le_mul_right qi (by nlinarith)
      nlinarith [hM_mul]
    have hz : ((g p + H0' : ℕ) : ZMod (q ^ k)) = (((q * p.1) * qi + p.2 : ℕ) : ZMod (q ^ k)) := by
      dsimp [g]
      have h1 : ((if ((q * p.1) * qi + p.2 + q ^ k * (H0' + 1) - H0') % q ^ k = 0 then q ^ k
          else ((q * p.1) * qi + p.2 + q ^ k * (H0' + 1) - H0') % q ^ k : ℕ) : ZMod (q ^ k)) =
          ((((q * p.1) * qi + p.2 + q ^ k * (H0' + 1) - H0') % q ^ k : ℕ) : ZMod (q ^ k)) := by
        split_ifs with h0
        · rw [h0, ZMod.natCast_self, Nat.cast_zero]
        · rfl
      rw [Nat.cast_add, h1, ZMod.natCast_mod]
      have hge : H0' ≤ (q * p.1) * qi + p.2 + q ^ k * (H0' + 1) := by
        have h1' : H0' ≤ q ^ k * (H0' + 1) := by
          calc H0' ≤ H0' + 1 := Nat.le_succ _
            _ = 1 * (H0' + 1) := (one_mul _).symm
            _ ≤ q ^ k * (H0' + 1) := Nat.mul_le_mul_right _ (pow_pos hqpos k)
        exact le_add_of_le_right h1'
      rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, sub_add_cancel]
    have hval := congrArg ZMod.val hz
    simp only [ZMod.val_natCast] at hval
    rw [hval, Nat.mod_eq_of_lt htarget_lt]
  have hg_inj : Set.InjOn g ((Finset.range M ×ˢ Finset.range qi : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p1 hp1 p2 hp2 heq
    have hm1 := hg_mod p1 (Finset.mem_coe.mp hp1)
    have hm2 := hg_mod p2 (Finset.mem_coe.mp hp2)
    rw [heq] at hm1
    have hteq : (q * p1.1) * qi + p1.2 = (q * p2.1) * qi + p2.2 := hm1.symm.trans hm2
    rw [Finset.mem_coe, Finset.mem_product, mem_range, mem_range] at hp1 hp2
    have hp2_eq : p1.2 = p2.2 := by
      have h1 := congrArg (· % qi) hteq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hp1.2, Nat.mod_eq_of_lt hp2.2] at h1
      exact h1
    have hp1_eq : p1.1 = p2.1 := by
      have h1 : (q * p1.1) * qi = (q * p2.1) * qi := by omega
      exact Nat.eq_of_mul_eq_mul_left hqpos (Nat.eq_of_mul_eq_mul_right hqi_pos h1)
    exact Prod.ext hp1_eq hp2_eq
  have hg_val : ∀ p ∈ Finset.range M ×ˢ Finset.range qi,
      ‖χ ((((g p + H0') / qi + 1 : ℕ) : ZMod q))‖ ^ 2 = 1 := by
    intro p hp
    have hm := hg_mod p hp
    rw [Finset.mem_product, mem_range, mem_range] at hp
    have hdiv_mod : ((g p + H0') / qi) % q = 0 := by
      have hdiv := Nat.div_add_mod (g p + H0') (q ^ k)
      have h1 : g p + H0' = q ^ k * ((g p + H0') / q ^ k) + ((q * p.1) * qi + p.2) := by
        rw [← hm]; exact hdiv.symm
      have h2 : g p + H0' = qi * (M * q * ((g p + H0') / q ^ k) + q * p.1) + p.2 := by
        have h3 : q ^ k * ((g p + H0') / q ^ k) = (M * q * qi) * ((g p + H0') / q ^ k) := by rw [hM_mul]
        linarith [h1, h3]
      rw [h2, Nat.mul_add_div hqi_pos, Nat.div_eq_of_lt hp.2, add_zero]
      have h3 : M * q * ((g p + H0') / q ^ k) + q * p.1 = q * (M * ((g p + H0') / q ^ k) + p.1) := by ring
      rw [h3, Nat.mul_mod_right]
    have hz1 : (((g p + H0') / qi + 1 : ℕ) : ZMod q) = 1 := by
      push_cast; rw [← ZMod.natCast_mod, hdiv_mod, Nat.cast_zero, zero_add]
    rw [hz1, map_one, norm_one, one_pow]
  have hcard_img : ((Finset.range M ×ˢ Finset.range qi).image g).card = M * qi := by
    rw [Finset.card_image_of_injOn hg_inj, Finset.card_product, Finset.card_range, Finset.card_range]
  have hMqi_eq : ((M * qi : ℕ) : ℝ) = ((q ^ k : ℕ) : ℝ) / (q : ℝ) := by
    have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
    rw [eq_div_iff hqR_pos.ne']
    exact_mod_cast (by rw [← hM_mul]; ring : M * qi * q = q ^ k)
  calc ((q ^ k : ℕ) : ℝ) / (2 * (q : ℝ))
      ≤ ((q ^ k : ℕ) : ℝ) / (q : ℝ) := by
        have : (q : ℝ) ≤ 2 * (q : ℝ) := by linarith [show (0 : ℝ) < (q : ℝ) by exact_mod_cast hqpos]
        exact div_le_div_of_nonneg_left hqk_pos.le (by exact_mod_cast hqpos) this
    _ = ((M * qi : ℕ) : ℝ) := hMqi_eq.symm
    _ = ∑ _a ∈ (Finset.range M ×ˢ Finset.range qi).image g, (1 : ℝ) := by simp [hcard_img]
    _ = ∑ a ∈ (Finset.range M ×ˢ Finset.range qi).image g,
          ‖χ ((((a + H0') / qi + 1 : ℕ) : ZMod q))‖ ^ 2 := by
        refine sum_congr rfl fun a ha => ?_
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        exact (hg_val p hp).symm
    _ ≤ ∑ a ∈ Icc 1 (q ^ k), ‖χ ((((a + H0') / qi + 1 : ℕ) : ZMod q))‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (fun a ha => by
          rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
          exact hg_maps p hp) (fun _ _ _ => sq_nonneg _)
theorem tildeChi_contra_of_L2_bound (q : ℕ) [NeZero q] (C_bd : ℝ) (hC : 1 ≤ C_bd) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H → ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (tildeχ : ℕ →*₀ ℂ), (∀ n, 1 ≤ n → ‖tildeχ n‖ = 1) →
      (∀ p, p.Prime → ¬ p ∣ q → tildeχ p = χ (p : ZMod q)) →
      ¬ ((1 / ((q ^ k : ℕ) : ℝ)) *
          ∑ a ∈ goodClasses q k H,
            (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H),
              ‖∑ m ∈ Icc 1 H', tildeχ (a + m)‖ ^ 2 ≤ C_bd) := by
  have hqpos : 0 < q := NeZero.pos q
  by_cases hq1 : q = 1
  · subst hq1
    let H₀ := max 4 (⌈C_bd⌉₊ + 2)
    refine ⟨H₀, le_max_left _ _, fun H hH => ⟨2, le_rfl, fun k _ χ _ tildeχ _ htilde_cop hle => ?_⟩⟩
    have htilde1 : ∀ n, 1 ≤ n → tildeχ n = 1 := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn1
        by_cases h1 : n = 1
        · subst h1; exact map_one tildeχ
        · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd h1
          obtain ⟨r, rfl⟩ := hpdvd
          have hr1 : 1 ≤ r := by
            by_contra h0; push Not at h0
            have : r = 0 := by omega
            subst this; simp at hn1
          have hp1 : ¬ p ∣ 1 := by intro h; have := Nat.le_of_dvd (by norm_num) h; have := hp.two_le; omega
          have hχ1 : χ (p : ZMod 1) = 1 := by
            have : (p : ZMod 1) = 1 := Subsingleton.elim _ _
            rw [this, map_one]
          rw [map_mul, htilde_cop p hp hp1, hχ1, one_mul, ih r (by have := hp.two_le; nlinarith) hr1]
    have hgood1 : goodClasses 1 k H = {1} := by
      ext a
      simp only [goodClasses, mem_filter, mem_Icc, one_pow, Finset.mem_singleton]
      constructor
      · intro h; omega
      · rintro rfl
        refine ⟨⟨le_rfl, le_rfl⟩, fun p hp hpdvd _ _ => ?_⟩
        have := Nat.le_of_dvd (by norm_num) hpdvd; have := hp.two_le; omega
    rw [hgood1, one_pow, Nat.cast_one, div_one, one_mul, Finset.sum_singleton] at hle
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hlb : (H : ℝ) ^ 2 ≤ (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H),
        ‖∑ m ∈ Icc 1 H', tildeχ (1 + m)‖ ^ 2 := by
      have hterm : ∀ H' ∈ Ioc H (2 * H), (H : ℝ) ^ 2 ≤ ‖∑ m ∈ Icc 1 H', tildeχ (1 + m)‖ ^ 2 := by
        intro H' hH'
        rw [mem_Ioc] at hH'
        have hsum : ∑ m ∈ Icc 1 H', tildeχ (1 + m) = (H' : ℂ) := by
          have : ∑ m ∈ Icc 1 H', tildeχ (1 + m) = ∑ _m ∈ Icc 1 H', (1 : ℂ) :=
            sum_congr rfl fun m _ => htilde1 (1 + m) (by omega)
          rw [this, sum_const, Nat.card_Icc, show H' + 1 - 1 = H' by omega, nsmul_eq_mul, mul_one]
        rw [hsum, Complex.norm_natCast]
        have : (H : ℝ) ≤ (H' : ℝ) := by exact_mod_cast hH'.1.le
        nlinarith
      calc (H : ℝ) ^ 2 = (1 / (H : ℝ)) * ((H : ℝ) * (H : ℝ) ^ 2) := by field_simp [hHpos.ne']
        _ = (1 / (H : ℝ)) * ∑ _H' ∈ Ioc H (2 * H), (H : ℝ) ^ 2 := by
            rw [sum_const, Nat.card_Ioc, show 2 * H - H = H by omega, nsmul_eq_mul]
        _ ≤ (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖∑ m ∈ Icc 1 H', tildeχ (1 + m)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
    have hH_ge : C_bd + 1 ≤ (H : ℝ) := by
      have h1 : ⌈C_bd⌉₊ + 2 ≤ H := le_trans (le_max_right _ _) hH
      have h2 : C_bd ≤ (⌈C_bd⌉₊ : ℝ) := Nat.le_ceil C_bd
      have h3 : ((⌈C_bd⌉₊ + 2 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast h1
      push_cast at h3; linarith
    nlinarith
  have hq2 : 2 ≤ q := by omega
  let L : ℕ := ⌈32 * (q : ℝ) * (C_bd + 1)⌉₊ + 4
  let H₀ : ℕ := max 4 (q ^ (2 * L) + 4)
  refine ⟨H₀, le_max_left _ _, fun H hH => ?_⟩
  let k₀ : ℕ := max (2 * L + 10) (Nat.clog 2 (64 * H ^ 3 * q + 10))
  refine ⟨k₀, by dsimp [k₀]; omega, fun k hk χ hprim tildeχ htilde_norm htilde_cop hle => ?_⟩
  have hk2 : 2 ≤ k := by dsimp [k₀] at hk; omega
  have hH4 : 4 ≤ H := le_trans (le_max_left _ _) hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hqk_pos : (0 : ℝ) < ((q ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hqpos k
  have hgood_bound :
      ∑ a ∈ goodClasses q k H, (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H),
        ‖∑ m ∈ Icc 1 H', tildeχ (a + m)‖ ^ 2 ≤ C_bd * ((q ^ k : ℕ) : ℝ) := by
    rwa [one_div_mul_eq_div, div_le_iff₀ hqk_pos] at hle
  let Sd : ℕ → ℕ → ℕ → ℂ := fun d a H' =>
    ∑ m ∈ (Icc 1 H').filter (fun m : ℕ => d ∣ a + m), χ (((a + m) / d : ℕ) : ZMod q)
  let Sfull : ℕ → ℕ → ℂ := fun a H' =>
    ∑ d ∈ (q ^ (k - 1)).divisors, tildeχ d * Sd d a H'
  have hSfull_swap : ∀ a H', Sfull a H' = ∑ m ∈ Icc 1 H',
      ∑ d ∈ (q ^ (k - 1)).divisors,
        if d ∣ a + m then tildeχ d * χ (((a + m) / d : ℕ) : ZMod q) else 0 := by
    intro a H'
    dsimp [Sfull, Sd]
    have h1 : ∀ d ∈ (q ^ (k - 1)).divisors,
        tildeχ d * ∑ m ∈ (Icc 1 H').filter (fun m : ℕ => d ∣ a + m),
          χ (((a + m) / d : ℕ) : ZMod q) =
        ∑ m ∈ Icc 1 H', if d ∣ a + m then tildeχ d * χ (((a + m) / d : ℕ) : ZMod q) else 0 := by
      intro d _
      rw [mul_sum, sum_filter]
    rw [sum_congr rfl h1, sum_comm]
  have hSfull_other_zero : ∀ (a m d : ℕ), 1 ≤ m → d ∈ (q ^ (k - 1)).divisors →
      d ≠ Nat.gcd (a + m) (q ^ k) →
      (if d ∣ a + m then tildeχ d * χ (((a + m) / d : ℕ) : ZMod q) else 0) = 0 := by
    intro a m d hm1 hd hdne
    by_cases hdvd : d ∣ a + m
    · rw [if_pos hdvd]
      let d0 := Nat.gcd (a + m) (q ^ k)
      have hd_dvd_qk1 : d ∣ q ^ (k - 1) := (Nat.mem_divisors.mp hd).1
      have hd_dvd_qk : d ∣ q ^ k := hd_dvd_qk1.trans (pow_dvd_pow q (by omega))
      have hd_dvd_d0 : d ∣ d0 := Nat.dvd_gcd hdvd hd_dvd_qk
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_qk (pow_pos hqpos _)
      have hd0_pos : 0 < d0 := Nat.gcd_pos_of_pos_left _ (by omega)
      have hlt : d < d0 := lt_of_le_of_ne (Nat.le_of_dvd hd0_pos hd_dvd_d0) hdne
      have hq_ne1 : d0 / d ≠ 1 := by
        have : d * (d0 / d) = d0 := Nat.mul_div_cancel' hd_dvd_d0
        intro h1; rw [h1, mul_one] at this; omega
      obtain ⟨p, hp, hp_div⟩ := Nat.exists_prime_and_dvd hq_ne1
      have hp_q : p ∣ q := hp.dvd_of_dvd_pow ((hp_div.trans (Nat.div_dvd_of_dvd hd_dvd_d0)).trans (Nat.gcd_dvd_right _ _))
      have hp_amd : p ∣ (a + m) / d := by
        obtain ⟨c, hc⟩ := Nat.gcd_dvd_left (a + m) (q ^ k)
        obtain ⟨e, he⟩ := hd_dvd_d0
        dsimp only [d0] at he
        have h1 : d0 / d ∣ (a + m) / d := ⟨c, by
          have h2 : a + m = d * (e * c) := by rw [hc, he]; ring
          have h3 : (a + m) / d = e * c := by rw [h2, Nat.mul_div_cancel_left _ hd_pos]
          have h4 : d0 / d = e := by dsimp [d0]; rw [he, Nat.mul_div_cancel_left _ hd_pos]
          rw [h3, h4]⟩
        exact hp_div.trans h1
      have hnonunit : ¬ IsUnit (((a + m) / d : ℕ) : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have := Nat.dvd_gcd hp_amd hp_q
        rw [hcop.gcd_eq_one] at this
        have := Nat.le_of_dvd (by norm_num) this; have := hp.two_le; omega
      rw [MulChar.map_nonunit _ hnonunit, mul_zero]
    · rw [if_neg hdvd]
  have hSfull_good : ∀ a ∈ goodClasses q k H, ∀ H' ∈ Ioc H (2 * H),
      Sfull a H' = ∑ m ∈ Icc 1 H', tildeχ (a + m) := by
    intro a ha H' hH'
    have hgood : isGoodRes q k H a := (mem_filter.mp ha).2
    rw [mem_Ioc] at hH'
    rw [hSfull_swap a H']
    refine sum_congr rfl fun m hm => ?_
    have hm1 := (mem_Icc.mp hm).1
    have hm2H : m ∈ Icc 1 (2 * H) := mem_Icc.mpr ⟨hm1, (mem_Icc.mp hm).2.trans hH'.2⟩
    obtain ⟨hd0_dvd, hfac⟩ := tildeChi_good_factor hk2 χ tildeχ htilde_cop hgood hm2H
    let d0 := Nat.gcd (a + m) (q ^ k)
    have hd0_mem : d0 ∈ (q ^ (k - 1)).divisors := Nat.mem_divisors.mpr ⟨hd0_dvd, (pow_pos hqpos _).ne'⟩
    rw [sum_eq_single d0 (fun d hd hdne => hSfull_other_zero a m d hm1 hd hdne) (fun h => (h hd0_mem).elim)]
    rw [if_pos (Nat.gcd_dvd_left _ _), ← hfac]
  have hSfull_triv : ∀ a H', H' ∈ Ioc H (2 * H) → ‖Sfull a H'‖ ≤ 2 * (H : ℝ) := by
    intro a H' hH'
    rw [mem_Ioc] at hH'
    rw [hSfull_swap a H']
    have hper_m : ∀ m ∈ Icc 1 H',
        ‖∑ d ∈ (q ^ (k - 1)).divisors,
          if d ∣ a + m then tildeχ d * χ (((a + m) / d : ℕ) : ZMod q) else 0‖ ≤ 1 := by
      intro m hm
      have hm1 := (mem_Icc.mp hm).1
      let d0 := Nat.gcd (a + m) (q ^ k)
      by_cases hd0_mem : d0 ∈ (q ^ (k - 1)).divisors
      · rw [sum_eq_single d0 (fun d hd hdne => hSfull_other_zero a m d hm1 hd hdne)
          (fun h => (h hd0_mem).elim), if_pos (Nat.gcd_dvd_left _ _),
          norm_mul, htilde_norm d0 (Nat.gcd_pos_of_pos_left _ (by omega)), one_mul]
        exact granville_norm_le_one χ _
      · have hzero : ∑ d ∈ (q ^ (k - 1)).divisors,
            (if d ∣ a + m then tildeχ d * χ (((a + m) / d : ℕ) : ZMod q) else 0) = 0 :=
          sum_eq_zero fun d hd => hSfull_other_zero a m d hm1 hd (fun heq => hd0_mem (by dsimp [d0]; rwa [← heq]))
        rw [hzero, norm_zero]; norm_num
    calc ‖∑ m ∈ Icc 1 H', ∑ d ∈ (q ^ (k - 1)).divisors,
            if d ∣ a + m then tildeχ d * χ (((a + m) / d : ℕ) : ZMod q) else 0‖
        ≤ ∑ m ∈ Icc 1 H', ‖∑ d ∈ (q ^ (k - 1)).divisors,
            if d ∣ a + m then tildeχ d * χ (((a + m) / d : ℕ) : ZMod q) else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Icc 1 H', (1 : ℝ) := sum_le_sum hper_m
      _ = (H' : ℝ) := by simp [Nat.card_Icc, show H' + 1 - 1 = H' by omega]
      _ ≤ 2 * (H : ℝ) := by exact_mod_cast hH'.2
  have hbad_card := granville_badSet_card_le (k := k) (H := H) hqpos
  have hfull_bound :
      (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H),
        ∑ a ∈ Icc 1 (q ^ k), ‖Sfull a H'‖ ^ 2 ≤ (C_bd + 1) * ((q ^ k : ℕ) : ℝ) := by
    have hsplit : ∑ a ∈ Icc 1 (q ^ k),
        (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖Sfull a H'‖ ^ 2 =
        (∑ a ∈ goodClasses q k H, (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖Sfull a H'‖ ^ 2) +
        (∑ a ∈ (Icc 1 (q ^ k)).filter (fun a : ℕ => ¬ isGoodRes q k H a),
          (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖Sfull a H'‖ ^ 2) :=
      (sum_filter_add_sum_filter_not (Icc 1 (q ^ k)) (fun a => isGoodRes q k H a) _).symm
    have hgood_eq : ∑ a ∈ goodClasses q k H,
        (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖Sfull a H'‖ ^ 2 ≤ C_bd * ((q ^ k : ℕ) : ℝ) := by
      have heq : ∑ a ∈ goodClasses q k H,
          (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖Sfull a H'‖ ^ 2 =
          ∑ a ∈ goodClasses q k H,
          (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖∑ m ∈ Icc 1 H', tildeχ (a + m)‖ ^ 2 :=
        sum_congr rfl fun a ha => congrArg ((1 / (H : ℝ)) * ·)
          (sum_congr rfl fun H' hH' => by rw [hSfull_good a ha H' hH'])
      rw [heq]; exact hgood_bound
    have hbad_bound : ∑ a ∈ (Icc 1 (q ^ k)).filter (fun a : ℕ => ¬ isGoodRes q k H a),
        (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖Sfull a H'‖ ^ 2 ≤ ((q ^ k : ℕ) : ℝ) := by
      have hterm : ∀ a ∈ (Icc 1 (q ^ k)).filter (fun a : ℕ => ¬ isGoodRes q k H a),
          (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖Sfull a H'‖ ^ 2 ≤ 4 * (H : ℝ) ^ 2 := by
        intro a _
        calc (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖Sfull a H'‖ ^ 2
            ≤ (1 / (H : ℝ)) * ∑ _H' ∈ Ioc H (2 * H), (4 * (H : ℝ) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun H' hH' => ?_) (by positivity)
              have h1 := hSfull_triv a H' hH'
              nlinarith [norm_nonneg (Sfull a H')]
          _ = (1 / (H : ℝ)) * ((H : ℝ) * (4 * (H : ℝ) ^ 2)) := by
              rw [sum_const, Nat.card_Ioc, show 2 * H - H = H by omega, nsmul_eq_mul]
          _ = 4 * (H : ℝ) ^ 2 := by field_simp [hHpos.ne']
      have h2k_ge : 8 * (H : ℝ) ^ 3 * (q : ℝ) ≤ (2 : ℝ) ^ k := by
        have hk_clog : Nat.clog 2 (64 * H ^ 3 * q + 10) ≤ k := le_trans (le_max_right _ _) hk
        have h1 : 64 * H ^ 3 * q + 10 ≤ 2 ^ k :=
          (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) hk_clog)
        have h1R : (64 * (H : ℝ) ^ 3 * (q : ℝ) + 10) ≤ (2 : ℝ) ^ k := by exact_mod_cast h1
        have hnn : 0 ≤ (H : ℝ) ^ 3 * (q : ℝ) := by positivity
        linarith
      calc ∑ a ∈ (Icc 1 (q ^ k)).filter (fun a : ℕ => ¬ isGoodRes q k H a),
            (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖Sfull a H'‖ ^ 2
          ≤ (((Icc 1 (q ^ k)).filter (fun a : ℕ => ¬ isGoodRes q k H a)).card : ℝ) * (4 * (H : ℝ) ^ 2) := by
            calc _ ≤ ∑ _a ∈ (Icc 1 (q ^ k)).filter (fun a : ℕ => ¬ isGoodRes q k H a), (4 * (H : ℝ) ^ 2) :=
                  sum_le_sum hterm
              _ = _ := by simp
        _ ≤ ((2 * (H : ℝ) * (q : ℝ)) * (((q ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ k))) * (4 * (H : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hbad_card (by positivity)
        _ = (8 * (H : ℝ) ^ 3 * (q : ℝ) / (2 : ℝ) ^ k) * ((q ^ k : ℕ) : ℝ) := by ring
        _ ≤ 1 * ((q ^ k : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hqk_pos.le
            rw [div_le_one (by positivity)]
            exact h2k_ge
        _ = ((q ^ k : ℕ) : ℝ) := one_mul _
    have hcomm : (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ∑ a ∈ Icc 1 (q ^ k), ‖Sfull a H'‖ ^ 2 =
        ∑ a ∈ Icc 1 (q ^ k), (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖Sfull a H'‖ ^ 2 := by
      rw [sum_comm, mul_sum]
    rw [hcomm, hsplit]; linarith
  have hdiag_eq : ∀ H' : ℕ,
      ∑ a ∈ Icc 1 (q ^ k), ‖Sfull a H'‖ ^ 2 =
      ∑ d ∈ (q ^ (k - 1)).divisors, ∑ a ∈ Icc 1 (q ^ k), ‖Sd d a H'‖ ^ 2 :=
    fun H' => granville_Sfull_diag_eq hq2 hk2 χ hprim tildeχ htilde_norm
  have hqi_bound : ∀ i ∈ Finset.range L, q ^ i ≤ H / 2 := by
    intro i hi
    rw [mem_range] at hi
    have hH_big : q ^ (2 * L) + 4 ≤ H := le_trans (le_max_right _ _) hH
    have hpow_le : 2 * q ^ i ≤ q ^ (2 * L) := by
      have h1 : q ^ i * q ≤ q ^ (2 * L) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right hqpos (by omega)
      calc 2 * q ^ i = q ^ i * 2 := by ring
        _ ≤ q ^ i * q := Nat.mul_le_mul_left _ hq2
        _ ≤ q ^ (2 * L) := h1
    omega
  have hqi_dvd : ∀ i ∈ Finset.range L, q ^ i ∈ (q ^ (k - 1)).divisors := by
    intro i hi
    rw [mem_range] at hi
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow q (by dsimp [k₀] at hk; omega), (pow_pos hqpos _).ne'⟩
  have hsub_L : ∑ i ∈ Finset.range L,
      (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H),
        ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a H'‖ ^ 2 ≤ (C_bd + 1) * ((q ^ k : ℕ) : ℝ) := by
    have h1 : ∀ H' ∈ Ioc H (2 * H),
        ∑ i ∈ Finset.range L, ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a H'‖ ^ 2 ≤
          ∑ a ∈ Icc 1 (q ^ k), ‖Sfull a H'‖ ^ 2 := by
      intro H' _
      rw [hdiag_eq H']
      have himg : ∑ i ∈ Finset.range L, ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a H'‖ ^ 2 =
          ∑ d ∈ (Finset.range L).image (fun i : ℕ => q ^ i), ∑ a ∈ Icc 1 (q ^ k), ‖Sd d a H'‖ ^ 2 := by
        symm; exact sum_image fun _ _ _ _ heq => Nat.pow_right_injective (by omega : 2 ≤ q) heq
      rw [himg]
      refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_)
        (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
      exact hqi_dvd i hi
    calc ∑ i ∈ Finset.range L, (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H),
            ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a H'‖ ^ 2
        = (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H),
            ∑ i ∈ Finset.range L, ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a H'‖ ^ 2 := by
          rw [← mul_sum, sum_comm]
      _ ≤ (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H),
            ∑ a ∈ Icc 1 (q ^ k), ‖Sfull a H'‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum h1) (by positivity)
      _ ≤ (C_bd + 1) * ((q ^ k : ℕ) : ℝ) := hfull_bound
  let Ihalf := Ioc H (H + H / 2)
  have hIhalf_card : (H / 2 : ℕ) = Ihalf.card := by dsimp [Ihalf]; rw [Nat.card_Ioc]; omega
  have hIhalf_pos : 1 ≤ Ihalf.card := by omega
  have hdiff_avg :
      ∑ H' ∈ Ihalf, ∑ i ∈ Finset.range L, ∑ a ∈ Icc 1 (q ^ k),
        ‖Sd (q ^ i) a (H' + q ^ i) - Sd (q ^ i) a H'‖ ^ 2 ≤
      4 * (H : ℝ) * (C_bd + 1) * ((q ^ k : ℕ) : ℝ) := by
    have hper_i : ∀ i ∈ Finset.range L,
        ∑ H' ∈ Ihalf, ∑ a ∈ Icc 1 (q ^ k),
          ‖Sd (q ^ i) a (H' + q ^ i) - Sd (q ^ i) a H'‖ ^ 2 ≤
        4 * ∑ H' ∈ Ioc H (2 * H), ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a H'‖ ^ 2 := by
      intro i hi
      have hqi := hqi_bound i hi
      have h1 : ∑ H' ∈ Ihalf, ∑ a ∈ Icc 1 (q ^ k),
            ‖Sd (q ^ i) a (H' + q ^ i) - Sd (q ^ i) a H'‖ ^ 2 ≤
          2 * (∑ H' ∈ Ihalf, ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a (H' + q ^ i)‖ ^ 2) +
          2 * (∑ H' ∈ Ihalf, ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a H'‖ ^ 2) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun H' _ => ?_
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun a _ => ?_
        have htri := norm_sub_le (Sd (q ^ i) a (H' + q ^ i)) (Sd (q ^ i) a H')
        nlinarith [sq_nonneg (‖Sd (q ^ i) a (H' + q ^ i)‖ - ‖Sd (q ^ i) a H'‖),
          norm_nonneg (Sd (q ^ i) a (H' + q ^ i) - Sd (q ^ i) a H')]
      have hsub1 : ∑ H' ∈ Ihalf, ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a H'‖ ^ 2 ≤
          ∑ H' ∈ Ioc H (2 * H), ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a H'‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (by omega))
          (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      have hsub2 : ∑ H' ∈ Ihalf, ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a (H' + q ^ i)‖ ^ 2 ≤
          ∑ H' ∈ Ioc H (2 * H), ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a H'‖ ^ 2 := by
        have himg : ∑ H' ∈ Ihalf, ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a (H' + q ^ i)‖ ^ 2 =
            ∑ H'' ∈ Ihalf.image (fun H' => H' + q ^ i), ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a H''‖ ^ 2 := by
          symm; exact sum_image (fun _ _ _ _ h => by omega)
        rw [himg]
        refine sum_le_sum_of_subset_of_nonneg (fun H'' hH'' => ?_)
          (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        rcases Finset.mem_image.mp hH'' with ⟨H', hH', rfl⟩
        rw [mem_Ioc] at hH' ⊢; omega
      linarith
    rw [sum_comm]
    calc ∑ i ∈ Finset.range L, ∑ H' ∈ Ihalf, ∑ a ∈ Icc 1 (q ^ k),
            ‖Sd (q ^ i) a (H' + q ^ i) - Sd (q ^ i) a H'‖ ^ 2
        ≤ ∑ i ∈ Finset.range L, 4 * ∑ H' ∈ Ioc H (2 * H),
            ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a H'‖ ^ 2 := sum_le_sum hper_i
      _ = 4 * (H : ℝ) * ∑ i ∈ Finset.range L, (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H),
            ∑ a ∈ Icc 1 (q ^ k), ‖Sd (q ^ i) a H'‖ ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun _ _ => by field_simp [hHpos.ne']
      _ ≤ 4 * (H : ℝ) * ((C_bd + 1) * ((q ^ k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsub_L (by positivity)
      _ = 4 * (H : ℝ) * (C_bd + 1) * ((q ^ k : ℕ) : ℝ) := by ring
  have hex_H' : ∃ H0' ∈ Ihalf,
      ∑ i ∈ Finset.range L, ∑ a ∈ Icc 1 (q ^ k),
        ‖Sd (q ^ i) a (H0' + q ^ i) - Sd (q ^ i) a H0'‖ ^ 2 ≤
      16 * (C_bd + 1) * ((q ^ k : ℕ) : ℝ) := by
    by_contra hall; push Not at hall
    have hgt : (Ihalf.card : ℝ) * (16 * (C_bd + 1) * ((q ^ k : ℕ) : ℝ)) <
        ∑ H' ∈ Ihalf, ∑ i ∈ Finset.range L, ∑ a ∈ Icc 1 (q ^ k),
          ‖Sd (q ^ i) a (H' + q ^ i) - Sd (q ^ i) a H'‖ ^ 2 := by
      calc (Ihalf.card : ℝ) * (16 * (C_bd + 1) * ((q ^ k : ℕ) : ℝ))
          = ∑ _H' ∈ Ihalf, (16 * (C_bd + 1) * ((q ^ k : ℕ) : ℝ)) := by simp
        _ < _ := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hall
    have hcard_ge : (H : ℝ) / 4 ≤ (Ihalf.card : ℝ) := by
      have : H ≤ 4 * Ihalf.card := by omega
      have hR : (H : ℝ) ≤ 4 * (Ihalf.card : ℝ) := by exact_mod_cast this
      linarith
    have hnn : 0 ≤ 16 * (C_bd + 1) * ((q ^ k : ℕ) : ℝ) := by positivity
    have hcmp : 4 * (H : ℝ) * (C_bd + 1) * ((q ^ k : ℕ) : ℝ) ≤
        (Ihalf.card : ℝ) * (16 * (C_bd + 1) * ((q ^ k : ℕ) : ℝ)) := by nlinarith
    linarith
  obtain ⟨H0', _, hH0'_le⟩ := hex_H'
  have hsum_L : (L : ℝ) * (((q ^ k : ℕ) : ℝ) / (2 * (q : ℝ))) ≤ 16 * (C_bd + 1) * ((q ^ k : ℕ) : ℝ) := by
    calc (L : ℝ) * (((q ^ k : ℕ) : ℝ) / (2 * (q : ℝ)))
        = ∑ _i ∈ Finset.range L, (((q ^ k : ℕ) : ℝ) / (2 * (q : ℝ))) := by simp
      _ ≤ ∑ i ∈ Finset.range L, ∑ a ∈ Icc 1 (q ^ k),
            ‖Sd (q ^ i) a (H0' + q ^ i) - Sd (q ^ i) a H0'‖ ^ 2 := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_range] at hi
          exact granville_single_i_lower (k := k) (i := i) (H0' := H0') hqpos
            (by dsimp [k₀] at hk; omega) χ
      _ ≤ 16 * (C_bd + 1) * ((q ^ k : ℕ) : ℝ) := hH0'_le
  have hL_le : (L : ℝ) ≤ 32 * (q : ℝ) * (C_bd + 1) := by
    have h1 : (L : ℝ) / (2 * (q : ℝ)) ≤ 16 * (C_bd + 1) := by
      have hmul : ((L : ℝ) / (2 * (q : ℝ))) * ((q ^ k : ℕ) : ℝ) ≤ (16 * (C_bd + 1)) * ((q ^ k : ℕ) : ℝ) := by
        linarith [show (L : ℝ) * (((q ^ k : ℕ) : ℝ) / (2 * (q : ℝ))) = ((L : ℝ) / (2 * (q : ℝ))) * ((q ^ k : ℕ) : ℝ) by ring]
      exact le_of_mul_le_mul_right hmul hqk_pos
    have h2q : (0 : ℝ) < 2 * (q : ℝ) := by positivity
    rw [div_le_iff₀ h2q] at h1
    linarith
  have hL_gt : 32 * (q : ℝ) * (C_bd + 1) < (L : ℝ) := by
    dsimp [L]; push_cast; linarith [Nat.le_ceil (32 * (q : ℝ) * (C_bd + 1))]
  linarith
end

section
open scoped BigOperators Topology
open Filter MeasureTheory
open Classical
lemma sum_Icc_shift_eq (f : ℕ → ℂ) (n H' : ℕ) :
    ∑ m ∈ Icc 1 H', f (n + m) =
      (∑ k ∈ Icc 1 (n + H'), f k) - ∑ k ∈ Icc 1 n, f k := by
  have hsplit : Icc 1 (n + H') =
      Icc 1 n ∪ (Icc 1 H').map (addLeftEmbedding n) := by
    ext k
    simp only [mem_Icc, mem_union, Finset.mem_map, addLeftEmbedding_apply]
    constructor
    · intro ⟨hk1, hk2⟩
      by_cases hkn : k ≤ n
      · exact Or.inl ⟨hk1, hkn⟩
      · exact Or.inr ⟨k - n, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> omega
  have hdisj : Disjoint (Icc 1 n) ((Icc 1 H').map (addLeftEmbedding n)) := by
    rw [disjoint_left]
    intro k hk1 hk2
    simp only [mem_Icc, Finset.mem_map, addLeftEmbedding_apply] at hk1 hk2
    rcases hk2 with ⟨m, ⟨hm1, _⟩, rfl⟩; omega
  rw [hsplit, sum_union hdisj, sum_map]
  simp only [addLeftEmbedding_apply, add_sub_cancel_left]
lemma tsum_nat_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    exact h1.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> [positivity; exact le_rfl])
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ^ (-σ) ≤ (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) / (σ - 1) := by
    intro k hk
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show k = (k - 1) + 1 by omega)
    have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by linarith
    have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - σ)) (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
      fun x hx => (Real.continuousAt_rpow_const x (1 - σ) (Or.inl (lt_of_lt_of_le hk1_pos hx.1).ne')).continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (1 - σ)) ((1 - σ) * x ^ (-σ)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hk1_pos hx.1.le
      have h := Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hxpos.ne')
      convert h using 1; ring
    obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (1 - σ))
      (fun x => (1 - σ) * x ^ (-σ)) hlt hcont hdiff
    have hden : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by linarith
    rw [hden, div_one] at hslope
    have hge : (k : ℝ) ^ (-σ) ≤ c ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk1_pos hc1.le) hc2.le (by linarith)
    rw [le_div_iff₀ (by linarith : 0 < σ - 1)]
    nlinarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) ≤
      1 + 1 / (σ - 1) := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp; positivity
    have hsplit : ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
        1 + ∑ k ∈ Icc 2 N, (k : ℝ) ^ (-σ) := by
      have h1 : Finset.range (N + 1) = insert 0 (insert 1 (Icc 2 N)) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [h1, sum_insert (by simp), sum_insert (by simp)]
      simp only [↓reduceIte, one_ne_zero, Nat.cast_one, Real.one_rpow, zero_add]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
      simp [hk0]
    rw [hsplit]
    have htele_sum : ∑ k ∈ Icc 2 N, (k : ℝ) ^ (-σ) ≤ 1 / (σ - 1) := by
      by_cases hN2 : N < 2
      · have hemp : Icc 2 N = ∅ := Icc_eq_empty (by omega)
        rw [hemp, sum_empty]; positivity
      push Not at hN2
      calc ∑ k ∈ Icc 2 N, (k : ℝ) ^ (-σ)
          ≤ ∑ k ∈ Icc 2 N, (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) / (σ - 1) :=
            sum_le_sum fun k hk => hstep k (mem_Icc.mp hk).1
        _ = (∑ k ∈ Icc 2 N, (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ))) / (σ - 1) := by
            rw [sum_div]
        _ = (1 - (N : ℝ) ^ (1 - σ)) / (σ - 1) := by
            congr 1
            have htel : ∀ M : ℕ, 2 ≤ M →
                ∑ k ∈ Icc 2 M, (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) =
                  1 - (M : ℝ) ^ (1 - σ) := by
              intro M hM
              induction M, hM using Nat.le_induction with
              | base => simp
              | succ m hm ih =>
                have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
                  ext j; simp only [mem_Icc, mem_insert]; omega
                rw [hIcc, sum_insert (by simp), ih]
                simp only [Nat.add_sub_cancel]; ring
            exact htel N hN2
        _ ≤ 1 / (σ - 1) := by
            apply div_le_div_of_nonneg_right _ (by linarith)
            linarith [Real.rpow_nonneg (Nat.cast_nonneg N) (1 - σ)]
    linarith
  have ht := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto ht (Eventually.of_forall hpart)
noncomputable def buildCMul (v : ℕ → ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p a => (v p) ^ a
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · subst hm; simp
    by_cases hn : n = 0
    · subst hn; simp
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [hm, hn, hmn, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
lemma buildCMul_prime (v : ℕ → ℂ) {p : ℕ} (hp : p.Prime) : buildCMul v p = v p := by
  simp only [buildCMul, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hp.ne_zero, ↓reduceIte,
    hp.factorization]
  rw [Finsupp.prod_single_index (h := fun q a => (v q) ^ a) (pow_zero _), pow_one]
lemma buildCMul_norm_eq_one (v : ℕ → ℂ) (hv : ∀ p, p.Prime → ‖v p‖ = 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖buildCMul v n‖ = 1 := by
  have hn0 : n ≠ 0 := by omega
  simp only [buildCMul, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hn0, ↓reduceIte,
    Finsupp.prod, norm_prod]
  refine prod_eq_one fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
  rw [norm_pow, hv p hpp, one_pow]
lemma cmul_eq_of_prime_eq {f₁ f₂ : ℕ →*₀ ℂ}
    (hprime : ∀ p : ℕ, p.Prime → f₁ p = f₂ p) {n : ℕ} (hn : 1 ≤ n) :
    f₁ n = f₂ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; simp [map_one]
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd h1
      rcases hpdvd with ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by
        by_contra hm0; have : m = 0 := by omega
        subst this; simp at hn
      have hmlt : m < p * m := lt_mul_of_one_lt_left (by omega) hp.one_lt
      rw [map_mul, map_mul, hprime p hp, ih m hmlt hm1]
lemma nonprincipal_dirichletL_le {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r) (hψ : ψ ≠ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod r) * Complex.ofReal ((n : ℝ) ^ (-σ))‖ ≤ (r : ℝ) := by
  have hrpos : 0 < r := NeZero.pos r
  have hsum_zmod : ∑ x : ZMod r, ψ x = 0 := by
    have hex : ∃ u : (ZMod r)ˣ, ψ (u : ZMod r) ≠ 1 := by
      by_contra hall; push Not at hall
      apply hψ; ext u
      rw [hall u, MulChar.one_apply u.isUnit]
    rcases hex with ⟨u, hu⟩
    let mulU : ZMod r ≃ ZMod r :=
      ⟨fun x => (u : ZMod r) * x, fun x => ((u⁻¹ : (ZMod r)ˣ) : ZMod r) * x,
       fun x => by simp [← mul_assoc], fun x => by simp [← mul_assoc]⟩
    have hmul : ψ (u : ZMod r) * ∑ x : ZMod r, ψ x = ∑ x : ZMod r, ψ x := by
      rw [mul_sum]
      calc ∑ x : ZMod r, ψ (u : ZMod r) * ψ x
          = ∑ x : ZMod r, ψ ((u : ZMod r) * x) := sum_congr rfl fun x _ => (map_mul ψ _ _).symm
        _ = ∑ x : ZMod r, ψ x := Fintype.sum_equiv mulU _ _ fun _ => rfl
    have hzero : (ψ (u : ZMod r) - 1) * ∑ x : ZMod r, ψ x = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hu)
  have hsum_block : ∀ a : ℕ, ∑ m ∈ Icc 1 r, ψ ((a + m : ℕ) : ZMod r) = 0 := by
    intro a
    let e : Fin r ≃ ZMod r := ZMod.finEquiv r
    have hbij : ∑ m ∈ Icc 1 r, ψ ((a + m : ℕ) : ZMod r) = ∑ x : ZMod r, ψ ((a : ZMod r) + x) := by
      calc ∑ m ∈ Icc 1 r, ψ ((a + m : ℕ) : ZMod r)
          = ∑ m ∈ Finset.range r, ψ ((a : ZMod r) + ((m + 1 : ℕ) : ZMod r)) := by
            refine sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
            · intro m hm; simp only [mem_Icc] at hm; simp only [mem_range]; omega
            · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_coe, mem_Icc] at hm₁ hm₂; dsimp at h; omega
            · intro m hm; simp only [Finset.mem_coe, mem_range] at hm
              exact ⟨m + 1, Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
            · intro m hm; simp only [mem_Icc] at hm
              have : m - 1 + 1 = m := by omega
              rw [this, Nat.cast_add]
        _ = ∑ i : Fin r, ψ ((a : ZMod r) + ((i.1 + 1 : ℕ) : ZMod r)) :=
            (Fin.sum_univ_eq_sum_range _ r).symm
        _ = ∑ x : ZMod r, ψ ((a : ZMod r) + (x + 1)) := by
            let eFin : Fin r ≃ ZMod r :=
              ⟨fun i => (i.1 : ZMod r), fun x => ⟨x.val, x.val_lt⟩,
               fun i => Fin.ext (ZMod.val_natCast_of_lt i.2),
               fun x => ZMod.natCast_zmod_val x⟩
            refine Fintype.sum_equiv eFin _ _ fun i => ?_
            simp only [Nat.cast_add, Nat.cast_one, eFin, Equiv.coe_fn_mk]
        _ = ∑ x : ZMod r, ψ ((a : ZMod r) + x) :=
            Fintype.sum_equiv (Equiv.addRight (1 : ZMod r)) _ _ fun _ => rfl
    rw [hbij]
    have hshift : ∑ x : ZMod r, ψ ((a : ZMod r) + x) = ∑ x : ZMod r, ψ x :=
      Fintype.sum_equiv (Equiv.addLeft (a : ZMod r)) _ _ fun _ => rfl
    rw [hshift, hsum_zmod]
  have hpart_bd : ∀ M : ℕ, ‖∑ n ∈ Icc 1 M, ψ (n : ZMod r)‖ ≤ (r : ℝ) := by
    intro M
    have hdiv : ∀ q' t : ℕ, t < r →
        ∑ n ∈ Icc 1 (q' * r + t), ψ (n : ZMod r) =
          ∑ m ∈ Icc 1 t, ψ ((q' * r + m : ℕ) : ZMod r) := by
      intro q' t _
      induction q' with
      | zero => simp
      | succ k ih =>
        have hsplit : Icc 1 ((k + 1) * r + t) =
            Icc 1 (k * r + t) ∪ (Icc 1 r).map (addLeftEmbedding (k * r + t)) := by
          ext j; simp only [mem_Icc, mem_union, Finset.mem_map, addLeftEmbedding_apply]
          constructor
          · intro ⟨hj1, hj2⟩
            by_cases hle : j ≤ k * r + t
            · exact Or.inl ⟨hj1, hle⟩
            · exact Or.inr ⟨j - (k * r + t), ⟨by omega, Nat.sub_le_iff_le_add.mpr (by nlinarith)⟩, by omega⟩
          · rintro (⟨h1, h2⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩)
            · exact ⟨h1, by nlinarith⟩
            · exact ⟨by omega, by nlinarith⟩
        have hdisj : Disjoint (Icc 1 (k * r + t)) ((Icc 1 r).map (addLeftEmbedding (k * r + t))) := by
          rw [disjoint_left]; intro j hj1 hj2
          simp only [mem_Icc, Finset.mem_map, addLeftEmbedding_apply] at hj1 hj2
          rcases hj2 with ⟨m, ⟨hm1, _⟩, rfl⟩; omega
        rw [hsplit, sum_union hdisj, sum_map, ih]
        simp only [addLeftEmbedding_apply]
        rw [hsum_block (k * r + t), add_zero]
        refine sum_congr rfl fun m _ => ?_
        congr 1; push_cast; simp [ZMod.natCast_self]
    have hM := hdiv (M / r) (M % r) (Nat.mod_lt M hrpos)
    have hMeq : M / r * r + M % r = M := by linarith [Nat.div_add_mod M r]
    rw [hMeq] at hM
    rw [hM]
    calc ‖∑ m ∈ Icc 1 (M % r), ψ ((M / r * r + m : ℕ) : ZMod r)‖
        ≤ ∑ m ∈ Icc 1 (M % r), ‖ψ ((M / r * r + m : ℕ) : ZMod r)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Icc 1 (M % r), (1 : ℝ) := sum_le_sum fun _ _ => dirichlet_norm_le_one ψ _
      _ = ((M % r : ℕ) : ℝ) := by simp
      _ ≤ (r : ℝ) := by exact_mod_cast (Nat.mod_lt M hrpos).le
  have habel : ∀ N : ℕ, 1 ≤ N →
      ‖∑ n ∈ Icc 1 N, ψ (n : ZMod r) * Complex.ofReal ((n : ℝ) ^ (-σ))‖ ≤ (r : ℝ) := by
    intro N hN
    have h1 := abel_sum_decreasing_weight hN (Nat.cast_nonneg r)
      (c := fun n => ψ (n : ZMod r)) (w := fun n => (n : ℝ) ^ (-σ))
      (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun n hn _ => Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) (by exact_mod_cast Nat.le_succ n) (by linarith))
      (fun k _ _ => hpart_bd k)
    simpa using h1
  have hsum : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else ψ (n : ZMod r) * Complex.ofReal ((n : ℝ) ^ (-σ))) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-σ)) h1 fun n => ?_
    split_ifs with hn
    · simp; positivity
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (dirichlet_norm_le_one ψ _)
  have ht := (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).norm
  refine le_of_tendsto ht (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  have heq : ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℂ) else ψ (n : ZMod r) * Complex.ofReal ((n : ℝ) ^ (-σ))) =
      ∑ n ∈ Icc 1 N, ψ (n : ZMod r) * Complex.ofReal ((n : ℝ) ^ (-σ)) := by
    have h1 : Finset.range (N + 1) = insert 0 (Icc 1 N) := by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [h1, sum_insert (by simp)]
    simp only [↓reduceIte, zero_add]
    refine sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
    simp [hk0]
  dsimp only [Function.comp_apply]
  rw [heq]
  exact habel N hN
lemma totient_mul_eq_mul_totient_of_prime_dvd :
    ∀ (d M : ℕ), 1 ≤ d → (∀ p : ℕ, p.Prime → p ∣ d → p ∣ M) → (d * M).totient = d * M.totient := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro M hd hfac
    by_cases h1 : d = 1
    · subst h1; simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
      rcases hpd with ⟨d', rfl⟩
      have hd'1 : 1 ≤ d' := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
      have hd'lt : d' < p * d' := lt_mul_of_one_lt_left (by omega) hp.one_lt
      have hpM : p ∣ M := hfac p hp (dvd_mul_right p d')
      have hp_d'M : p ∣ d' * M := dvd_mul_of_dvd_right hpM d'
      rw [mul_assoc, Nat.totient_mul_of_prime_of_dvd hp hp_d'M,
        ih d' hd'lt M hd'1 (fun q hq hqd' => hfac q hq (dvd_mul_of_dvd_right hqd' p)), mul_assoc]
lemma L0_norm_bounds {q₀ : ℕ} [NeZero q₀] {Q : ℝ} (hQ : 1 ≤ Q) (hq0Q : (q₀ : ℝ) ≤ Q)
    {X : ℕ} (hX100 : 100 ≤ X)
    {h : ℕ →*₀ ℂ} (hh_norm : ∀ n, 1 ≤ n → ‖h n‖ = 1)
    (hh_dist : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) ≤ 2 * Q) :
    let s₀ : ℝ := 1 + 1 / Real.log (X : ℝ)
    let f₀ : ℕ →*₀ ℂ := {
      toFun := fun n => if n = 0 then 0 else if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun m n => by
        by_cases hm : m = 0
        · subst hm; simp
        by_cases hn : n = 0
        · subst hn; simp
        have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        simp only [hm, hn, hmn, ↓reduceIte, Nat.coprime_mul_iff_left]
        by_cases hcm : Nat.Coprime m q₀ <;> by_cases hcn : Nat.Coprime n q₀
        · rw [if_pos ⟨hcm, hcn⟩, if_pos hcm, if_pos hcn, map_mul, Nat.cast_mul,
            Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), Complex.ofReal_mul]
          ring
        · rw [if_neg (fun h => hcn h.2), if_pos hcm, if_neg hcn, mul_zero]
        · rw [if_neg (fun h => hcm h.1), if_neg hcm, zero_mul]
        · rw [if_neg (fun h => hcm h.1), if_neg hcm, zero_mul] }
    Real.exp (-(3 * Q + 47)) * Real.log (X : ℝ) ≤ ‖∑' n : ℕ, f₀ n‖ ∧
    ‖∑' n : ℕ, f₀ n‖ ≤ 2 * Real.log (X : ℝ) := by
  intro s₀ f₀
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have hX100R : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
    have h1 : Real.exp 1 < (X : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < X by omega))).mpr h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hs0 : 1 < s₀ := by simp only [s₀]; linarith [show 0 < 1 / Real.log (X : ℝ) by positivity]
  have hf0_bd : ∀ n : ℕ, 1 ≤ n → ‖f₀ n‖ ≤ (n : ℝ) ^ (-s₀) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    simp only [f₀, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hn0, ↓reduceIte]
    split_ifs
    · rw [norm_mul, hh_norm n hn, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    · simp; positivity
  constructor
  · have heul := (euler_norm_bounds hs0 hf0_bd).1
    have hsp := tsum_primes_rpow_ge hs0
    have hs0_sub : 1 / (s₀ - 1) = Real.log (X : ℝ) := by
      simp only [s₀, add_sub_cancel_left, one_div_one_div]
    rw [hs0_sub] at hsp
    have hsum_pr : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s₀)) := summable_primes_rpow hs0
    have hsum_re : Summable (fun p : Nat.Primes => (f₀ p).re) := by
      refine Summable.of_norm_bounded (g := fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s₀)) hsum_pr fun p => ?_
      exact (Complex.abs_re_le_norm (f₀ p)).trans (hf0_bd p p.prop.one_le)
    have hdiff_le : (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s₀)) - ∑' p : Nat.Primes, (f₀ p).re ≤
        3 * Q + 40 := by
      rw [← hsum_pr.tsum_sub hsum_re]
      have hterm_le : ∀ p : Nat.Primes,
          ((p : ℕ) : ℝ) ^ (-s₀) - (f₀ p).re ≤
            (if (p : ℕ) ≤ X then (1 - (h p).re) / ((p : ℕ) : ℝ) +
              (if (p : ℕ) ∣ q₀ then (1 : ℝ) else 0) else 0) +
            (if X < (p : ℕ) then 2 * ((p : ℕ) : ℝ) ^ (-s₀) else 0) := by
        intro p
        have hpp : (p : ℕ).Prime := p.prop
        have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast hpp.pos
        have hrpow_le : ((p : ℕ) : ℝ) ^ (-s₀) ≤ 1 / ((p : ℕ) : ℝ) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.one_le) (by linarith)
        have hre_bd : |(f₀ p).re| ≤ ((p : ℕ) : ℝ) ^ (-s₀) :=
          (Complex.abs_re_le_norm _).trans (hf0_bd p hpp.one_le)
        by_cases hleX : (p : ℕ) ≤ X
        · have hnotlt : ¬ X < (p : ℕ) := Nat.not_lt.mpr hleX
          simp only [f₀, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hpp.ne_zero, ↓reduceIte, hleX, hnotlt, add_zero]
          by_cases hcop : Nat.Coprime (p : ℕ) q₀
          · have hnd : ¬ (p : ℕ) ∣ q₀ := (hpp.coprime_iff_not_dvd).mp hcop
            rw [if_pos hcop, if_neg hnd, add_zero]
            have hre_eq : (h p * Complex.ofReal (((p : ℕ) : ℝ) ^ (-s₀))).re = (h p).re * ((p : ℕ) : ℝ) ^ (-s₀) := by
              rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
            rw [hre_eq]
            have h1_sub_nn : 0 ≤ 1 - (h p).re := by
              have := (Complex.abs_re_le_norm (h p)).trans_eq (hh_norm p hpp.one_le)
              linarith [(abs_le.mp this).2]
            calc ((p : ℕ) : ℝ) ^ (-s₀) - (h p).re * ((p : ℕ) : ℝ) ^ (-s₀)
                = (1 - (h p).re) * ((p : ℕ) : ℝ) ^ (-s₀) := by ring
              _ ≤ (1 - (h p).re) * (1 / ((p : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hrpow_le h1_sub_nn
              _ = (1 - (h p).re) / ((p : ℕ) : ℝ) := by ring
          · have hdvd : (p : ℕ) ∣ q₀ := by
              by_contra hnd; exact hcop ((hpp.coprime_iff_not_dvd).mpr hnd)
            rw [if_neg hcop, if_pos hdvd, Complex.zero_re, sub_zero]
            have h1_sub_nn : 0 ≤ (1 - (h p).re) / ((p : ℕ) : ℝ) := by
              apply div_nonneg _ hp_pos.le
              have := (Complex.abs_re_le_norm (h p)).trans_eq (hh_norm p hpp.one_le)
              linarith [(abs_le.mp this).2]
            have hrpow1 : ((p : ℕ) : ℝ) ^ (-s₀) ≤ 1 :=
              hrpow_le.trans ((div_le_one hp_pos).mpr (by exact_mod_cast hpp.one_le))
            linarith
        · have hltX : X < (p : ℕ) := Nat.lt_of_not_ge hleX
          simp only [hleX, hltX, ↓reduceIte, zero_add]
          linarith [(abs_le.mp hre_bd).1]
      have hsum_fin1 : Summable (fun p : Nat.Primes =>
          if (p : ℕ) ≤ X then (1 - (h p).re) / ((p : ℕ) : ℝ) +
            (if (p : ℕ) ∣ q₀ then (1 : ℝ) else 0) else 0) := by
        apply summable_of_ne_finset_zero (s := ((Icc 1 X).filter Nat.Prime).attach.map
          ⟨fun p => ⟨p.1, (mem_filter.mp p.2).2⟩, fun _ _ h => Subtype.ext (by injection h)⟩)
        intro p hp
        by_contra hne
        have hleX : (p : ℕ) ≤ X := by by_contra hgt; simp [hgt] at hne
        apply hp
        simp only [Finset.mem_map, mem_attach, true_and, Function.Embedding.coeFn_mk]
        exact ⟨⟨p.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨p.prop.one_le, hleX⟩, p.prop⟩⟩, rfl⟩
      have hsum_tail2 : Summable (fun p : Nat.Primes =>
          if X < (p : ℕ) then 2 * ((p : ℕ) : ℝ) ^ (-s₀) else 0) :=
        (hsum_pr.mul_left 2).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs <;> [exact le_rfl; positivity])
      calc ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (-s₀) - (f₀ p).re)
          ≤ ∑' p : Nat.Primes,
              ((if (p : ℕ) ≤ X then (1 - (h p).re) / ((p : ℕ) : ℝ) +
                (if (p : ℕ) ∣ q₀ then (1 : ℝ) else 0) else 0) +
              (if X < (p : ℕ) then 2 * ((p : ℕ) : ℝ) ^ (-s₀) else 0)) :=
            Summable.tsum_le_tsum hterm_le (hsum_pr.sub hsum_re) (hsum_fin1.add hsum_tail2)
        _ = (∑' p : Nat.Primes, if (p : ℕ) ≤ X then (1 - (h p).re) / ((p : ℕ) : ℝ) +
              (if (p : ℕ) ∣ q₀ then (1 : ℝ) else 0) else 0) +
            (∑' p : Nat.Primes, if X < (p : ℕ) then 2 * ((p : ℕ) : ℝ) ^ (-s₀) else 0) :=
            hsum_fin1.tsum_add hsum_tail2
        _ ≤ (2 * Q + Q) + 40 := by
            have h1 : (∑' p : Nat.Primes, if (p : ℕ) ≤ X then (1 - (h p).re) / ((p : ℕ) : ℝ) +
                (if (p : ℕ) ∣ q₀ then (1 : ℝ) else 0) else 0) ≤ 2 * Q + Q := by
              let S : Finset Nat.Primes := ((Icc 1 X).filter Nat.Prime).attach.map
                ⟨fun p => ⟨p.1, (mem_filter.mp p.2).2⟩, fun _ _ h => Subtype.ext (by injection h)⟩
              rw [tsum_eq_sum (s := S) (fun p hp => by
                by_cases hleX : (p : ℕ) ≤ X
                · exfalso; apply hp
                  simp only [S, Finset.mem_map, mem_attach, true_and, Function.Embedding.coeFn_mk]
                  exact ⟨⟨p.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨p.prop.one_le, hleX⟩, p.prop⟩⟩, rfl⟩
                · simp [hleX])]
              have hsimp : ∑ p ∈ S,
                  (if (p : ℕ) ≤ X then (1 - (h p).re) / ((p : ℕ) : ℝ) +
                    (if (p : ℕ) ∣ q₀ then (1 : ℝ) else 0) else 0) =
                  ∑ p ∈ (Icc 1 X).filter Nat.Prime,
                    ((1 - (h p).re) / (p : ℝ) + (if p ∣ q₀ then (1 : ℝ) else 0)) := by
                refine sum_nbij (fun p => (p : ℕ)) ?_ ?_ ?_ ?_
                · intro p hp
                  simp only [S, Finset.mem_map, mem_attach, true_and] at hp
                  rcases hp with ⟨q, hq⟩; rw [← hq]; exact q.2
                · intro p₁ _ p₂ _ h; exact Subtype.ext h
                · intro p hp
                  refine ⟨⟨p, (mem_filter.mp hp).2⟩, ?_, rfl⟩
                  exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨p, hp⟩, mem_attach _ _, rfl⟩)
                · intro p hp
                  simp only [S, Finset.mem_map, mem_attach, true_and] at hp
                  rcases hp with ⟨q, hq⟩
                  have hleX : (p : ℕ) ≤ X := by
                    rw [← hq]; exact (mem_Icc.mp (mem_filter.mp q.2).1).2
                  simp [hleX]
              rw [hsimp, sum_add_distrib]
              have hq0_sum : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (if p ∣ q₀ then (1 : ℝ) else 0) ≤ Q := by
                rw [← sum_filter]
                have hsub : ((Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q₀) ⊆ Icc 1 q₀ := by
                  intro p hp
                  have hpp : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
                  have hpd : p ∣ q₀ := (mem_filter.mp hp).2
                  exact mem_Icc.mpr ⟨hpp.one_le, Nat.le_of_dvd (NeZero.pos q₀) hpd⟩
                calc ∑ _p ∈ ((Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q₀), (1 : ℝ)
                    ≤ ∑ _p ∈ Icc 1 q₀, (1 : ℝ) :=
                      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zero_le_one
                  _ = (q₀ : ℝ) := by simp
                  _ ≤ Q := hq0Q
              linarith
            have h2 : (∑' p : Nat.Primes, if X < (p : ℕ) then 2 * ((p : ℕ) : ℝ) ^ (-s₀) else 0) ≤ 40 := by
              have hfac : (∑' p : Nat.Primes, if X < (p : ℕ) then 2 * ((p : ℕ) : ℝ) ^ (-s₀) else 0) =
                  2 * ∑' p : Nat.Primes, if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-s₀) else 0 := by
                rw [← tsum_mul_left]; congr 1; ext p; split_ifs <;> ring
              rw [hfac]
              have htail := tsum_primes_gt_rpow_le (show 3 ≤ X by omega)
              have htail_eq : (∑' p : Nat.Primes, if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-s₀) else 0) =
                  ∑' p : Nat.Primes, if (p : ℕ) ≤ X then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log (X : ℝ))) := by
                congr 1; ext p; by_cases hle : (p : ℕ) ≤ X
                · simp [hle, show ¬ X < (p : ℕ) by omega]
                · simp [hle, show X < (p : ℕ) by omega, s₀]
              rw [htail_eq]; linarith
            linarith
        _ = 3 * Q + 40 := by ring
    have hexp_eq : Real.exp (-(3 * Q + 47)) * Real.log (X : ℝ) =
        Real.exp (Real.log (Real.log (X : ℝ)) - (3 * Q + 47)) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hlogX_pos, mul_comm]
    rw [hexp_eq]
    exact (Real.exp_le_exp.mpr (by linarith)).trans heul
  · have hsum_R : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s₀)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-s₀)) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs0)
      exact h1.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> [positivity; exact le_rfl])
    have hsum_f0 : Summable (fun n : ℕ => ‖f₀ n‖) := by
      refine hsum_R.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0; simp [map_zero]
      · simp only [hn0, ↓reduceIte]; exact hf0_bd n (by omega)
    calc ‖∑' n : ℕ, f₀ n‖
        ≤ ∑' n : ℕ, ‖f₀ n‖ := norm_tsum_le_tsum_norm hsum_f0
      _ ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s₀) :=
          Summable.tsum_le_tsum (fun n => by
            by_cases hn0 : n = 0
            · subst hn0; simp [map_zero]
            · simp only [hn0, ↓reduceIte]; exact hf0_bd n (by omega)) hsum_f0 hsum_R
      _ ≤ 1 + 1 / (s₀ - 1) := tsum_nat_rpow_neg_le hs0
      _ = 1 + Real.log (X : ℝ) := by simp only [s₀, add_sub_cancel_left, one_div_one_div]
      _ ≤ 2 * Real.log (X : ℝ) := by linarith
lemma equidist_h_coprime_ap {q₀ M b : ℕ} [NeZero q₀] [NeZero M]
    (hcop_eq : ∀ n : ℕ, Nat.Coprime n M ↔ Nat.Coprime n q₀)
    (hb_cop : Nat.Coprime b q₀)
    {Q : ℝ} (hQ : 1 ≤ Q) {X : ℕ} (hX100 : 100 ≤ X)
    {h : ℕ →*₀ ℂ} (hh_norm : ∀ n, 1 ≤ n → ‖h n‖ = 1)
    (hh_dist : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) ≤ 2 * Q) :
    let s₀ : ℝ := 1 + 1 / Real.log (X : ℝ)
    let L₀ : ℂ := ∑' n : ℕ, if n = 0 then (0 : ℂ) else
      if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0
    ‖(∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) -
      (1 / (M.totient : ℝ) : ℂ) * L₀‖ ≤
      (M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
  intro s₀ L₀
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have hX100R : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
    have h1 : Real.exp 1 < (X : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < X by omega))).mpr h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hs0 : 1 < s₀ := by simp only [s₀]; linarith [show 0 < 1 / Real.log (X : ℝ) by positivity]
  have hloglog_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlogX_gt1.le
  have hMpos : 0 < M := NeZero.pos M
  have hphi_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hMpos
  have hb_unit : IsUnit (b : ZMod M) := (ZMod.isUnit_iff_coprime b M).mpr ((hcop_eq b).mpr hb_cop)
  have hsum_char_term : ∀ ψ : DirichletCharacter ℂ M,
      Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))) := by
    intro ψ
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-s₀)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs0)
    refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-s₀)) h1 fun n => ?_
    split_ifs with hn
    · simp; positivity
    · rw [norm_mul, norm_mul, hh_norm n (by omega), mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (dirichlet_norm_le_one ψ _)
  have horth : (M.totient : ℂ) *
      (∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) =
      ∑ ψ : DirichletCharacter ℂ M, ψ ((b : ZMod M)⁻¹) *
        ∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) := by
    have hswap : ∑ ψ : DirichletCharacter ℂ M, ψ ((b : ZMod M)⁻¹) *
          ∑' n : ℕ, (if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))) =
        ∑' n : ℕ, ∑ ψ : DirichletCharacter ℂ M,
          ψ ((b : ZMod M)⁻¹) * (if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))) := by
      trans ∑ ψ : DirichletCharacter ℂ M,
          ∑' n : ℕ, ψ ((b : ZMod M)⁻¹) * (if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀)))
      · refine sum_congr rfl fun ψ _ => (tsum_mul_left).symm
      · exact (Summable.tsum_finsetSum fun ψ _ => (hsum_char_term ψ).mul_left _).symm
    rw [hswap, ← tsum_mul_left]
    congr 1; ext n
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn1 : 1 ≤ n := by omega
      simp only [hn0, hn1, true_and, ↓reduceIte]
      have hfactor : ∑ ψ : DirichletCharacter ℂ M, ψ ((b : ZMod M)⁻¹) * (ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))) =
          (∑ ψ : DirichletCharacter ℂ M, ψ ((b : ZMod M)⁻¹) * ψ (n : ZMod M)) *
            (h n * Complex.ofReal ((n : ℝ) ^ (-s₀))) := by
        rw [sum_mul]
        refine sum_congr rfl fun ψ _ => by ring
      rw [hfactor, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb_unit (n : ZMod M)]
      have hmod_iff : ((b : ZMod M) = (n : ZMod M)) ↔ n % M = b % M := by
        rw [eq_comm, ZMod.natCast_eq_natCast_iff']
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (hmod_iff.mpr h1) h2
      · exact absurd (hmod_iff.mp h3) h1
      · simp
  have h1_term : (1 : DirichletCharacter ℂ M) ((b : ZMod M)⁻¹) *
      ∑' n : ℕ, (if n = 0 then (0 : ℂ) else (1 : DirichletCharacter ℂ M) (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))) =
      L₀ := by
    have hb_inv_unit : IsUnit ((b : ZMod M)⁻¹) := by
      exact isUnit_iff_exists_inv.mpr ⟨(b : ZMod M), ZMod.inv_mul_of_unit _ hb_unit⟩
    rw [MulChar.one_apply hb_inv_unit, one_mul]
    congr 1; ext n
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      by_cases hcop : Nat.Coprime n q₀
      · have hunit : IsUnit (n : ZMod M) := (ZMod.isUnit_iff_coprime n M).mpr ((hcop_eq n).mpr hcop)
        rw [if_pos hcop, MulChar.one_apply hunit, one_mul]
      · have hnu : ¬ IsUnit (n : ZMod M) := fun hu => hcop ((hcop_eq n).mp ((ZMod.isUnit_iff_coprime n M).mp hu))
        rw [if_neg hcop, MulChar.map_nonunit _ hnu, zero_mul, zero_mul]
  have hprime_diff_sum : ∑' p : Nat.Primes, 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) ≤
      (1 / 4 : ℝ) * Real.log (Real.log (X : ℝ)) + (640 * Q + 100) := by
    have hsum_pr : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s₀)) := summable_primes_rpow hs0
    have hsum_lhs : Summable (fun p : Nat.Primes => 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀)) := by
      refine (hsum_pr.mul_left 4).of_nonneg_of_le (fun _ => by positivity) fun p => ?_
      have hbd : ‖h p - 1‖ ≤ 2 := by
        calc ‖h p - 1‖ ≤ ‖h p‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hh_norm p p.prop.one_le, norm_one]; norm_num
      have : 2 * ‖h p - 1‖ ≤ 4 := by linarith
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsum_leX : Summable (fun p : Nat.Primes =>
        if (p : ℕ) ≤ X then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) := by
      exact hsum_lhs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity])
    have hsum_gtX : Summable (fun p : Nat.Primes =>
        if X < (p : ℕ) then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) := by
      exact hsum_lhs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity])
    have hsplit : (∑' p : Nat.Primes, 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀)) =
        (∑' p : Nat.Primes, if (p : ℕ) ≤ X then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) +
        (∑' p : Nat.Primes, if X < (p : ℕ) then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) := by
      rw [← hsum_leX.tsum_add hsum_gtX]
      congr 1; ext p
      by_cases hle : (p : ℕ) ≤ X
      · have hnl : ¬ X < (p : ℕ) := Nat.not_lt.mpr hle
        simp [hle, hnl]
      · have hlt : X < (p : ℕ) := Nat.lt_of_not_ge hle
        simp [hle, hlt]
    rw [hsplit]
    have hhead : (∑' p : Nat.Primes, if (p : ℕ) ≤ X then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) ≤
        (1 / 4 : ℝ) * Real.log (Real.log (X : ℝ)) + (640 * Q + 20) := by
      let S : Finset Nat.Primes := ((Icc 1 X).filter Nat.Prime).attach.map
        ⟨fun p => ⟨p.1, (mem_filter.mp p.2).2⟩, fun _ _ h => Subtype.ext (by injection h)⟩
      rw [tsum_eq_sum (s := S) (fun p hp => by
        by_cases hleX : (p : ℕ) ≤ X
        · exfalso; apply hp
          simp only [S, Finset.mem_map, mem_attach, true_and]
          exact ⟨⟨p.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨p.prop.one_le, hleX⟩, p.prop⟩⟩, rfl⟩
        · simp [hleX])]
      have hsimp : ∑ p ∈ S, (if (p : ℕ) ≤ X then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) =
          ∑ p ∈ (Icc 1 X).filter Nat.Prime, 2 * ‖h p - 1‖ * (p : ℝ) ^ (-s₀) := by
        refine sum_nbij (fun p => (p : ℕ)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [S, Finset.mem_map, mem_attach, true_and] at hp
          rcases hp with ⟨q, hq⟩; rw [← hq]; exact q.2
        · intro p₁ _ p₂ _ h; exact Subtype.ext h
        · intro p hp
          refine ⟨⟨p, (mem_filter.mp hp).2⟩, ?_, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨p, hp⟩, mem_attach _ _, rfl⟩)
        · intro p hp
          simp only [S, Finset.mem_map, mem_attach, true_and] at hp
          rcases hp with ⟨q, hq⟩
          have hleX : (p : ℕ) ≤ X := by
            rw [← hq]; exact (mem_Icc.mp (mem_filter.mp q.2).1).2
          simp [hleX]
      rw [hsimp]
      let u : ℝ := ∑ p ∈ (Icc 1 X).filter Nat.Prime, 2 * ‖h p - 1‖ * (p : ℝ) ^ (-s₀)
      have hu_nn : 0 ≤ u := sum_nonneg fun _ _ => by positivity
      have hu_le : u ≤ ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          (2 * ‖h p - 1‖ / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) := by
        refine sum_le_sum fun p hp => ?_
        have hpp : p.Prime := (mem_filter.mp hp).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
        have hrpow_le : (p : ℝ) ^ (-s₀) ≤ 1 / (p : ℝ) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.one_le) (by linarith)
        have hmul_sq : (2 * ‖h p - 1‖ / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) =
            2 * ‖h p - 1‖ * (1 / (p : ℝ)) := by
          rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hp_pos.le]; ring
        rw [hmul_sq]
        exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      have hcs : u ^ 2 ≤
          (∑ p ∈ (Icc 1 X).filter Nat.Prime, (2 * ‖h p - 1‖ / Real.sqrt (p : ℝ)) ^ 2) *
          (∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 / Real.sqrt (p : ℝ)) ^ 2) :=
        (pow_le_pow_left₀ hu_nn hu_le 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
      have hfac1 : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (2 * ‖h p - 1‖ / Real.sqrt (p : ℝ)) ^ 2 ≤ 16 * Q := by
        calc ∑ p ∈ (Icc 1 X).filter Nat.Prime, (2 * ‖h p - 1‖ / Real.sqrt (p : ℝ)) ^ 2
            = 8 * ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) := by
              rw [mul_sum]
              refine sum_congr rfl fun p hp => ?_
              have hpp : p.Prime := (mem_filter.mp hp).2
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
              have hsq : ‖h p - 1‖ ^ 2 = 2 * (1 - (h p).re) := by
                have h1 : ‖h p - 1‖ ^ 2 = ‖h p‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 - 2 * (h p).re := by
                  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
                    Complex.normSq_apply, Complex.normSq_apply]
                  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
                  ring
                rw [h1, hh_norm p hpp.one_le, norm_one]; ring
              rw [div_pow, mul_pow, Real.sq_sqrt hp_pos.le, hsq]; ring
          _ ≤ 8 * (2 * Q) := by linarith
          _ = 16 * Q := by ring
      have hfac2 : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 / Real.sqrt (p : ℝ)) ^ 2 ≤
          20 * Real.log (Real.log (X : ℝ)) + 20 := by
        have heq : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 / Real.sqrt (p : ℝ)) ^ 2 =
            ∑ p ∈ (Icc 1 X).filter Nat.Prime, 1 / (p : ℝ) := by
          refine sum_congr rfl fun p hp => ?_
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
          rw [div_pow, one_pow, Real.sq_sqrt hp_pos.le]
        rw [heq]
        exact sum_inv_primes_le (by omega)
      have hu_sq : u ^ 2 ≤ (16 * Q) * (20 * Real.log (Real.log (X : ℝ)) + 20) :=
        hcs.trans (mul_le_mul hfac1 hfac2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      nlinarith
    have htail : (∑' p : Nat.Primes, if X < (p : ℕ) then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) ≤ 80 := by
      have hle : ∑' p : Nat.Primes, (if X < (p : ℕ) then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) ≤
          4 * ∑' p : Nat.Primes, if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-s₀) else 0 := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun p => ?_) hsum_gtX
          ((hsum_pr.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
            (fun _ => by split_ifs <;> [exact le_rfl; positivity])).mul_left 4)
        split_ifs
        · have hbd : ‖h p - 1‖ ≤ 2 := by
            calc ‖h p - 1‖ ≤ ‖h p‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by rw [hh_norm p p.prop.one_le, norm_one]; norm_num
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        · simp
      have htail_eq : (∑' p : Nat.Primes, if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-s₀) else 0) =
          ∑' p : Nat.Primes, if (p : ℕ) ≤ X then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log (X : ℝ))) := by
        congr 1; ext p; by_cases hle : (p : ℕ) ≤ X
        · have hnl : ¬ X < (p : ℕ) := Nat.not_lt.mpr hle
          simp [hle, hnl]
        · have hlt : X < (p : ℕ) := Nat.lt_of_not_ge hle
          simp [hle, hlt, s₀]
      rw [htail_eq] at hle
      linarith [tsum_primes_gt_rpow_le (show 3 ≤ X by omega)]
    linarith
  have hnonprinc : ∀ ψ : DirichletCharacter ℂ M, ψ ≠ 1 →
      ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))‖ ≤
        (M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
    intro ψ hψ
    let f₁ : ℕ →*₀ ℂ := {
      toFun := fun n => if n = 0 then 0 else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun m n => by
        by_cases hm : m = 0
        · subst hm; simp
        by_cases hn : n = 0
        · subst hn; simp
        have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        simp only [hm, hn, hmn, ↓reduceIte, Nat.cast_mul, map_mul]
        rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]; push_cast; ring }
    let f₂ : ℕ →*₀ ℂ := {
      toFun := fun n => if n = 0 then 0 else ψ (n : ZMod M) * Complex.ofReal ((n : ℝ) ^ (-s₀))
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun m n => by
        by_cases hm : m = 0
        · subst hm; simp
        by_cases hn : n = 0
        · subst hn; simp
        have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        simp only [hm, hn, hmn, ↓reduceIte, Nat.cast_mul, map_mul]
        rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]; push_cast; ring }
    have hbd₁ : ∀ n, 1 ≤ n → ‖f₁ n‖ ≤ (n : ℝ) ^ (-s₀) := by
      intro n hn
      simp only [f₁, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, show n ≠ 0 by omega, ↓reduceIte]
      rw [norm_mul, norm_mul, hh_norm n hn, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (dirichlet_norm_le_one ψ _)
    have hbd₂ : ∀ n, 1 ≤ n → ‖f₂ n‖ ≤ (n : ℝ) ^ (-s₀) := by
      intro n hn
      simp only [f₂, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, show n ≠ 0 by omega, ↓reduceIte]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (dirichlet_norm_le_one ψ _)
    have hrat := euler_ratio_norm_le hs0 hbd₁ hbd₂
    have hL2 : ‖∑' n : ℕ, f₂ n‖ ≤ (M : ℝ) := nonprincipal_dirichletL_le ψ hψ hs0
    have hdiff_le : ∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖ ≤
        ∑' p : Nat.Primes, 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) := by
      have hsum_pr : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s₀)) := summable_primes_rpow hs0
      have hsum_R : Summable (fun p : Nat.Primes => 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀)) := by
        refine (hsum_pr.mul_left 4).of_nonneg_of_le (fun _ => by positivity) fun p => ?_
        have hbd : ‖h p - 1‖ ≤ 2 := by
          calc ‖h p - 1‖ ≤ ‖h p‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [hh_norm p p.prop.one_le, norm_one]; norm_num
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hpw : ∀ p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖ ≤ 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) := by
        intro p
        simp only [f₁, f₂, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, p.prop.ne_zero, ↓reduceIte]
        have heq : ψ ((p : ℕ) : ZMod M) * h p * Complex.ofReal (((p : ℕ) : ℝ) ^ (-s₀)) -
            ψ ((p : ℕ) : ZMod M) * Complex.ofReal (((p : ℕ) : ℝ) ^ (-s₀)) =
            ψ ((p : ℕ) : ZMod M) * ((h p - 1) * Complex.ofReal (((p : ℕ) : ℝ) ^ (-s₀))) := by ring
        rw [heq, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        have h1 : ‖ψ ((p : ℕ) : ZMod M)‖ * (‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀)) ≤
            1 * (‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀)) :=
          mul_le_mul_of_nonneg_right (dirichlet_norm_le_one ψ _) (by positivity)
        linarith
      exact Summable.tsum_le_tsum hpw
        (hsum_R.of_nonneg_of_le (fun _ => by positivity) hpw) hsum_R
    have hexp_bd : Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖) ≤
        Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
      calc Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖)
          ≤ Real.exp ((1 / 4 : ℝ) * Real.log (Real.log (X : ℝ)) + (640 * Q + 100)) :=
            Real.exp_le_exp.mpr (hdiff_le.trans hprime_diff_sum)
        _ = Real.exp (640 * Q + 100) * Real.exp ((1 / 4 : ℝ) * Real.log (Real.log (X : ℝ))) := by
            rw [Real.exp_add, mul_comm]
        _ = Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
            congr 1; rw [Real.rpow_def_of_pos hlogX_pos, mul_comm]
    calc ‖∑' n : ℕ, f₁ n‖
        ≤ ‖∑' n : ℕ, f₂ n‖ * Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖) := hrat
      _ ≤ (M : ℝ) * (Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hL2 hexp_bd (Real.exp_pos _).le (Nat.cast_nonneg M)
      _ = (M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by ring
  have hsub : (M.totient : ℂ) *
      ((∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) -
        (1 / (M.totient : ℝ) : ℂ) * L₀) =
      ∑ ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ M), ψ ((b : ZMod M)⁻¹) *
        ∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) := by
    have hphi_ne : (M.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
    have hmul_sub : (M.totient : ℂ) *
        ((∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) -
          (1 / (M.totient : ℝ) : ℂ) * L₀) =
        (M.totient : ℂ) * (∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) - L₀ := by
      have : (M.totient : ℂ) * ((1 / (M.totient : ℝ) : ℂ) * L₀) = L₀ := by
        simp only [one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
        rw [← mul_assoc, mul_inv_cancel₀ hphi_ne, one_mul]
      rw [mul_sub, this]
    rw [hmul_sub, horth, ← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ M)), h1_term]
    ring
  have hnorm_sub : (M.totient : ℝ) *
      ‖(∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) -
        (1 / (M.totient : ℝ) : ℂ) * L₀‖ ≤
      (M.totient : ℝ) * ((M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) := by
    have hlhs : (M.totient : ℝ) *
        ‖(∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) -
          (1 / (M.totient : ℝ) : ℂ) * L₀‖ =
        ‖(M.totient : ℂ) *
          ((∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) -
            (1 / (M.totient : ℝ) : ℂ) * L₀)‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [hlhs, hsub]
    calc ‖∑ ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ M), ψ ((b : ZMod M)⁻¹) *
            ∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))‖
        ≤ ∑ ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ M),
            ‖ψ ((b : ZMod M)⁻¹) *
              ∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ M),
            ((M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) := by
          refine sum_le_sum fun ψ hψ => ?_
          rw [norm_mul]
          calc ‖ψ ((b : ZMod M)⁻¹)‖ * _
              ≤ 1 * ((M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) :=
                mul_le_mul (dirichlet_norm_le_one ψ _) (hnonprinc ψ (ne_of_mem_erase hψ))
                  (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = ((Finset.univ.erase (1 : DirichletCharacter ℂ M)).card : ℝ) *
            ((M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (M.totient : ℝ) * ((M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : (Finset.univ.erase (1 : DirichletCharacter ℂ M)).card ≤ Fintype.card (DirichletCharacter ℂ M) :=
            card_le_univ _
          have htot : Fintype.card (DirichletCharacter ℂ M) ≤ M.totient := by
            have h1 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod M)) 1
            have hinv1 : (1 : ZMod M)⁻¹ = 1 := by
              simpa using ZMod.inv_mul_of_unit (1 : ZMod M) isUnit_one
            rw [hinv1] at h1
            simp only [map_one, mul_one, sum_const, Finset.card_univ, nsmul_eq_mul,
              ↓reduceIte] at h1
            exact ((Nat.cast_inj (R := ℂ)).mp h1).le
          exact_mod_cast hcard.trans htot
  exact le_of_mul_le_mul_left hnorm_sub hphi_pos
lemma equidist_h_good_shift {q₀ k H a m N₀ X : ℕ} [NeZero q₀] (hk : 2 ≤ k) (hH : 4 ≤ H)
    (hX100 : 100 ≤ X) (hN0 : 1 ≤ N₀)
    (hgood : isGoodRes q₀ k H a) (hm : m ∈ Icc 1 (2 * H))
    {Q : ℝ} (hQ : 1 ≤ Q) (hq0Q : (q₀ : ℝ) ≤ Q)
    {h : ℕ →*₀ ℂ} (hh_norm : ∀ n, 1 ≤ n → ‖h n‖ = 1)
    (hh_q0 : ∀ p, p.Prime → p ∣ q₀ → h p = 1)
    (hh_dist : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) ≤ 2 * Q) :
    let s₀ : ℝ := 1 + 1 / Real.log (X : ℝ)
    let L₀ : ℂ := ∑' n : ℕ, if n = 0 then (0 : ℂ) else
      if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0
    ‖(∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then h (n + m) * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) -
      (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * L₀‖ ≤
      8 * (H : ℝ) +
      (1 + (1 / ((q₀ ^ k : ℕ) : ℝ)) * (Real.log ((N₀ + 2 * H : ℕ) : ℝ) + 1)) +
      ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) +
      2 * Real.log ((q₀ ^ k : ℕ) : ℝ) := by
  intro s₀ L₀
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have hX100R : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
    have h1 : Real.exp 1 < (X : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < X by omega))).mpr h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hs0 : 1 < s₀ := by simp only [s₀]; linarith [show 0 < 1 / Real.log (X : ℝ) by positivity]
  have hs0_le2 : s₀ ≤ 2 := by
    simp only [s₀]; have : 1 / Real.log (X : ℝ) ≤ 1 := (div_le_one hlogX_pos).mpr hlogX_gt1.le; linarith
  have hq0_pos : 0 < q₀ := NeZero.pos q₀
  have hqk_pos : 0 < q₀ ^ k := pow_pos hq0_pos k
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have hm2H : m ≤ 2 * H := (mem_Icc.mp hm).2
  have hsum_rpow : Summable (fun n : ℕ => (n : ℝ) ^ (-s₀)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs0)
  let T1 : ℂ := ∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then h (n + m) * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0
  let T2 : ℂ := ∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then h (n + m) * Complex.ofReal (((n + m : ℕ) : ℝ) ^ (-s₀)) else 0
  have hsum_T1 : Summable (fun n : ℕ => if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then h (n + m) * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-s₀)) hsum_rpow fun n => ?_
    split_ifs with hc
    · rw [norm_mul, hh_norm (n + m) (by omega), one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    · simp; positivity
  have hsum_T2 : Summable (fun n : ℕ => if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then h (n + m) * Complex.ofReal (((n + m : ℕ) : ℝ) ^ (-s₀)) else 0) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-s₀)) hsum_rpow fun n => ?_
    split_ifs with hc
    · rw [norm_mul, hh_norm (n + m) (by omega), one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < n by omega))
        (by exact_mod_cast Nat.le_add_right n m) (by linarith)
    · simp; positivity
  have hstepA : ‖T1 - T2‖ ≤ 8 * (H : ℝ) := by
    have hsub : T1 - T2 = ∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
        h (n + m) * ((((n : ℝ) ^ (-s₀) - ((n + m : ℕ) : ℝ) ^ (-s₀)) : ℝ) : ℂ) else 0 := by
      rw [← hsum_T1.tsum_sub hsum_T2]
      congr 1; ext n; split_ifs <;> [push_cast; skip] <;> ring
    rw [hsub]
    have hsum_inv2 : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-2 : ℝ)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2))
      exact h1.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> [positivity; exact le_rfl])
    have hpw : ∀ n : ℕ, ‖if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
        h (n + m) * ((((n : ℝ) ^ (-s₀) - ((n + m : ℕ) : ℝ) ^ (-s₀)) : ℝ) : ℂ) else 0‖ ≤
        (4 * (H : ℝ)) * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-2 : ℝ)) := by
      intro n
      split_ifs with hc hn0
      · omega
      · rw [norm_mul, hh_norm (n + m) (by omega), one_mul, Complex.norm_real]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hlt : (n : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (show n < n + m by omega)
        have hcont : ContinuousOn (fun x : ℝ => x ^ (-s₀)) (Set.Icc (n : ℝ) ((n + m : ℕ) : ℝ)) :=
          fun x hx => (Real.continuousAt_rpow_const x (-s₀) (Or.inl (lt_of_lt_of_le hn_pos hx.1).ne')).continuousWithinAt
        have hdiff : ∀ x ∈ Set.Ioo (n : ℝ) ((n + m : ℕ) : ℝ),
            HasDerivAt (fun t : ℝ => t ^ (-s₀)) ((-s₀) * x ^ (-s₀ - 1)) x :=
          fun x hx => Real.hasDerivAt_rpow_const (p := -s₀) (Or.inl (lt_of_lt_of_le hn_pos hx.1.le).ne')
        obtain ⟨c, ⟨hc1, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (-s₀))
          (fun x => (-s₀) * x ^ (-s₀ - 1)) hlt hcont hdiff
        have hden : ((n + m : ℕ) : ℝ) - (n : ℝ) = (m : ℝ) := by push_cast; ring
        rw [hden] at hslope
        have hdiff_eq : (n : ℝ) ^ (-s₀) - ((n + m : ℕ) : ℝ) ^ (-s₀) = (m : ℝ) * (s₀ * c ^ (-s₀ - 1)) := by
          have := (div_eq_iff (show (m : ℝ) ≠ 0 by exact_mod_cast (show m ≠ 0 by omega))).mp hslope.symm
          linarith
        have hc_pos : 0 < c := lt_of_lt_of_le hn_pos hc1.le
        rw [hdiff_eq, Real.norm_of_nonneg (by positivity)]
        have hc_bd : c ^ (-s₀ - 1) ≤ (n : ℝ) ^ (-2 : ℝ) := by
          calc c ^ (-s₀ - 1) ≤ (n : ℝ) ^ (-s₀ - 1) :=
                Real.rpow_le_rpow_of_nonpos hn_pos hc1.le (by linarith)
            _ ≤ (n : ℝ) ^ (-2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
        have hm_le : (m : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hm2H
        calc (m : ℝ) * (s₀ * c ^ (-s₀ - 1))
            ≤ (2 * (H : ℝ)) * (2 * (n : ℝ) ^ (-2 : ℝ)) :=
              mul_le_mul hm_le (mul_le_mul hs0_le2 hc_bd (Real.rpow_nonneg (lt_of_lt_of_le hn_pos hc1.le).le _) (by norm_num))
                (by positivity) (by positivity)
          _ = 4 * (H : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by ring
      · simp
      · simp; positivity
    have hsum_norm : Summable (fun n : ℕ => ‖if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
        h (n + m) * ((((n : ℝ) ^ (-s₀) - ((n + m : ℕ) : ℝ) ^ (-s₀)) : ℝ) : ℂ) else 0‖) :=
      (hsum_inv2.mul_left (4 * (H : ℝ))).of_nonneg_of_le (fun _ => norm_nonneg _) hpw
    calc ‖∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
            h (n + m) * ((((n : ℝ) ^ (-s₀) - ((n + m : ℕ) : ℝ) ^ (-s₀)) : ℝ) : ℂ) else 0‖
        ≤ ∑' n : ℕ, ‖if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
            h (n + m) * ((((n : ℝ) ^ (-s₀) - ((n + m : ℕ) : ℝ) ^ (-s₀)) : ℝ) : ℂ) else 0‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, (4 * (H : ℝ)) * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-2 : ℝ)) :=
          Summable.tsum_le_tsum hpw hsum_norm (hsum_inv2.mul_left _)
      _ = (4 * (H : ℝ)) * ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-2 : ℝ)) := tsum_mul_left
      _ ≤ (4 * (H : ℝ)) * (1 + 1 / (2 - 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_nat_rpow_neg_le (by norm_num)) (by positivity)
      _ = 8 * (H : ℝ) := by ring
  let T3 : ℂ := ∑' n' : ℕ, if 1 ≤ n' ∧ n' % (q₀ ^ k) = (a + m) % (q₀ ^ k) then h n' * Complex.ofReal ((n' : ℝ) ^ (-s₀)) else 0
  have hsum_T3 : Summable (fun n' : ℕ => if 1 ≤ n' ∧ n' % (q₀ ^ k) = (a + m) % (q₀ ^ k) then h n' * Complex.ofReal ((n' : ℝ) ^ (-s₀)) else 0) := by
    refine Summable.of_norm_bounded (g := fun n' : ℕ => (n' : ℝ) ^ (-s₀)) hsum_rpow fun n' => ?_
    split_ifs with hc
    · rw [norm_mul, hh_norm n' hc.1, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    · simp; positivity
  have hT2_shift : T2 = ∑' n' : ℕ, if N₀ + m ≤ n' ∧ n' % (q₀ ^ k) = (a + m) % (q₀ ^ k) then h n' * Complex.ofReal ((n' : ℝ) ^ (-s₀)) else 0 := by
    have heq := tsum_eq_tsum_of_ne_zero_bij (i := fun x : {n : ℕ // (if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then h (n + m) * Complex.ofReal (((n + m : ℕ) : ℝ) ^ (-s₀)) else 0) ≠ 0} => x.1 + m)
      (f := fun n' : ℕ => if N₀ + m ≤ n' ∧ n' % (q₀ ^ k) = (a + m) % (q₀ ^ k) then h n' * Complex.ofReal ((n' : ℝ) ^ (-s₀)) else 0)
      (g := fun n : ℕ => if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then h (n + m) * Complex.ofReal (((n + m : ℕ) : ℝ) ^ (-s₀)) else 0)
      (fun x y hxy => Subtype.ext (by dsimp at hxy; omega))
      (fun n' hn' => by
        have hcond : N₀ + m ≤ n' ∧ n' % (q₀ ^ k) = (a + m) % (q₀ ^ k) := by
          by_contra hc; simp [hc] at hn'
        have hmod : (n' - m) % (q₀ ^ k) = a % (q₀ ^ k) := by
          rw [← ZMod.natCast_eq_natCast_iff'] at hcond ⊢
          have hsub : ((n' - m : ℕ) : ZMod (q₀ ^ k)) + (m : ZMod (q₀ ^ k)) = (n' : ZMod (q₀ ^ k)) := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
          have h2 : ((n' - m : ℕ) : ZMod (q₀ ^ k)) + (m : ZMod (q₀ ^ k)) =
              (a : ZMod (q₀ ^ k)) + (m : ZMod (q₀ ^ k)) := by
            rw [hsub, hcond.2, Nat.cast_add]
          exact add_right_cancel h2
        have hne_g : (if N₀ ≤ n' - m ∧ (n' - m) % (q₀ ^ k) = a % (q₀ ^ k) then
            h (n' - m + m) * Complex.ofReal (((n' - m + m : ℕ) : ℝ) ^ (-s₀)) else 0) ≠ 0 := by
          rw [if_pos ⟨by omega, hmod⟩, Nat.sub_add_cancel (by omega)]
          simpa [hcond] using hn'
        exact ⟨⟨n' - m, hne_g⟩, Nat.sub_add_cancel (by omega)⟩)
      (fun x => by
        have hcond : N₀ ≤ x.1 ∧ x.1 % (q₀ ^ k) = a % (q₀ ^ k) := by
          by_contra hc; exact x.2 (by simp [hc])
        have hmod : (x.1 + m) % (q₀ ^ k) = (a + m) % (q₀ ^ k) := by
          rw [Nat.add_mod, hcond.2, ← Nat.add_mod]
        rw [if_pos ⟨by omega, hmod⟩, if_pos ⟨hcond.1, hcond.2⟩])
    exact heq.symm
  have hstepB : ‖T2 - T3‖ ≤ 1 + (1 / ((q₀ ^ k : ℕ) : ℝ)) * (Real.log ((N₀ + 2 * H : ℕ) : ℝ) + 1) := by
    have hsum_T2' : Summable (fun n' : ℕ => if N₀ + m ≤ n' ∧ n' % (q₀ ^ k) = (a + m) % (q₀ ^ k) then h n' * Complex.ofReal ((n' : ℝ) ^ (-s₀)) else 0) := by
      refine Summable.of_norm_bounded (g := fun n' : ℕ => (n' : ℝ) ^ (-s₀)) hsum_rpow fun n' => ?_
      split_ifs with hc
      · rw [norm_mul, hh_norm n' (by omega), one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      · simp; positivity
    have hdiff_eq : T3 - T2 = ∑ n' ∈ Ico 1 (N₀ + m),
        if n' % (q₀ ^ k) = (a + m) % (q₀ ^ k) then h n' * Complex.ofReal ((n' : ℝ) ^ (-s₀)) else 0 := by
      rw [hT2_shift, ← hsum_T3.tsum_sub hsum_T2']
      rw [tsum_eq_sum (s := Ico 1 (N₀ + m))]
      · refine sum_congr rfl fun n' hn' => ?_
        have h1 : 1 ≤ n' := (mem_Ico.mp hn').1
        have h2 : ¬ N₀ + m ≤ n' := by have := (mem_Ico.mp hn').2; omega
        by_cases hm' : n' % (q₀ ^ k) = (a + m) % (q₀ ^ k) <;> simp [h1, h2, hm']
      · intro n' hn'
        simp only [mem_Ico, not_and_or, not_le, not_lt] at hn'
        rcases hn' with h0 | hge
        · have : ¬ 1 ≤ n' := by omega
          have : ¬ N₀ + m ≤ n' := by omega
          simp [*]
        · have : 1 ≤ n' := by omega
          by_cases hm' : n' % (q₀ ^ k) = (a + m) % (q₀ ^ k) <;> simp [*, hge]
    rw [norm_sub_rev, hdiff_eq]
    calc ‖∑ n' ∈ Ico 1 (N₀ + m),
            if n' % (q₀ ^ k) = (a + m) % (q₀ ^ k) then h n' * Complex.ofReal ((n' : ℝ) ^ (-s₀)) else 0‖
        ≤ ∑ n' ∈ Ico 1 (N₀ + m),
            ‖if n' % (q₀ ^ k) = (a + m) % (q₀ ^ k) then h n' * Complex.ofReal ((n' : ℝ) ^ (-s₀)) else 0‖ :=
          norm_sum_le _ _
      _ = ∑ n' ∈ (Ico 1 (N₀ + m)).filter (fun n' => n' % (q₀ ^ k) = (a + m) % (q₀ ^ k)),
            (n' : ℝ) ^ (-s₀) := by
          rw [sum_filter]
          refine sum_congr rfl fun n' hn' => ?_
          split_ifs
          · rw [norm_mul, hh_norm n' (mem_Ico.mp hn').1, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
          · simp
      _ ≤ 1 + (1 / ((q₀ ^ k : ℕ) : ℝ)) * (Real.log ((N₀ + 2 * H : ℕ) : ℝ) + 1) := by
          let S_all := (Ico 1 (N₀ + m)).filter (fun n' => n' % (q₀ ^ k) = (a + m) % (q₀ ^ k))
          let S_lo := S_all.filter (fun n' => n' ≤ q₀ ^ k)
          let S_hi := S_all.filter (fun n' => ¬ n' ≤ q₀ ^ k)
          have hpart_S : ∑ n' ∈ S_all, (n' : ℝ) ^ (-s₀) =
              (∑ n' ∈ S_lo, (n' : ℝ) ^ (-s₀)) + ∑ n' ∈ S_hi, (n' : ℝ) ^ (-s₀) :=
            (sum_filter_add_sum_filter_not S_all (fun n' => n' ≤ q₀ ^ k) _).symm
          rw [hpart_S]
          have hlo : ∑ n' ∈ S_lo, (n' : ℝ) ^ (-s₀) ≤ 1 := by
            have hcard : S_lo.card ≤ 1 := by
              refine card_le_one.mpr fun x hx y hy => ?_
              have hx1 : 1 ≤ x := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
              have hx2 : x ≤ q₀ ^ k := (mem_filter.mp hx).2
              have hxm : x % (q₀ ^ k) = (a + m) % (q₀ ^ k) := (mem_filter.mp (mem_filter.mp hx).1).2
              have hy1 : 1 ≤ y := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
              have hy2 : y ≤ q₀ ^ k := (mem_filter.mp hy).2
              have hym : y % (q₀ ^ k) = (a + m) % (q₀ ^ k) := (mem_filter.mp (mem_filter.mp hy).1).2
              have hdivx : x / (q₀ ^ k) = if x = q₀ ^ k then 1 else 0 := by
                split_ifs with h
                · rw [h, Nat.div_self hqk_pos]
                · exact Nat.div_eq_of_lt (by omega)
              have hdivy : y / (q₀ ^ k) = if y = q₀ ^ k then 1 else 0 := by
                split_ifs with h
                · rw [h, Nat.div_self hqk_pos]
                · exact Nat.div_eq_of_lt (by omega)
              have heqm : x % (q₀ ^ k) = y % (q₀ ^ k) := hxm.trans hym.symm
              by_cases hxEq : x = q₀ ^ k <;> by_cases hyEq : y = q₀ ^ k
              · omega
              · rw [hxEq, Nat.mod_self] at heqm
                have : y % (q₀ ^ k) = y := Nat.mod_eq_of_lt (by omega)
                omega
              · rw [hyEq, Nat.mod_self] at heqm
                have : x % (q₀ ^ k) = x := Nat.mod_eq_of_lt (by omega)
                omega
              · have hxmod : x % (q₀ ^ k) = x := Nat.mod_eq_of_lt (by omega)
                have hymod : y % (q₀ ^ k) = y := Nat.mod_eq_of_lt (by omega)
                omega
            calc ∑ n' ∈ S_lo, (n' : ℝ) ^ (-s₀)
                ≤ ∑ _n' ∈ S_lo, (1 : ℝ) := sum_le_sum fun n' hn' => by
                  have h1 : (1 : ℝ) ≤ (n' : ℝ) := by
                    exact_mod_cast (mem_Ico.mp (mem_filter.mp (mem_filter.mp hn').1).1).1
                  exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : -s₀ ≤ 0)).trans_eq (Real.rpow_zero _)
              _ = (S_lo.card : ℝ) := by simp
              _ ≤ 1 := by exact_mod_cast hcard
          have hhi : ∑ n' ∈ S_hi, (n' : ℝ) ^ (-s₀) ≤
              (1 / ((q₀ ^ k : ℕ) : ℝ)) * (Real.log ((N₀ + 2 * H : ℕ) : ℝ) + 1) := by
            let phi : ℕ → ℕ := fun n' => (n' - 1) / (q₀ ^ k)
            have hmaps : ∀ n' ∈ S_hi, phi n' ∈ Icc 1 (N₀ + 2 * H) := by
              intro n' hn'
              have hlt : n' < N₀ + m := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hn').1).1).2
              have hgt : q₀ ^ k < n' := by have := (mem_filter.mp hn').2; omega
              refine mem_Icc.mpr ⟨?_, ?_⟩
              · exact Nat.div_pos (by omega) hqk_pos
              · exact (Nat.div_le_self _ _).trans (by omega)
            have hinj : Set.InjOn phi S_hi := by
              intro x hx y hy hxy
              have hx1 : 1 ≤ x := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
              have hy1 : 1 ≤ y := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
              have hxm : x % (q₀ ^ k) = (a + m) % (q₀ ^ k) := (mem_filter.mp (mem_filter.mp hx).1).2
              have hym : y % (q₀ ^ k) = (a + m) % (q₀ ^ k) := (mem_filter.mp (mem_filter.mp hy).1).2
              have hmod1 : (x - 1) % (q₀ ^ k) = (y - 1) % (q₀ ^ k) := by
                rw [← ZMod.natCast_eq_natCast_iff'] at hxm hym ⊢
                have hx' : ((x - 1 : ℕ) : ZMod (q₀ ^ k)) + 1 = (x : ZMod (q₀ ^ k)) := by
                  have := congrArg (fun z : ℕ => (z : ZMod (q₀ ^ k))) (Nat.sub_add_cancel hx1)
                  simpa [Nat.cast_add] using this
                have hy' : ((y - 1 : ℕ) : ZMod (q₀ ^ k)) + 1 = (y : ZMod (q₀ ^ k)) := by
                  have := congrArg (fun z : ℕ => (z : ZMod (q₀ ^ k))) (Nat.sub_add_cancel hy1)
                  simpa [Nat.cast_add] using this
                have : ((x - 1 : ℕ) : ZMod (q₀ ^ k)) + 1 = ((y - 1 : ℕ) : ZMod (q₀ ^ k)) + 1 := by
                  rw [hx', hy', hxm, hym]
                exact add_right_cancel this
              have hsub_eq : x - 1 = y - 1 := by
                have h1 := Nat.div_add_mod (x - 1) (q₀ ^ k)
                have h2 := Nat.div_add_mod (y - 1) (q₀ ^ k)
                dsimp [phi] at hxy
                rw [hxy, hmod1] at h1; omega
              omega
            have hle_j : ∑ n' ∈ S_hi, (n' : ℝ) ^ (-s₀) ≤
                ∑ n' ∈ S_hi, (1 / ((q₀ ^ k : ℕ) : ℝ)) * (1 / ((phi n' : ℕ) : ℝ)) := by
              refine sum_le_sum fun n' hn' => ?_
              have hgt : q₀ ^ k < n' := by have := (mem_filter.mp hn').2; omega
              have hphi_pos : 1 ≤ phi n' := Nat.div_pos (by omega) hqk_pos
              have hmul_le : (q₀ ^ k) * phi n' ≤ n' :=
                (Nat.mul_div_le (n' - 1) (q₀ ^ k)).trans (Nat.sub_le n' 1)
              have hpos_m : (0 : ℝ) < (((q₀ ^ k) * phi n' : ℕ) : ℝ) := by
                exact_mod_cast Nat.mul_pos hqk_pos hphi_pos
              calc (n' : ℝ) ^ (-s₀)
                  ≤ (n' : ℝ) ^ (-1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n' by omega)) (by linarith)
                _ = 1 / (n' : ℝ) := by rw [Real.rpow_neg_one, one_div]
                _ ≤ 1 / (((q₀ ^ k) * phi n' : ℕ) : ℝ) :=
                    one_div_le_one_div_of_le hpos_m (by exact_mod_cast hmul_le)
                _ = (1 / ((q₀ ^ k : ℕ) : ℝ)) * (1 / ((phi n' : ℕ) : ℝ)) := by
                    push_cast; rw [one_div_mul_one_div]
            calc ∑ n' ∈ S_hi, (n' : ℝ) ^ (-s₀)
                ≤ ∑ n' ∈ S_hi, (1 / ((q₀ ^ k : ℕ) : ℝ)) * (1 / ((phi n' : ℕ) : ℝ)) := hle_j
              _ ≤ ∑ j ∈ Icc 1 (N₀ + 2 * H), (1 / ((q₀ ^ k : ℕ) : ℝ)) * (1 / (j : ℝ)) := by
                  rw [← sum_image (f := fun j : ℕ => (1 / ((q₀ ^ k : ℕ) : ℝ)) * (1 / (j : ℝ))) hinj]
                  exact sum_le_sum_of_subset_of_nonneg
                    (image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
              _ = (1 / ((q₀ ^ k : ℕ) : ℝ)) * ∑ j ∈ Icc 1 (N₀ + 2 * H), (1 / (j : ℝ)) := by
                  rw [← mul_sum]
              _ ≤ (1 / ((q₀ ^ k : ℕ) : ℝ)) * (Real.log ((N₀ + 2 * H : ℕ) : ℝ) + 1) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  have hh := harmonic_sum_le_log_add_one (N₀ + 2 * H)
                  have hmax : max (1 : ℝ) ((N₀ + 2 * H : ℕ) : ℝ) = ((N₀ + 2 * H : ℕ) : ℝ) :=
                    max_eq_right (by exact_mod_cast (show 1 ≤ N₀ + 2 * H by omega))
                  rw [hmax] at hh
                  exact hh
          linarith
  let d : ℕ := Nat.gcd (a + m) (q₀ ^ k)
  let M : ℕ := q₀ ^ k / d
  let b : ℕ := (a + m) / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd_dvd_am : d ∣ a + m := Nat.gcd_dvd_left _ _
  have hd_dvd_qk : d ∣ q₀ ^ k := Nat.gcd_dvd_right _ _
  have hd_dvd_qk1 : d ∣ q₀ ^ (k - 1) := by
    rw [← Nat.factorization_le_iff_dvd hd_pos.ne' (pow_pos hq0_pos _).ne']
    intro p
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ q₀
      · have hnot : ¬ p ^ k ∣ a + m := hgood p hp hpd m hm
        have hlt : (a + m).factorization p < k := by
          by_contra hge; push Not at hge
          exact hnot ((pow_dvd_pow p hge).trans (Nat.ordProj_dvd (a + m) p))
        have hd_le_am : d.factorization p ≤ (a + m).factorization p :=
          (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega)).mpr hd_dvd_am p
        have hq_vp : 1 ≤ q₀.factorization p := Nat.Prime.factorization_pos_of_dvd hp hq0_pos.ne' hpd
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        exact (show d.factorization p ≤ k - 1 by omega).trans (Nat.le_mul_of_pos_right _ hq_vp)
      · have hnd : ¬ p ∣ d := fun h => hpd (hp.dvd_of_dvd_pow (h.trans hd_dvd_qk))
        rw [Nat.factorization_eq_zero_of_not_dvd hnd]; exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hdM : d * M = q₀ ^ k := Nat.mul_div_cancel' hd_dvd_qk
  have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd hqk_pos hd_dvd_qk) hd_pos
  haveI : NeZero M := ⟨hM_pos.ne'⟩
  have hq0_dvd_M : q₀ ∣ M := by
    rcases hd_dvd_qk1 with ⟨r, hr⟩
    have hpow : q₀ ^ k = q₀ ^ (k - 1) * q₀ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hmul : d * M = d * (r * q₀) := by rw [hdM, hpow, hr]; ring
    have hMeq : M = r * q₀ := Nat.eq_of_mul_eq_mul_left hd_pos hmul
    exact ⟨r, by rw [hMeq, mul_comm]⟩
  have hM_dvd_qk : M ∣ q₀ ^ k := ⟨d, by rw [← hdM, mul_comm]⟩
  have hcop_eq : ∀ n : ℕ, Nat.Coprime n M ↔ Nat.Coprime n q₀ := by
    intro n
    constructor
    · exact fun hc => hc.coprime_dvd_right hq0_dvd_M
    · intro hc
      have hpow : Nat.Coprime n (q₀ ^ k) := hc.pow_right k
      exact hpow.coprime_dvd_right hM_dvd_qk
  have hb_cop : Nat.Coprime b q₀ := by
    have h1 : Nat.Coprime b M := Nat.coprime_div_gcd_div_gcd hd_pos
    exact (hcop_eq b).mp h1
  have hdb : d * b = a + m := Nat.mul_div_cancel' hd_dvd_am
  have hhd_eq1 : h d = 1 := by
    have hprime_dvd : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q₀ :=
      fun p hp hpd => hp.dvd_of_dvd_pow (hpd.trans hd_dvd_qk)
    have h1 : ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, p.Prime → p ∣ n → p ∣ q₀) → h n = 1 := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn1 hfn
        by_cases h1 : n = 1
        · subst h1; exact map_one h
        · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
          rcases hpn with ⟨n', rfl⟩
          have hn'1 : 1 ≤ n' := Nat.pos_of_ne_zero (by rintro rfl; simp at hn1)
          have hn'lt : n' < p * n' := lt_mul_of_one_lt_left (by omega) hp.one_lt
          rw [map_mul, hh_q0 p hp (hfn p hp (dvd_mul_right p n')), one_mul]
          exact ih n' hn'lt hn'1 (fun q hq hqn' => hfn q hq (dvd_mul_of_dvd_right hqn' p))
    exact h1 d hd_pos hprime_dvd
  let S_ap : ℂ := ∑' u : ℕ, if 1 ≤ u ∧ u % M = b % M then h u * Complex.ofReal ((u : ℝ) ^ (-s₀)) else 0
  have hT3_eq : T3 = Complex.ofReal ((d : ℝ) ^ (-s₀)) * S_ap := by
    rw [← tsum_mul_left]
    refine tsum_eq_tsum_of_ne_zero_bij
      (f := fun n' : ℕ => if 1 ≤ n' ∧ n' % (q₀ ^ k) = (a + m) % (q₀ ^ k) then h n' * Complex.ofReal ((n' : ℝ) ^ (-s₀)) else 0)
      (g := fun u : ℕ => Complex.ofReal ((d : ℝ) ^ (-s₀)) * (if 1 ≤ u ∧ u % M = b % M then h u * Complex.ofReal ((u : ℝ) ^ (-s₀)) else 0))
      (i := fun x => d * x.1)
      (fun x y hxy => Subtype.ext (Nat.eq_of_mul_eq_mul_left hd_pos hxy))
      (fun n' hn' => ?_) (fun x => ?_)
    · have hcond : 1 ≤ n' ∧ n' % (q₀ ^ k) = (a + m) % (q₀ ^ k) := by
        by_contra hc; exact hn' (by simp [hc])
      have hd_dvd_n' : d ∣ n' := by
        have h1 : n' % d = (a + m) % d := by
          have := congrArg (fun z => z % d) hcond.2
          rwa [Nat.mod_mod_of_dvd n' hd_dvd_qk, Nat.mod_mod_of_dvd (a + m) hd_dvd_qk] at this
        rw [Nat.dvd_iff_mod_eq_zero, h1, ← Nat.dvd_iff_mod_eq_zero]
        exact hd_dvd_am
      let u := n' / d
      have hdu : d * u = n' := Nat.mul_div_cancel' hd_dvd_n'
      have hu1 : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_n') hd_pos
      have humod : u % M = b % M := by
        have h1 : (d * u) % (d * M) = (d * b) % (d * M) := by rw [hdu, hdb, hdM]; exact hcond.2
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
        exact Nat.eq_of_mul_eq_mul_left hd_pos h1
      have hne_u : Complex.ofReal ((d : ℝ) ^ (-s₀)) * (if 1 ≤ u ∧ u % M = b % M then h u * Complex.ofReal ((u : ℝ) ^ (-s₀)) else 0) ≠ 0 := by
        rw [if_pos ⟨hu1, humod⟩]
        have hmul : Complex.ofReal ((d : ℝ) ^ (-s₀)) * (h u * Complex.ofReal ((u : ℝ) ^ (-s₀))) = h n' * Complex.ofReal ((n' : ℝ) ^ (-s₀)) := by
          rw [← hdu, map_mul, hhd_eq1, one_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg u)]
          push_cast; ring
        rw [hmul]
        simpa [hcond] using hn'
      exact ⟨⟨u, hne_u⟩, hdu⟩
    · have hcond : 1 ≤ x.1 ∧ x.1 % M = b % M := by
        by_contra hc; exact x.2 (by simp [hc])
      have hdx1 : 1 ≤ d * x.1 := Nat.mul_pos hd_pos hcond.1
      have hdxmod : (d * x.1) % (q₀ ^ k) = (a + m) % (q₀ ^ k) := by
        have h1 : (d * x.1) % (d * M) = (d * b) % (d * M) := by
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hcond.2]
        rwa [hdM, hdb] at h1
      rw [if_pos ⟨hdx1, hdxmod⟩, if_pos ⟨hcond.1, hcond.2⟩, map_mul, hhd_eq1, one_mul,
        Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg x.1)]
      push_cast; ring
  have hequi := equidist_h_coprime_ap hcop_eq hb_cop hQ hX100 hh_norm hh_dist
  have htot_eq : d * M.totient = (q₀ ^ k).totient := by
    rw [← hdM]
    exact (totient_mul_eq_mul_totient_of_prime_dvd d M hd_pos
      (fun p hp hpd => (hp.dvd_of_dvd_pow (hpd.trans hd_dvd_qk)).trans hq0_dvd_M)).symm
  have hstepC : ‖T3 - Complex.ofReal ((d : ℝ) ^ (-s₀)) * ((1 / (M.totient : ℝ) : ℂ) * L₀)‖ ≤
      ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [hT3_eq, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    have hd_rpow1 : (d : ℝ) ^ (-s₀) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd_pos) (by linarith : -s₀ ≤ 0)).trans_eq (Real.rpow_zero _)
    have hM_le_qk : (M : ℝ) ≤ ((q₀ ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd hqk_pos hM_dvd_qk
    calc (d : ℝ) ^ (-s₀) * ‖S_ap - (1 / (M.totient : ℝ) : ℂ) * L₀‖
        ≤ 1 * ((M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hd_rpow1 hequi (norm_nonneg _) zero_le_one
      _ = (M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := one_mul _
      _ ≤ ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
          gcongr
  have hstepD : ‖Complex.ofReal ((d : ℝ) ^ (-s₀)) * ((1 / (M.totient : ℝ) : ℂ) * L₀) -
      (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * L₀‖ ≤ 2 * Real.log ((q₀ ^ k : ℕ) : ℝ) := by
    have hphi_qk_pos : (0 : ℝ) < ((q₀ ^ k).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqk_pos
    have hphi_M_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM_pos
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hcoeff : (d : ℝ) ^ (-s₀) * (1 / (M.totient : ℝ)) - 1 / ((q₀ ^ k).totient : ℝ) =
        (((d : ℝ) ^ (-(1 / Real.log (X : ℝ))) - 1) / ((q₀ ^ k).totient : ℝ)) := by
      have htotR : (d : ℝ) * (M.totient : ℝ) = ((q₀ ^ k).totient : ℝ) := by exact_mod_cast htot_eq
      have hrpow_split : (d : ℝ) ^ (-s₀) = (d : ℝ) ^ (-1 : ℝ) * (d : ℝ) ^ (-(1 / Real.log (X : ℝ))) := by
        rw [← Real.rpow_add hd_posR]; congr 1; simp only [s₀]; ring
      rw [hrpow_split, Real.rpow_neg_one, ← htotR]
      field_simp [hd_posR.ne', hphi_M_pos.ne']
    have hfac : Complex.ofReal ((d : ℝ) ^ (-s₀)) * ((1 / (M.totient : ℝ) : ℂ) * L₀) -
        (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * L₀ =
        ((((d : ℝ) ^ (-(1 / Real.log (X : ℝ))) - 1) / ((q₀ ^ k).totient : ℝ) : ℝ) : ℂ) * L₀ := by
      rw [← hcoeff]; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_real]
    have hL0_up : ‖L₀‖ ≤ 2 * Real.log (X : ℝ) := (L0_norm_bounds hQ hq0Q hX100 hh_norm hh_dist).2
    have h1_sub_exp : |(d : ℝ) ^ (-(1 / Real.log (X : ℝ))) - 1| ≤ Real.log ((q₀ ^ k : ℕ) : ℝ) / Real.log (X : ℝ) := by
      rw [Real.rpow_def_of_pos hd_posR]
      have harg_le0 : Real.log (d : ℝ) * -(1 / Real.log (X : ℝ)) ≤ 0 := by
        have hld : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd_pos)
        have : -(1 / Real.log (X : ℝ)) ≤ 0 := by
          have : 0 < 1 / Real.log (X : ℝ) := by positivity
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hld this
      have hexp_le1 : Real.exp (Real.log (d : ℝ) * -(1 / Real.log (X : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr harg_le0
      have hexp_ge : 1 + Real.log (d : ℝ) * -(1 / Real.log (X : ℝ)) ≤
          Real.exp (Real.log (d : ℝ) * -(1 / Real.log (X : ℝ))) := by
        linarith [Real.add_one_le_exp (Real.log (d : ℝ) * -(1 / Real.log (X : ℝ)))]
      rw [abs_of_nonpos (by linarith)]
      have hld_le : Real.log (d : ℝ) ≤ Real.log ((q₀ ^ k : ℕ) : ℝ) :=
        Real.log_le_log hd_posR (by exact_mod_cast Nat.le_of_dvd hqk_pos hd_dvd_qk)
      have hmul_div : Real.log (d : ℝ) * -(1 / Real.log (X : ℝ)) = -(Real.log (d : ℝ) / Real.log (X : ℝ)) := by ring
      calc -(Real.exp (Real.log (d : ℝ) * -(1 / Real.log (X : ℝ))) - 1)
          ≤ Real.log (d : ℝ) / Real.log (X : ℝ) := by linarith
        _ ≤ Real.log ((q₀ ^ k : ℕ) : ℝ) / Real.log (X : ℝ) :=
            div_le_div_of_nonneg_right hld_le hlogX_pos.le
    have hphi_ge1 : (1 : ℝ) ≤ ((q₀ ^ k).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqk_pos
    calc ‖((d : ℝ) ^ (-(1 / Real.log (X : ℝ))) - 1) / ((q₀ ^ k).totient : ℝ)‖ * ‖L₀‖
        = (|(d : ℝ) ^ (-(1 / Real.log (X : ℝ))) - 1| / ((q₀ ^ k).totient : ℝ)) * ‖L₀‖ := by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hphi_qk_pos]
      _ ≤ (Real.log ((q₀ ^ k : ℕ) : ℝ) / Real.log (X : ℝ) / 1) * (2 * Real.log (X : ℝ)) := by
          refine mul_le_mul (div_le_div₀ (by positivity) h1_sub_exp zero_lt_one hphi_ge1)
            hL0_up (norm_nonneg _) (by positivity)
      _ = 2 * Real.log ((q₀ ^ k : ℕ) : ℝ) := by field_simp [hlogX_pos.ne']
  have htri : T1 - (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * L₀ =
      (T1 - T2) + (T2 - T3) + (T3 - Complex.ofReal ((d : ℝ) ^ (-s₀)) * ((1 / (M.totient : ℝ) : ℂ) * L₀)) +
      (Complex.ofReal ((d : ℝ) ^ (-s₀)) * ((1 / (M.totient : ℝ) : ℂ) * L₀) - (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * L₀) := by ring
  rw [htri]
  have h1 := norm_add_le ((T1 - T2) + (T2 - T3) + (T3 - Complex.ofReal ((d : ℝ) ^ (-s₀)) * ((1 / (M.totient : ℝ) : ℂ) * L₀)))
    (Complex.ofReal ((d : ℝ) ^ (-s₀)) * ((1 / (M.totient : ℝ) : ℂ) * L₀) - (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * L₀)
  have h2 := norm_add_le ((T1 - T2) + (T2 - T3))
    (T3 - Complex.ofReal ((d : ℝ) ^ (-s₀)) * ((1 / (M.totient : ℝ) : ℂ) * L₀))
  have h3 := norm_add_le (T1 - T2) (T2 - T3)
  linarith
lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp ((θ : ℂ) * Complex.I) - 1 := by congr 2; ring
  rw [h1, Complex.exp_mul_I]
  have hnorm : ‖Complex.cos θ + Complex.sin θ * Complex.I - 1‖ ^ 2 =
      (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.cos_ofReal_im, Complex.one_im]
    ring
  have htrig : (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this; nlinarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this; exact this
    rw [hcos, hsin]; nlinarith
  have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq2 : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
  have hle_sq : ‖Complex.cos θ + Complex.sin θ * Complex.I - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hnorm, htrig, sq_abs]; linarith
  nlinarith [norm_nonneg (Complex.cos θ + Complex.sin θ * Complex.I - 1), abs_nonneg θ]
lemma good_class_weight_bound {q₀ k X N₀ : ℕ} [NeZero q₀] (hX100 : 100 ≤ X)
    (hqk_lt_N0 : q₀ ^ k < N₀) (a : ℕ) :
    let s₀ : ℝ := 1 + 1 / Real.log (X : ℝ)
    Summable (fun n : ℕ => if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then (n : ℝ) ^ (-s₀) else 0) ∧
    (∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then (n : ℝ) ^ (-s₀) else 0) ≤
      (2 / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (X : ℝ) := by
  intro s₀
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have hX100R : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
    have h1 : Real.exp 1 < (X : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < X by omega))).mpr h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hs0 : 1 < s₀ := by simp only [s₀]; linarith [show 0 < 1 / Real.log (X : ℝ) by positivity]
  have hqk_pos : 0 < q₀ ^ k := pow_pos (NeZero.pos q₀) k
  have hsum_rpow : Summable (fun n : ℕ => (n : ℝ) ^ (-s₀)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs0)
  have hsw : Summable (fun n : ℕ => if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then (n : ℝ) ^ (-s₀) else 0) :=
    hsum_rpow.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; positivity])
  refine ⟨hsw, ?_⟩
  have hpart : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then (n : ℝ) ^ (-s₀) else 0) ≤
        (1 / ((q₀ ^ k : ℕ) : ℝ)) * (1 + 1 / (s₀ - 1)) := by
    intro N
    let S := (Finset.range N).filter (fun n => N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k))
    rw [← sum_filter]
    let phi : ℕ → ℕ := fun n => (n - 1) / (q₀ ^ k)
    have hinj : Set.InjOn phi S := by
      intro x hx y hy hxy
      have hx1 : 1 ≤ x := by have := (mem_filter.mp hx).2.1; omega
      have hy1 : 1 ≤ y := by have := (mem_filter.mp hy).2.1; omega
      have hxm : x % (q₀ ^ k) = a % (q₀ ^ k) := (mem_filter.mp hx).2.2
      have hym : y % (q₀ ^ k) = a % (q₀ ^ k) := (mem_filter.mp hy).2.2
      have hmod1 : (x - 1) % (q₀ ^ k) = (y - 1) % (q₀ ^ k) := by
        rw [← ZMod.natCast_eq_natCast_iff'] at hxm hym ⊢
        have hx' : ((x - 1 : ℕ) : ZMod (q₀ ^ k)) + 1 = (x : ZMod (q₀ ^ k)) := by
          have := congrArg (fun z : ℕ => (z : ZMod (q₀ ^ k))) (Nat.sub_add_cancel hx1)
          simpa [Nat.cast_add] using this
        have hy' : ((y - 1 : ℕ) : ZMod (q₀ ^ k)) + 1 = (y : ZMod (q₀ ^ k)) := by
          have := congrArg (fun z : ℕ => (z : ZMod (q₀ ^ k))) (Nat.sub_add_cancel hy1)
          simpa [Nat.cast_add] using this
        exact add_right_cancel (by rw [hx', hy', hxm, hym])
      have h1 := Nat.div_add_mod (x - 1) (q₀ ^ k)
      have h2 := Nat.div_add_mod (y - 1) (q₀ ^ k)
      dsimp [phi] at hxy
      rw [hxy, hmod1] at h1; omega
    have hterm : ∀ n ∈ S, (n : ℝ) ^ (-s₀) ≤
        (1 / ((q₀ ^ k : ℕ) : ℝ)) * (if phi n = 0 then (0 : ℝ) else ((phi n : ℕ) : ℝ) ^ (-s₀)) := by
      intro n hn
      have hN : N₀ ≤ n := (mem_filter.mp hn).2.1
      have hgt : q₀ ^ k < n := lt_of_lt_of_le hqk_lt_N0 hN
      have hphi_pos : 1 ≤ phi n := Nat.div_pos (by omega) hqk_pos
      rw [if_neg (by omega)]
      have hmul_le : (q₀ ^ k) * phi n ≤ n :=
        (Nat.mul_div_le (n - 1) (q₀ ^ k)).trans (Nat.sub_le n 1)
      have hpos_m : (0 : ℝ) < (((q₀ ^ k) * phi n : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hqk_pos hphi_pos
      have hqk_rpow : ((q₀ ^ k : ℕ) : ℝ) ^ (-s₀) ≤ 1 / ((q₀ ^ k : ℕ) : ℝ) := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hqk_pos) (by linarith)
      calc (n : ℝ) ^ (-s₀)
          ≤ (((q₀ ^ k) * phi n : ℕ) : ℝ) ^ (-s₀) :=
            Real.rpow_le_rpow_of_nonpos hpos_m (by exact_mod_cast hmul_le) (by linarith)
        _ = ((q₀ ^ k : ℕ) : ℝ) ^ (-s₀) * ((phi n : ℕ) : ℝ) ^ (-s₀) := by
            rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        _ ≤ (1 / ((q₀ ^ k : ℕ) : ℝ)) * ((phi n : ℕ) : ℝ) ^ (-s₀) :=
            mul_le_mul_of_nonneg_right hqk_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsum_R : Summable (fun j : ℕ => if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-s₀)) :=
      hsum_rpow.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [positivity; exact le_rfl])
    calc ∑ n ∈ S, (n : ℝ) ^ (-s₀)
        ≤ ∑ n ∈ S, (1 / ((q₀ ^ k : ℕ) : ℝ)) * (if phi n = 0 then (0 : ℝ) else ((phi n : ℕ) : ℝ) ^ (-s₀)) :=
          sum_le_sum hterm
      _ = (1 / ((q₀ ^ k : ℕ) : ℝ)) * ∑ n ∈ S, (if phi n = 0 then (0 : ℝ) else ((phi n : ℕ) : ℝ) ^ (-s₀)) := by
          rw [← mul_sum]
      _ = (1 / ((q₀ ^ k : ℕ) : ℝ)) * ∑ j ∈ S.image phi, (if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-s₀)) := by
          congr 1; exact (sum_image (f := fun j : ℕ => if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-s₀)) hinj).symm
      _ ≤ (1 / ((q₀ ^ k : ℕ) : ℝ)) * ∑' j : ℕ, (if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-s₀)) :=
          mul_le_mul_of_nonneg_left (Summable.sum_le_tsum _ (fun _ _ => by split_ifs <;> positivity) hsum_R)
            (by positivity)
      _ ≤ (1 / ((q₀ ^ k : ℕ) : ℝ)) * (1 + 1 / (s₀ - 1)) :=
          mul_le_mul_of_nonneg_left (tsum_nat_rpow_neg_le hs0) (by positivity)
  have hlim := le_of_tendsto hsw.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)
  have hs0_sub : 1 / (s₀ - 1) = Real.log (X : ℝ) := by
    simp only [s₀, add_sub_cancel_left, one_div_one_div]
  rw [hs0_sub] at hlim
  calc (∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then (n : ℝ) ^ (-s₀) else 0)
      ≤ (1 / ((q₀ ^ k : ℕ) : ℝ)) * (1 + Real.log (X : ℝ)) := hlim
    _ ≤ (1 / ((q₀ ^ k : ℕ) : ℝ)) * (2 * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (2 / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (X : ℝ) := by ring

/- ### Group 1: MonoidWithZeroHom and DirichletCharacter wrappers -/

lemma chi_mod_eq {q : ℕ} (_hq : 1 ≤ q) (χ : ℕ → ℂ) (hper : ∀ n : ℕ, χ (n + q) = χ n) :
    ∀ n : ℕ, χ (n % q) = χ n := by
  have hstep : ∀ k r : ℕ, χ (r + k * q) = χ r := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      rw [show r + (k + 1) * q = (r + k * q) + q by ring, hper, ih]
  intro n
  have hdiv := Nat.mod_add_div n q
  conv_rhs => rw [← hdiv, mul_comm, hstep (n / q) (n % q)]

noncomputable def mkDirichletChar (q : ℕ) (hq : 1 ≤ q) (χ : ℕ → ℂ)
    (h1 : χ 1 = 1) (hmul : ∀ a b : ℕ, χ (a * b) = χ a * χ b)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hncop : ∀ n : ℕ, ¬ Nat.Coprime n q → χ n = 0) :
    DirichletCharacter ℂ q where
  toFun x := χ x.val
  map_one' := by
    have : NeZero q := ⟨by omega⟩
    by_cases hq1 : q = 1
    · subst hq1
      have h10 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
      rw [h10, ZMod.val_zero]
      have h0 : χ 0 = χ 1 := by simpa using (hper 0).symm
      rw [h0, h1]
    · have : Fact (1 < q) := ⟨by omega⟩
      rw [ZMod.val_one, h1]
  map_mul' x y := by
    have : NeZero q := ⟨by omega⟩
    rw [ZMod.val_mul, chi_mod_eq hq χ hper (x.val * y.val), hmul]
  map_nonunit' x hx := by
    have : NeZero q := ⟨by omega⟩
    apply hncop
    intro hcop
    apply hx
    have hunit : IsUnit ((x.val : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime x.val q).mpr hcop
    simp [ZMod.natCast_zmod_val] at hunit ⊢; exact hunit

lemma mkDirichletChar_apply_nat {q : ℕ} (hq : 1 ≤ q) (χ : ℕ → ℂ)
    (h1 : χ 1 = 1) (hmul : ∀ a b : ℕ, χ (a * b) = χ a * χ b)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hncop : ∀ n : ℕ, ¬ Nat.Coprime n q → χ n = 0) (n : ℕ) :
    mkDirichletChar q hq χ h1 hmul hper hncop (n : ZMod q) = χ n := by
  have : NeZero q := ⟨by omega⟩
  change χ ((n : ZMod q).val) = χ n
  rw [ZMod.val_natCast, chi_mod_eq hq χ hper n]

noncomputable def mkCMulHom (g : ℕ → ℂ) (hg1 : g 1 = 1)
    (hgmul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → g (a * b) = g a * g b) :
    ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else g n
  map_zero' := by simp
  map_one' := by simp [hg1]
  map_mul' a b := by
    by_cases ha : a = 0
    · subst ha; simp
    by_cases hb : b = 0
    · subst hb; simp
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [ha, hb, hab, ↓reduceIte]
    exact hgmul a b (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)

lemma primitive_factorize_all
    (g : ℕ →*₀ ℂ) (hg : ∀ n, 1 ≤ n → ‖g n‖ = 1)
    (q : ℕ) (hq1 : 1 ≤ q) (χ : DirichletCharacter ℂ q) (t Q : ℝ)
    (hqQ : (q : ℝ) ≤ Q)
    (hdist : ∀ X : ℕ, ∑ p ∈ (Icc 1 X).filter Nat.Prime,
      (1 - (g p * star (χ (p : ZMod q)) *
        Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) ≤ Q) :
    ∃ (q₀ : ℕ) (_ : NeZero q₀) (χ₀ : DirichletCharacter ℂ q₀) (tildeχ h : ℕ →*₀ ℂ),
      1 ≤ q₀ ∧ q₀ ∣ q ∧ (q₀ : ℝ) ≤ Q ∧ χ₀.IsPrimitive ∧
      (∀ n, 1 ≤ n → ‖tildeχ n‖ = 1) ∧
      (∀ p, p.Prime → ¬ p ∣ q₀ → tildeχ p = χ₀ (p : ZMod q₀)) ∧
      (∀ n, 1 ≤ n → ‖h n‖ = 1) ∧
      (∀ p, p.Prime → p ∣ q₀ → h p = 1) ∧
      (∀ n, 1 ≤ n → g n = tildeχ n * Complex.exp (Complex.I * t * Real.log (n : ℝ)) * h n) ∧
      (∀ X : ℕ, ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) ≤ 2 * Q) := by
  have : NeZero q := ⟨by omega⟩
  let q₀ : ℕ := χ.conductor
  have hq0_dvd : q₀ ∣ q := χ.conductor_dvd_level
  have hq0_pos : 0 < q₀ := Nat.pos_of_dvd_of_pos hq0_dvd (by omega)
  have hne0 : NeZero q₀ := ⟨hq0_pos.ne'⟩
  have hq0_le : q₀ ≤ q := Nat.le_of_dvd (by omega) hq0_dvd
  let χ₀ : DirichletCharacter ℂ q₀ := χ.primitiveCharacter
  have hprim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  let tv : ℕ → ℂ := fun p =>
    if ¬ p ∣ q₀ then χ₀ (p : ZMod q₀)
    else g p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))
  let hv : ℕ → ℂ := fun p =>
    if ¬ p ∣ q₀ then g p * star (χ₀ (p : ZMod q₀)) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))
    else 1
  let tildeχ : ℕ →*₀ ℂ := buildCMul tv
  let h : ℕ →*₀ ℂ := buildCMul hv
  have hchi0_norm : ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → ‖χ₀ (p : ZMod q₀)‖ = 1 := by
    intro p hp hnd
    have hcop : Nat.Coprime p q₀ := (hp.coprime_iff_not_dvd).mpr hnd
    exact dirichlet_norm_eq_one_of_isUnit χ₀ ((ZMod.isUnit_iff_coprime p q₀).mpr hcop)
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (Complex.I * x)‖ = 1 := by
    intro x
    simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I x
  have hexp_neg_norm : ∀ x : ℝ, ‖Complex.exp (-Complex.I * x)‖ = 1 := by
    intro x
    have : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I (-x)
  have htv_norm : ∀ p, p.Prime → ‖tv p‖ = 1 := by
    intro p hp; by_cases hpd : p ∣ q₀
    · simp only [tv, hpd, not_true_eq_false, ↓reduceIte]
      rw [norm_mul, hg p hp.one_le, one_mul]
      have : -Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) = -Complex.I * ((t * Real.log (p : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this]; exact hexp_neg_norm _
    · simp only [tv, hpd, not_false_eq_true, ↓reduceIte]
      exact hchi0_norm p hp hpd
  have hhv_norm : ∀ p, p.Prime → ‖hv p‖ = 1 := by
    intro p hp; by_cases hpd : p ∣ q₀
    · simp only [hv, hpd, not_true_eq_false, ↓reduceIte]; exact norm_one
    · simp only [hv, hpd, not_false_eq_true, ↓reduceIte]
      rw [norm_mul, norm_mul, hg p hp.one_le, norm_star, hchi0_norm p hp hpd, one_mul, one_mul]
      have : -Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) = -Complex.I * ((t * Real.log (p : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this]; exact hexp_neg_norm _
  have hfactor : ∀ n, 1 ≤ n → g n = tildeχ n * Complex.exp (Complex.I * t * Real.log (n : ℝ)) * h n := by
    let eHom : ℕ →*₀ ℂ := {
      toFun := fun n => if n = 0 then 0 else Complex.exp (Complex.I * t * Real.log (n : ℝ))
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun m n => by
        by_cases hm : m = 0
        · subst hm; simp
        by_cases hn : n = 0
        · subst hn; simp
        have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        simp only [hm, hn, hmn, ↓reduceIte, Nat.cast_mul]
        rw [Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hn)]
        push_cast; rw [← Complex.exp_add]; congr 1; ring }
    let rhsHom : ℕ →*₀ ℂ := {
      toFun := fun n => tildeχ n * eHom n * h n
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun m n => by simp only [map_mul]; ring }
    have hprime_eq : ∀ p : ℕ, p.Prime → g p = rhsHom p := by
      intro p hp
      change g p = tildeχ p * (if p = 0 then 0 else Complex.exp (Complex.I * ↑t * ↑(Real.log ↑p))) * h p
      rw [if_neg hp.ne_zero, buildCMul_prime tv hp, buildCMul_prime hv hp]
      by_cases hpd : p ∣ q₀
      · simp only [tv, hv, hpd, not_true_eq_false, ↓reduceIte]
        have hexp1 : Complex.exp (-Complex.I * ↑t * ↑(Real.log ↑p)) *
            Complex.exp (Complex.I * ↑t * ↑(Real.log ↑p)) = 1 := by
          rw [← Complex.exp_add]; convert Complex.exp_zero; ring
        calc g p = g p * (Complex.exp (-Complex.I * ↑t * ↑(Real.log ↑p)) *
              Complex.exp (Complex.I * ↑t * ↑(Real.log ↑p))) * 1 := by rw [hexp1]; ring
          _ = g p * Complex.exp (-Complex.I * ↑t * ↑(Real.log ↑p)) *
              Complex.exp (Complex.I * ↑t * ↑(Real.log ↑p)) * 1 := by ring
      · simp only [tv, hv, hpd, not_false_eq_true, ↓reduceIte]
        have hunit : χ₀ (p : ZMod q₀) * star (χ₀ (p : ZMod q₀)) = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hchi0_norm p hp hpd]; norm_num
        have hexp1 : Complex.exp (Complex.I * ↑t * ↑(Real.log ↑p)) *
            Complex.exp (-Complex.I * ↑t * ↑(Real.log ↑p)) = 1 := by
          rw [← Complex.exp_add]; convert Complex.exp_zero; ring
        calc g p = g p * (χ₀ (p : ZMod q₀) * star (χ₀ (p : ZMod q₀))) *
              (Complex.exp (Complex.I * ↑t * ↑(Real.log ↑p)) *
                Complex.exp (-Complex.I * ↑t * ↑(Real.log ↑p))) := by rw [hunit, hexp1]; ring
          _ = χ₀ (p : ZMod q₀) * Complex.exp (Complex.I * ↑t * ↑(Real.log ↑p)) *
              (g p * star (χ₀ (p : ZMod q₀)) * Complex.exp (-Complex.I * ↑t * ↑(Real.log ↑p))) := by ring
    intro n hn
    have heq := cmul_eq_of_prime_eq hprime_eq hn
    have hn0 : n ≠ 0 := by omega
    simpa [rhsHom, eHom, hn0] using heq
  have hh_dist : ∀ X : ℕ, ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) ≤ 2 * Q := by
    intro X
    have hdiff_le : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) -
        ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          (1 - (g p * star (χ (p : ZMod q)) *
            Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) ≤ (q : ℝ) := by
      rw [← sum_sub_distrib]
      calc ∑ p ∈ (Icc 1 X).filter Nat.Prime,
            ((1 - (h p).re) / (p : ℝ) -
              (1 - (g p * star (χ (p : ZMod q)) *
                Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ))
          ≤ ∑ p ∈ (Icc 1 X).filter Nat.Prime, (if p ∣ q then (1 : ℝ) else 0) := by
            refine sum_le_sum fun p hp => ?_
            have hpp : p.Prime := (mem_filter.mp hp).2
            rw [buildCMul_prime hv hpp]
            by_cases hpdq : p ∣ q
            · rw [if_pos hpdq]
              have hre1 : -1 ≤ (hv p).re := by
                have := neg_le_of_abs_le (Complex.abs_re_le_norm (hv p))
                rw [hhv_norm p hpp] at this; linarith
              have hchi_zero : χ (p : ZMod q) = 0 := by
                apply MulChar.map_nonunit
                rw [ZMod.isUnit_iff_coprime]
                exact fun hcop => hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpdq)
              simp only [hchi_zero, star_zero, mul_zero, zero_mul, Complex.zero_re, sub_zero]
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
              have h1 : (1 - (hv p).re) / (p : ℝ) - 1 / (p : ℝ) = -(hv p).re / (p : ℝ) := by ring
              rw [h1]
              exact (div_le_one (by linarith)).mpr (by linarith)
            · rw [if_neg hpdq]
              have hnd0 : ¬ p ∣ q₀ := fun h => hpdq (h.trans hq0_dvd)
              have hchi_eq : χ (p : ZMod q) = χ₀ (p : ZMod q₀) := by
                have hcopZ : IsCoprime (p : ℤ) (q : ℤ) :=
                  Nat.isCoprime_iff_coprime.mpr ((hpp.coprime_iff_not_dvd).mpr hpdq)
                have hcl := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ hq0_dvd hcopZ
                rw [χ.changeLevel_primitiveCharacter] at hcl
                simpa using hcl
              simp only [hv, hnd0, not_false_eq_true, ↓reduceIte, hchi_eq, sub_self, le_refl]
        _ ≤ ∑ _p ∈ Icc 1 q, (1 : ℝ) := by
            have hsub : ((Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q) ⊆ Icc 1 q := by
              intro p hp
              have hpp : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
              have hpd : p ∣ q := (mem_filter.mp hp).2
              exact mem_Icc.mpr ⟨hpp.one_le, Nat.le_of_dvd (by omega) hpd⟩
            rw [← sum_filter]
            exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zero_le_one
        _ = (q : ℝ) := by simp
    linarith [hdist X]
  exact ⟨q₀, hne0, χ₀, tildeχ, h, hq0_pos, hq0_dvd, le_trans (by exact_mod_cast hq0_le) hqQ,
    hprim, fun n hn => buildCMul_norm_eq_one tv htv_norm hn,
    fun p hp hnd => by rw [buildCMul_prime tv hp]; simp [tv, hnd],
    fun n hn => buildCMul_norm_eq_one hv hhv_norm hn,
    fun p hp hdvd => by rw [buildCMul_prime hv hp]; simp [hv, hdvd],
    hfactor, hh_dist⟩


/- ### Group 2: Binomial cutoff polynomial P(x) -/

noncomputable def binomWeight (R : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Icc (9 * R) (10 * R), ((10 * R).choose j : ℝ) * x ^ j * (1 - x) ^ (10 * R - j)

noncomputable def binomCoeff (R s : ℕ) : ℝ :=
  ∑ j ∈ Icc (9 * R) s,
    ((10 * R).choose j : ℝ) * ((10 * R - j).choose (s - j) : ℝ) * (-1 : ℝ) ^ (s - j)

lemma binomWeight_eq_sum_binomCoeff (R : ℕ) (x : ℝ) :
    binomWeight R x = ∑ s ∈ Icc (9 * R) (10 * R), binomCoeff R s * x ^ s := by
  classical
  unfold binomWeight binomCoeff
  have hexpand : ∀ j ∈ Icc (9 * R) (10 * R),
      ((10 * R).choose j : ℝ) * x ^ j * (1 - x) ^ (10 * R - j) =
        ∑ s ∈ Icc j (10 * R),
          (((10 * R).choose j : ℝ) * ((10 * R - j).choose (s - j) : ℝ) * (-1 : ℝ) ^ (s - j)) * x ^ s := by
    intro j hj
    have hj_le : j ≤ 10 * R := (mem_Icc.mp hj).2
    have hpow : (1 - x) ^ (10 * R - j) =
        ∑ r ∈ Finset.range (10 * R - j + 1),
          ((10 * R - j).choose r : ℝ) * (-1 : ℝ) ^ r * x ^ r := by
      rw [show (1 - x : ℝ) = (-x) + 1 by ring, add_pow]
      refine sum_congr rfl fun r _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [hpow, mul_sum]
    refine Finset.sum_bij (fun r _ => j + r) ?_ ?_ ?_ ?_
    · intro r hr; rw [mem_range] at hr; rw [mem_Icc]; omega
    · intro r1 _ r2 _ h; omega
    · intro s hs; rw [mem_Icc] at hs
      refine ⟨s - j, mem_range.mpr (by omega), by omega⟩
    · intro r _
      have hsub : j + r - j = r := by omega
      rw [hsub, pow_add]
      ring
  rw [sum_congr rfl hexpand]
  have h1 : ∀ j ∈ Icc (9 * R) (10 * R),
      (∑ s ∈ Icc j (10 * R),
        (((10 * R).choose j : ℝ) * ((10 * R - j).choose (s - j) : ℝ) * (-1 : ℝ) ^ (s - j)) * x ^ s) =
      ∑ s ∈ Icc (9 * R) (10 * R),
        if j ≤ s then
          (((10 * R).choose j : ℝ) * ((10 * R - j).choose (s - j) : ℝ) * (-1 : ℝ) ^ (s - j)) * x ^ s
        else 0 := by
    intro j hj
    have hj_ge : 9 * R ≤ j := (mem_Icc.mp hj).1
    rw [← sum_filter]
    refine sum_congr (by ext s; simp only [mem_filter, mem_Icc]; omega) fun _ _ => rfl
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hs_le : s ≤ 10 * R := (mem_Icc.mp hs).2
  rw [sum_mul]
  have h2 : ∑ j ∈ Icc (9 * R) (10 * R),
      (if j ≤ s then
        (((10 * R).choose j : ℝ) * ((10 * R - j).choose (s - j) : ℝ) * (-1 : ℝ) ^ (s - j)) * x ^ s
      else 0) =
      ∑ j ∈ Icc (9 * R) s,
        (((10 * R).choose j : ℝ) * ((10 * R - j).choose (s - j) : ℝ) * (-1 : ℝ) ^ (s - j)) * x ^ s := by
    rw [← sum_filter]
    refine sum_congr (by ext j; simp only [mem_filter, mem_Icc]; omega) fun _ _ => rfl
  exact h2

lemma binomWeight_bounds (R : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binomWeight R x ∧ binomWeight R x ≤ 1 := by
  unfold binomWeight
  have h1x : 0 ≤ 1 - x := by linarith
  have hterm : ∀ j ∈ Finset.range (10 * R + 1),
      0 ≤ ((10 * R).choose j : ℝ) * x ^ j * (1 - x) ^ (10 * R - j) :=
    fun j _ => by positivity
  constructor
  · exact sum_nonneg fun j _ => by positivity
  · have hsub : Icc (9 * R) (10 * R) ⊆ Finset.range (10 * R + 1) := by
      intro j hj; rw [mem_Icc] at hj; exact mem_range.mpr (by omega)
    calc ∑ j ∈ Icc (9 * R) (10 * R), ((10 * R).choose j : ℝ) * x ^ j * (1 - x) ^ (10 * R - j)
        ≤ ∑ j ∈ Finset.range (10 * R + 1), ((10 * R).choose j : ℝ) * x ^ j * (1 - x) ^ (10 * R - j) :=
          sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hterm j hj
      _ = (x + (1 - x)) ^ (10 * R) := by
          rw [add_pow]
          refine sum_congr rfl fun j _ => by ring
      _ = 1 := by ring_nf

lemma binomWeight_tail_le {R : ℕ} (hR : 1 ≤ R) {x : ℝ} (hx0 : 0 ≤ x) (hx25 : x ≤ 2 / 5) :
    binomWeight R x ≤ 4 * (1 / 16 : ℝ) ^ R * x := by
  have hx1 : x ≤ 1 := by linarith
  have h1x : 0 ≤ 1 - x := by linarith
  by_cases hx14 : 1 / 4 ≤ x
  · have hstep : ((2 : ℝ) ^ (9 * R)) * binomWeight R x ≤ (7 / 5 : ℝ) ^ (10 * R) := by
      unfold binomWeight
      rw [mul_sum]
      have hsub : Icc (9 * R) (10 * R) ⊆ Finset.range (10 * R + 1) := by
        intro j hj; rw [mem_Icc] at hj; exact mem_range.mpr (by omega)
      calc ∑ j ∈ Icc (9 * R) (10 * R), (2 : ℝ) ^ (9 * R) * (((10 * R).choose j : ℝ) * x ^ j * (1 - x) ^ (10 * R - j))
          ≤ ∑ j ∈ Icc (9 * R) (10 * R), ((10 * R).choose j : ℝ) * (2 * x) ^ j * (1 - x) ^ (10 * R - j) := by
            refine sum_le_sum fun j hj => ?_
            have hj_ge : 9 * R ≤ j := (mem_Icc.mp hj).1
            have hpow2 : (2 : ℝ) ^ (9 * R) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj_ge
            rw [mul_pow]
            calc (2 : ℝ) ^ (9 * R) * (((10 * R).choose j : ℝ) * x ^ j * (1 - x) ^ (10 * R - j))
                ≤ (2 : ℝ) ^ j * (((10 * R).choose j : ℝ) * x ^ j * (1 - x) ^ (10 * R - j)) :=
                  mul_le_mul_of_nonneg_right hpow2 (by positivity)
              _ = ((10 * R).choose j : ℝ) * ((2 : ℝ) ^ j * x ^ j) * (1 - x) ^ (10 * R - j) := by ring
        _ ≤ ∑ j ∈ Finset.range (10 * R + 1), ((10 * R).choose j : ℝ) * (2 * x) ^ j * (1 - x) ^ (10 * R - j) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (2 * x + (1 - x)) ^ (10 * R) := by
            rw [add_pow]; refine sum_congr rfl fun j _ => by ring
        _ = (1 + x) ^ (10 * R) := by ring_nf
        _ ≤ (7 / 5 : ℝ) ^ (10 * R) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (9 * R) := by positivity
    have hpow_div : (7 / 5 : ℝ) ^ (10 * R) / (2 : ℝ) ^ (9 * R) ≤ (1 / 16 : ℝ) ^ R := by
      have h1 : (7 / 5 : ℝ) ^ (10 * R) = ((7 / 5 : ℝ) ^ 10) ^ R := by rw [← pow_mul]
      have h2 : (2 : ℝ) ^ (9 * R) = ((2 : ℝ) ^ 9) ^ R := by rw [← pow_mul]
      rw [h1, h2, ← div_pow]
      refine pow_le_pow_left₀ (by positivity) (by norm_num) R
    have hbd : binomWeight R x ≤ (1 / 16 : ℝ) ^ R :=
      ((le_div_iff₀' h2pos).mpr hstep).trans hpow_div
    have h4x : (1 : ℝ) ≤ 4 * x := by linarith
    calc binomWeight R x ≤ (1 / 16 : ℝ) ^ R * 1 := by linarith
      _ ≤ (1 / 16 : ℝ) ^ R * (4 * x) := mul_le_mul_of_nonneg_left h4x (by positivity)
      _ = 4 * (1 / 16 : ℝ) ^ R * x := by ring
  · push Not at hx14
    unfold binomWeight
    have hterm : ∀ j ∈ Icc (9 * R) (10 * R),
        ((10 * R).choose j : ℝ) * x ^ j * (1 - x) ^ (10 * R - j) ≤
          ((10 * R).choose j : ℝ) * (4 * x * (1 / 4 : ℝ) ^ (9 * R)) := by
      intro j hj
      have hj_ge : 9 * R ≤ j := (mem_Icc.mp hj).1
      have hj1 : 1 ≤ j := by omega
      have h1x_pow : (1 - x) ^ (10 * R - j) ≤ 1 := pow_le_one₀ h1x (by linarith)
      have hx_pow : x ^ j ≤ 4 * x * (1 / 4 : ℝ) ^ (9 * R) := by
        have hsplit : x ^ j = x * x ^ (j - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
        rw [hsplit]
        have hxjm : x ^ (j - 1) ≤ (1 / 4 : ℝ) ^ (9 * R - 1) := by
          calc x ^ (j - 1) ≤ (1 / 4 : ℝ) ^ (j - 1) := pow_le_pow_left₀ hx0 hx14.le _
            _ ≤ (1 / 4 : ℝ) ^ (9 * R - 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hpow4 : (1 / 4 : ℝ) ^ (9 * R - 1) = 4 * (1 / 4 : ℝ) ^ (9 * R) := by
          conv_rhs => rw [show 9 * R = (9 * R - 1) + 1 by omega, pow_succ]
          ring
        rw [hpow4] at hxjm
        calc x * x ^ (j - 1) ≤ x * (4 * (1 / 4 : ℝ) ^ (9 * R)) :=
              mul_le_mul_of_nonneg_left hxjm hx0
          _ = 4 * x * (1 / 4 : ℝ) ^ (9 * R) := by ring
      calc ((10 * R).choose j : ℝ) * x ^ j * (1 - x) ^ (10 * R - j)
          ≤ ((10 * R).choose j : ℝ) * x ^ j * 1 :=
            mul_le_mul_of_nonneg_left h1x_pow (by positivity)
        _ = ((10 * R).choose j : ℝ) * x ^ j := mul_one _
        _ ≤ ((10 * R).choose j : ℝ) * (4 * x * (1 / 4 : ℝ) ^ (9 * R)) :=
            mul_le_mul_of_nonneg_left hx_pow (by positivity)
    have hsub : Icc (9 * R) (10 * R) ⊆ Finset.range (10 * R + 1) := by
      intro j hj; rw [mem_Icc] at hj; exact mem_range.mpr (by omega)
    have hchoose_sum : ∑ j ∈ Icc (9 * R) (10 * R), ((10 * R).choose j : ℝ) ≤ (2 : ℝ) ^ (10 * R) := by
      have hnat : ∑ j ∈ Finset.range (10 * R + 1), (10 * R).choose j = 2 ^ (10 * R) :=
        Nat.sum_range_choose (10 * R)
      calc ∑ j ∈ Icc (9 * R) (10 * R), ((10 * R).choose j : ℝ)
          ≤ ∑ j ∈ Finset.range (10 * R + 1), ((10 * R).choose j : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (2 : ℝ) ^ (10 * R) := by exact_mod_cast hnat
    calc ∑ j ∈ Icc (9 * R) (10 * R), ((10 * R).choose j : ℝ) * x ^ j * (1 - x) ^ (10 * R - j)
        ≤ ∑ j ∈ Icc (9 * R) (10 * R), ((10 * R).choose j : ℝ) * (4 * x * (1 / 4 : ℝ) ^ (9 * R)) :=
          sum_le_sum hterm
      _ = (∑ j ∈ Icc (9 * R) (10 * R), ((10 * R).choose j : ℝ)) * (4 * x * (1 / 4 : ℝ) ^ (9 * R)) :=
          (sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ (10 * R) * (4 * x * (1 / 4 : ℝ) ^ (9 * R)) :=
          mul_le_mul_of_nonneg_right hchoose_sum (by positivity)
      _ = 4 * (((2 : ℝ) ^ 10 * (1 / 4 : ℝ) ^ 9) ^ R) * x := by
          rw [mul_pow, pow_mul, pow_mul]; ring
      _ ≤ 4 * (1 / 16 : ℝ) ^ R * x := by
          gcongr; norm_num

private lemma choose_mul_eq_add (a b : ℕ) :
    (a + 1) * (a + b + 1).choose (a + 1) = (a + b + 1) * (a + b).choose a := by
  have h := Nat.add_one_mul_choose_eq (a + b) a
  linarith

private lemma choose_mul_symm_eq (a b : ℕ) :
    (b + 1) * (a + b + 1).choose a = (a + b + 1) * (a + b).choose a := by
  have h := Nat.choose_succ_right_eq (a + b + 1) a
  have hsub : a + b + 1 - a = b + 1 := by omega
  rw [hsub] at h
  have h1 := choose_mul_eq_add a b
  linarith

private lemma beta_binom_sum (k j : ℕ) (hj : 1 ≤ j) :
    ∑ r ∈ Finset.range (k + 1), ((k.choose r : ℝ) * (-1 : ℝ) ^ r / ((j + r : ℕ) : ℝ)) =
      1 / ((j : ℝ) * (((j + k).choose j : ℕ) : ℝ)) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have hsplit : ∀ r ∈ Finset.range (k + 2),
        (((k + 1).choose r : ℝ) * (-1 : ℝ) ^ r / ((j + r : ℕ) : ℝ)) =
          (if r = k + 1 then (0 : ℝ) else ((k.choose r : ℝ) * (-1 : ℝ) ^ r / ((j + r : ℕ) : ℝ))) +
          (if r = 0 then (0 : ℝ) else ((k.choose (r - 1) : ℝ) * (-1 : ℝ) ^ r / ((j + r : ℕ) : ℝ))) := by
      intro r _
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · rcases eq_or_ne r (k + 1) with rfl | hrk
        · simp
        · rw [if_neg hrk, if_neg hr0]
          have hchoose : (k + 1).choose r = k.choose (r - 1) + k.choose r := by
            obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
            rw [Nat.succ_sub_one, Nat.choose_succ_succ, add_comm]
          rw [hchoose]; push_cast; ring
    rw [sum_congr rfl hsplit, sum_add_distrib]
    have h1 : ∑ r ∈ Finset.range (k + 2),
        (if r = k + 1 then (0 : ℝ) else ((k.choose r : ℝ) * (-1 : ℝ) ^ r / ((j + r : ℕ) : ℝ))) =
        ∑ r ∈ Finset.range (k + 1), ((k.choose r : ℝ) * (-1 : ℝ) ^ r / ((j + r : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ, if_pos rfl, add_zero]
      refine sum_congr rfl fun r hr => ?_
      rw [if_neg (by rw [mem_range] at hr; omega)]
    have h2 : ∑ r ∈ Finset.range (k + 2),
        (if r = 0 then (0 : ℝ) else ((k.choose (r - 1) : ℝ) * (-1 : ℝ) ^ r / ((j + r : ℕ) : ℝ))) =
        -(∑ r ∈ Finset.range (k + 1), ((k.choose r : ℝ) * (-1 : ℝ) ^ r / (((j + 1) + r : ℕ) : ℝ))) := by
      rw [Finset.sum_range_succ', if_pos rfl, add_zero, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun r _ => ?_
      rw [if_neg (Nat.succ_ne_zero r), Nat.succ_sub_one, pow_succ']
      have hcast : ((j + (r + 1) : ℕ) : ℝ) = (((j + 1) + r : ℕ) : ℝ) := by
        exact_mod_cast (show j + (r + 1) = (j + 1) + r by omega)
      rw [hcast]; ring
    rw [h1, h2, ih j hj, ih (j + 1) (by omega)]
    have hc1 := choose_mul_eq_add j k
    have hc2 := choose_mul_symm_eq j k
    have hc1R : ((j + 1 : ℕ) : ℝ) * (((j + k + 1).choose (j + 1) : ℕ) : ℝ) =
        ((j + k + 1 : ℕ) : ℝ) * (((j + k).choose j : ℕ) : ℝ) := by exact_mod_cast hc1
    have hc2R : ((k + 1 : ℕ) : ℝ) * (((j + k + 1).choose j : ℕ) : ℝ) =
        ((j + k + 1 : ℕ) : ℝ) * (((j + k).choose j : ℕ) : ℝ) := by exact_mod_cast hc2
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hcjk_pos : (0 : ℝ) < (((j + k).choose j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : j ≤ j + k)
    have hcj1_pos : (0 : ℝ) < (((j + k + 1).choose (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : j + 1 ≤ j + k + 1)
    have hcjk1_pos : (0 : ℝ) < (((j + k + 1).choose j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : j ≤ j + k + 1)
    have hne1 : ((j : ℝ) * (((j + k).choose j : ℕ) : ℝ)) ≠ 0 := by positivity
    have hne2 : (((j + 1 : ℕ) : ℝ) * (((j + k + 1).choose (j + 1) : ℕ) : ℝ)) ≠ 0 := by positivity
    have hne3 : ((j : ℝ) * (((j + k + 1).choose j : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [show j + 1 + k = j + k + 1 by omega, show j + (k + 1) = j + k + 1 by omega] at *
    field_simp [hne1, hne2, hne3]
    push_cast at hc1R hc2R ⊢
    nlinarith

lemma binomCoeff_div_sum_eq {R : ℕ} (hR : 1 ≤ R) :
    (∑ s ∈ Icc (9 * R) (10 * R), binomCoeff R s / (s : ℝ)) =
      ∑ j ∈ Icc (9 * R) (10 * R), (1 : ℝ) / (j : ℝ) ∧
    (1 / 10 : ℝ) ≤ ∑ j ∈ Icc (9 * R) (10 * R), (1 : ℝ) / (j : ℝ) := by
  constructor
  · unfold binomCoeff
    have hswap : ∑ s ∈ Icc (9 * R) (10 * R),
        (∑ j ∈ Icc (9 * R) s,
          ((10 * R).choose j : ℝ) * ((10 * R - j).choose (s - j) : ℝ) * (-1 : ℝ) ^ (s - j)) / (s : ℝ) =
        ∑ j ∈ Icc (9 * R) (10 * R), ((10 * R).choose j : ℝ) *
          ∑ r ∈ Finset.range (10 * R - j + 1),
            (((10 * R - j).choose r : ℝ) * (-1 : ℝ) ^ r / ((j + r : ℕ) : ℝ)) := by
      have h1 : ∀ s ∈ Icc (9 * R) (10 * R),
          (∑ j ∈ Icc (9 * R) s,
            ((10 * R).choose j : ℝ) * ((10 * R - j).choose (s - j) : ℝ) * (-1 : ℝ) ^ (s - j)) / (s : ℝ) =
          ∑ j ∈ Icc (9 * R) (10 * R),
            if j ≤ s then
              ((10 * R).choose j : ℝ) * ((10 * R - j).choose (s - j) : ℝ) * (-1 : ℝ) ^ (s - j) / (s : ℝ)
            else 0 := by
        intro s hs
        rw [sum_div, ← sum_filter]
        refine sum_congr (by ext j; simp only [mem_filter, mem_Icc]; have := (mem_Icc.mp hs).2; omega)
          fun _ _ => rfl
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun j hj => ?_
      have hj_ge : 9 * R ≤ j := (mem_Icc.mp hj).1
      have hj_le : j ≤ 10 * R := (mem_Icc.mp hj).2
      have h2 : ∑ s ∈ Icc (9 * R) (10 * R),
          (if j ≤ s then
            ((10 * R).choose j : ℝ) * ((10 * R - j).choose (s - j) : ℝ) * (-1 : ℝ) ^ (s - j) / (s : ℝ)
          else 0) =
          ∑ s ∈ Icc j (10 * R),
            ((10 * R).choose j : ℝ) * (((10 * R - j).choose (s - j) : ℝ) * (-1 : ℝ) ^ (s - j) / (s : ℝ)) := by
        rw [← sum_filter]
        refine sum_congr (by ext s; simp only [mem_filter, mem_Icc]; omega) fun s _ => by ring
      rw [h2, ← mul_sum]
      congr 1
      refine Finset.sum_bij (fun s _ => s - j) ?_ ?_ ?_ ?_
      · intro s hs; rw [mem_Icc] at hs; exact mem_range.mpr (by omega)
      · intro s1 hs1 s2 hs2 h; rw [mem_Icc] at hs1 hs2; omega
      · intro r hr; rw [mem_range] at hr; exact ⟨j + r, mem_Icc.mpr (by omega), by omega⟩
      · intro s hs; rw [mem_Icc] at hs; rw [Nat.add_sub_of_le hs.1]
    rw [hswap]
    refine sum_congr rfl fun j hj => ?_
    have hj_ge : 9 * R ≤ j := (mem_Icc.mp hj).1
    have hj_le : j ≤ 10 * R := (mem_Icc.mp hj).2
    have hj1 : 1 ≤ j := by omega
    rw [beta_binom_sum (10 * R - j) j hj1]
    have hadd : j + (10 * R - j) = 10 * R := by omega
    rw [hadd]
    have hc_pos : (0 : ℝ) < ((10 * R).choose j : ℝ) := by
      exact_mod_cast Nat.choose_pos hj_le
    field_simp [hc_pos.ne']
  · have hterm : ∀ j ∈ Icc (9 * R) (10 * R), (1 : ℝ) / ((10 * R : ℕ) : ℝ) ≤ (1 : ℝ) / (j : ℝ) := by
      intro j hj
      have hj1 : 1 ≤ j := by have := (mem_Icc.mp hj).1; omega
      have hj_le : j ≤ 10 * R := (mem_Icc.mp hj).2
      exact one_div_le_one_div_of_le (by exact_mod_cast hj1) (by exact_mod_cast hj_le)
    calc (1 / 10 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) / ((10 * R : ℕ) : ℝ) := by
          have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
          rw [le_div_iff₀ (by positivity)]
          push_cast; linarith
      _ = ((Icc (9 * R) (10 * R)).card : ℝ) * (1 / ((10 * R : ℕ) : ℝ)) := by
          rw [Nat.card_Icc, show 10 * R + 1 - 9 * R = R + 1 by omega]; ring
      _ = ∑ _j ∈ Icc (9 * R) (10 * R), (1 : ℝ) / ((10 * R : ℕ) : ℝ) := by simp
      _ ≤ ∑ j ∈ Icc (9 * R) (10 * R), (1 : ℝ) / (j : ℝ) := sum_le_sum hterm

/- ### Group 3: Euler-product ratio L0(1 + j*sigma) / L0(1 + sigma) -> 1/j -/

lemma finProd_sub_one_le {α : Type*} (S : Finset α) (δ : α → ℂ) :
    ‖(∏ x ∈ S, (1 + δ x)) - 1‖ ≤ Real.exp (∑ x ∈ S, ‖δ x‖) - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, sum_insert ha]
    set P : ℂ := ∏ x ∈ s, (1 + δ x)
    set E : ℝ := ∑ x ∈ s, ‖δ x‖
    have hE : 0 ≤ E := sum_nonneg fun _ _ => norm_nonneg _
    have hid : (1 + δ a) * P - 1 = (P - 1) + δ a * (1 + (P - 1)) := by ring
    calc ‖(1 + δ a) * P - 1‖
        = ‖(P - 1) + δ a * (1 + (P - 1))‖ := by rw [hid]
      _ ≤ ‖P - 1‖ + ‖δ a * (1 + (P - 1))‖ := norm_add_le _ _
      _ = ‖P - 1‖ + ‖δ a‖ * ‖1 + (P - 1)‖ := by rw [norm_mul]
      _ ≤ ‖P - 1‖ + ‖δ a‖ * (1 + ‖P - 1‖) := by
          gcongr
          calc ‖1 + (P - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖P - 1‖ := norm_add_le _ _
            _ = 1 + ‖P - 1‖ := by rw [norm_one]
      _ = (1 + ‖δ a‖) * (1 + ‖P - 1‖) - 1 := by ring
      _ ≤ Real.exp ‖δ a‖ * Real.exp E - 1 := by
          gcongr
          · linarith [Real.add_one_le_exp ‖δ a‖]
          · linarith
      _ = Real.exp (‖δ a‖ + E) - 1 := by rw [Real.exp_add]

lemma sum_log_div_prime_le {Y : ℕ} (hY : 3 ≤ Y) :
    ∑ p ∈ (Icc 1 Y).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ 33 * Real.log (Y : ℝ) := by
  let J : ℕ := Nat.clog 2 Y
  have hY_le : Y ≤ 2 ^ J := Nat.le_pow_clog (by norm_num) Y
  have hJ1 : 1 ≤ J := by
    have : 1 ≤ Nat.clog 2 2 := by decide
    exact this.trans (Nat.clog_mono_right 2 (by omega))
  have hsub : (Icc 1 Y).filter Nat.Prime ⊆
      ({2} : Finset ℕ) ∪ (Ico 1 J).biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    simp only [mem_filter, mem_Icc, mem_union, Finset.mem_singleton,
      Finset.mem_biUnion, mem_Ico, mem_Ioc] at hp ⊢
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · right
      have hp3 : 3 ≤ p := by have := hp.2.two_le; omega
      let j := Nat.clog 2 p - 1
      have hclog_ge2 : 2 ≤ Nat.clog 2 p := by
        have : 2 ≤ Nat.clog 2 3 := by decide
        exact this.trans (Nat.clog_mono_right 2 hp3)
      have hj1 : 1 ≤ j := by omega
      have hjJ : j < J := by
        have : Nat.clog 2 p ≤ J := Nat.clog_mono_right 2 hp.1.2
        omega
      refine ⟨j, ⟨hj1, hjJ⟩, ⟨?_, ?_⟩, hp.2⟩
      · exact Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      · have heq : j + 1 = Nat.clog 2 p := by omega
        rw [heq]; exact Nat.le_pow_clog (by norm_num) p
  have hnn : ∀ p : ℕ, 0 ≤ Real.log (p : ℝ) / (p : ℝ) := fun p => by
    by_cases hp0 : p = 0
    · simp [hp0]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hp0)) (Nat.cast_nonneg _)
  have hsum_le : ∑ p ∈ (Icc 1 Y).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      1 + ∑ j ∈ Ico 1 J, ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    calc ∑ p ∈ (Icc 1 Y).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ ({2} : Finset ℕ) ∪ (Ico 1 J).biUnion
            (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), Real.log (p : ℝ) / (p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hnn p
      _ ≤ (∑ p ∈ ({2} : Finset ℕ), Real.log (p : ℝ) / (p : ℝ)) +
          ∑ p ∈ (Ico 1 J).biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime),
            Real.log (p : ℝ) / (p : ℝ) := sum_union_le_add hnn
      _ ≤ 1 + ∑ j ∈ Ico 1 J,
            ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
          have h2 : ∑ p ∈ ({2} : Finset ℕ), Real.log (p : ℝ) / (p : ℝ) ≤ 1 := by
            simp only [Finset.sum_singleton, Nat.cast_ofNat]
            linarith [Real.log_two_lt_d9]
          gcongr
          exact sum_biUnion_le_sum hnn
  have hblock : ∀ j ∈ Ico 1 J,
      ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ 8 := by
    intro j hj
    rw [mem_Ico] at hj
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
            (((j + 1 : ℕ) : ℝ) * Real.log 2) / ((2 : ℝ) ^ j) := by
          refine sum_le_sum fun p hp => ?_
          have hp_gt : (2 : ℝ) ^ j < (p : ℝ) := by
            exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
          have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
            exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans h2j hp_gt
          have hlogp : Real.log (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
            have hpow : ((j + 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (j + 1)) := by
              rw [Real.log_pow]
            rw [hpow]
            exact Real.log_le_log hp_pos hp_le
          exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) hlog2_nn) hlogp h2j hp_gt.le
      _ = (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) *
            ((((j + 1 : ℕ) : ℝ) * Real.log 2) / ((2 : ℝ) ^ j)) := by simp
      _ ≤ ((4 : ℝ) * (2 : ℝ) ^ j / (j : ℝ)) * ((((j + 1 : ℕ) : ℝ) * Real.log 2) / ((2 : ℝ) ^ j)) := by
          apply mul_le_mul_of_nonneg_right (theta_dyadic_card_le hj.1)
          exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog2_nn) h2j.le
      _ = 4 * (((j + 1 : ℕ) : ℝ) / (j : ℝ)) * Real.log 2 := by
          field_simp [h2j.ne', hjpos.ne']
      _ ≤ 4 * 2 * 1 := by
          have hj_rat : ((j + 1 : ℕ) : ℝ) / (j : ℝ) ≤ 2 := by
            rw [div_le_iff₀ hjpos]; push_cast; linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj.1]
          gcongr
      _ = 8 := by norm_num
  have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
    have h3 : Real.exp 1 ≤ (Y : ℝ) := by
      have he := Real.exp_one_lt_d9
      have hY3 : (3 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hJ_le : (J : ℝ) ≤ 4 * Real.log (Y : ℝ) := by
    have h2 : 2 ^ (J - 1) < Y := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have h2R : (2 : ℝ) ^ (J - 1) < (Y : ℝ) := by exact_mod_cast h2
    have hlog := Real.log_lt_log (by positivity) h2R
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hJsub : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by rw [Nat.cast_sub hJ1, Nat.cast_one]
    rw [hJsub] at hlog
    nlinarith
  have hsum_blk : ∑ j ∈ Ico 1 J,
      ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ 8 * (J : ℝ) := by
    calc ∑ j ∈ Ico 1 J, _ ≤ ∑ _j ∈ Ico 1 J, (8 : ℝ) := sum_le_sum hblock
      _ = ((Ico 1 J).card : ℝ) * 8 := by simp
      _ ≤ (J : ℝ) * 8 := by
          gcongr; rw [Nat.card_Ico]; exact_mod_cast (by omega : J - 1 ≤ J)
      _ = 8 * (J : ℝ) := by ring
  linarith

lemma primes_rpow_diff_sq_sum_le {Y j : ℕ} (hY : 3 ≤ Y) (hj : 1 ≤ j) :
    let σ : ℝ := 1 / Real.log (Y : ℝ)
    ∑' p : Nat.Primes,
      (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ) ≤
      33 * (j : ℝ) ^ 2 + 20 := by
  intro σ
  have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
    have h3 : Real.exp 1 ≤ (Y : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hσ_pos : 0 < σ := by simp only [σ]; positivity
  have hs1 : 1 < 1 + σ := by linarith
  have hsum_p1 : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(1 + σ))) :=
    summable_primes_rpow hs1
  have hterm_le : ∀ p : Nat.Primes,
      (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ) ≤
        ((p : ℕ) : ℝ) ^ (-(1 + σ)) := by
    intro p
    have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_le
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have h0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ) := by
      have h1 : ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ) ≤ ((p : ℕ) : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith)
      linarith
    have hle1 : ((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ) ≤ ((p : ℕ) : ℝ) ^ (-σ) := by
      linarith [Real.rpow_nonneg hp_pos.le (-(j : ℝ) * σ)]
    have hsq : (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 ≤
        (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 := pow_le_pow_left₀ h0 hle1 2
    have h2s : (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 = ((p : ℕ) : ℝ) ^ (-(2 * σ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; ring_nf
    have h2s_le : ((p : ℕ) : ℝ) ^ (-(2 * σ)) ≤ ((p : ℕ) : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    calc (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ)
        ≤ ((p : ℕ) : ℝ) ^ (-σ) / ((p : ℕ) : ℝ) := by
          gcongr; exact hsq.trans (h2s ▸ h2s_le)
      _ = ((p : ℕ) : ℝ) ^ (-(1 + σ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]; ring_nf
  have hsum_all : Summable (fun p : Nat.Primes =>
      (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ)) :=
    hsum_p1.of_nonneg_of_le (fun _ => by positivity) hterm_le
  have hsum_lo : Summable (fun p : Nat.Primes =>
      if (p : ℕ) ≤ Y then (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ) else 0) :=
    hsum_all.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> [exact le_rfl; positivity])
  have hsum_hi : Summable (fun p : Nat.Primes =>
      if Y < (p : ℕ) then (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ) else 0) :=
    hsum_all.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> [exact le_rfl; positivity])
  have hsplit : ∑' p : Nat.Primes,
        (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ) =
      (∑' p : Nat.Primes, if (p : ℕ) ≤ Y then
        (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ) else 0) +
      (∑' p : Nat.Primes, if Y < (p : ℕ) then
        (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ) else 0) := by
    rw [← hsum_lo.tsum_add hsum_hi]
    congr 1; ext p
    by_cases hle : (p : ℕ) ≤ Y
    · have hgt : ¬ Y < (p : ℕ) := by omega
      simp [hle, hgt]
    · have hgt : Y < (p : ℕ) := by omega
      simp [hle, hgt]
  rw [hsplit]
  have hlo_bd : (∑' p : Nat.Primes, if (p : ℕ) ≤ Y then
      (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ) else 0) ≤
      33 * (j : ℝ) ^ 2 := by
    let S : Finset Nat.Primes := ((Icc 1 Y).filter Nat.Prime).attach.map
      ⟨fun p => ⟨p.1, (mem_filter.mp p.2).2⟩, fun _ _ h => Subtype.ext (by injection h)⟩
    rw [tsum_eq_sum (s := S) (fun p hp => by
      by_cases hle : (p : ℕ) ≤ Y
      · exfalso; apply hp
        simp only [S, Finset.mem_map, mem_attach, true_and]
        exact ⟨⟨p.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨p.prop.one_le, hle⟩, p.prop⟩⟩, rfl⟩
      · simp [hle])]
    have hsimp : ∑ p ∈ S, (if (p : ℕ) ≤ Y then
        (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ) else 0) =
        ∑ p ∈ (Icc 1 Y).filter Nat.Prime,
          ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / (p : ℝ) := by
      refine sum_nbij (fun p => (p : ℕ)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_map, mem_attach, true_and] at hp
        rcases hp with ⟨q, hq⟩; rw [← hq]; exact q.2
      · intro p1 _ p2 _ h; exact Subtype.ext h
      · intro p hp
        refine ⟨⟨p, (mem_filter.mp hp).2⟩, ?_, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨p, hp⟩, mem_attach _ _, rfl⟩)
      · intro p hp
        simp only [S, Finset.mem_map, mem_attach, true_and] at hp
        rcases hp with ⟨q, hq⟩
        have hle : (p : ℕ) ≤ Y := by
          rw [← hq]; exact (mem_Icc.mp (mem_filter.mp q.2).1).2
        simp [hle]
    rw [hsimp]
    calc ∑ p ∈ (Icc 1 Y).filter Nat.Prime, ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / (p : ℝ)
        ≤ ∑ p ∈ (Icc 1 Y).filter Nat.Prime,
            ((j : ℝ) ^ 2 / Real.log (Y : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) := by
          refine sum_le_sum fun p hp => ?_
          have hpp : p.Prime := (mem_filter.mp hp).2
          have hp_leY : p ≤ Y := (mem_Icc.mp (mem_filter.mp hp).1).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
          have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
          have hlogp_le : Real.log (p : ℝ) ≤ Real.log (Y : ℝ) :=
            Real.log_le_log hp_pos (by exact_mod_cast hp_leY)
          have h0 : 0 ≤ (p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ) := by
            have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
            have := Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith : -(j : ℝ) * σ ≤ -σ)
            linarith
          have hdiff_le : (p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ) ≤
              (j : ℝ) * σ * Real.log (p : ℝ) := by
            have h1 : (p : ℝ) ^ (-σ) ≤ 1 :=
              (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith : -σ ≤ 0)).trans_eq (Real.rpow_zero _)
            have h2 : 1 - (p : ℝ) ^ (-((j : ℝ) - 1) * σ) ≤ ((j : ℝ) - 1) * σ * Real.log (p : ℝ) := by
              have hexp : (p : ℝ) ^ (-((j : ℝ) - 1) * σ) = Real.exp (-(((j : ℝ) - 1) * σ * Real.log (p : ℝ))) := by
                rw [Real.rpow_def_of_pos hp_pos]; congr 1; ring
              rw [hexp]
              have hinv := Real.add_one_le_exp (-(((j : ℝ) - 1) * σ * Real.log (p : ℝ)))
              linarith
            have hsplit_p : (p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ) =
                (p : ℝ) ^ (-σ) * (1 - (p : ℝ) ^ (-((j : ℝ) - 1) * σ)) := by
              have hadd : (p : ℝ) ^ (-σ) * (p : ℝ) ^ (-((j : ℝ) - 1) * σ) = (p : ℝ) ^ (-(j : ℝ) * σ) := by
                rw [← Real.rpow_add hp_pos]; congr 1; ring
              linarith
            have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
            have h1_sub_nn : 0 ≤ 1 - (p : ℝ) ^ (-((j : ℝ) - 1) * σ) := by
              have : (p : ℝ) ^ (-((j : ℝ) - 1) * σ) ≤ 1 :=
                (Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith)).trans_eq (Real.rpow_zero _)
              linarith
            calc (p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)
                = (p : ℝ) ^ (-σ) * (1 - (p : ℝ) ^ (-((j : ℝ) - 1) * σ)) := hsplit_p
              _ ≤ 1 * (((j : ℝ) - 1) * σ * Real.log (p : ℝ)) :=
                  mul_le_mul h1 h2 h1_sub_nn zero_le_one
              _ ≤ (j : ℝ) * σ * Real.log (p : ℝ) := by
                  nlinarith
          have hsq : ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 ≤
              ((j : ℝ) * σ * Real.log (p : ℝ)) ^ 2 := pow_le_pow_left₀ h0 hdiff_le 2
          calc ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / (p : ℝ)
              ≤ ((j : ℝ) * σ * Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by gcongr
            _ = (j : ℝ) ^ 2 * σ ^ 2 * Real.log (p : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
            _ ≤ (j : ℝ) ^ 2 * σ ^ 2 * Real.log (Y : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by
                gcongr
            _ = ((j : ℝ) ^ 2 / Real.log (Y : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) := by
                dsimp [σ]; field_simp [hlogY_pos.ne']
      _ = ((j : ℝ) ^ 2 / Real.log (Y : ℝ)) *
            ∑ p ∈ (Icc 1 Y).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := (mul_sum _ _ _).symm
      _ ≤ ((j : ℝ) ^ 2 / Real.log (Y : ℝ)) * (33 * Real.log (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_log_div_prime_le hY) (by positivity)
      _ = 33 * (j : ℝ) ^ 2 := by field_simp [hlogY_pos.ne']
  have hhi_bd : (∑' p : Nat.Primes, if Y < (p : ℕ) then
      (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ) else 0) ≤ 20 := by
    calc (∑' p : Nat.Primes, if Y < (p : ℕ) then
            (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ) else 0)
        ≤ ∑' p : Nat.Primes, if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-(1 + σ)) := by
          refine Summable.tsum_le_tsum (fun p => ?_) hsum_hi
            (hsum_p1.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> [positivity; exact le_rfl]))
          by_cases hle : (p : ℕ) ≤ Y
          · have hgt : ¬ Y < (p : ℕ) := by omega
            simp [hle, hgt]
          · have hgt : Y < (p : ℕ) := by omega
            simp only [hle, hgt, ↓reduceIte]
            exact hterm_le p
      _ ≤ 20 := tsum_primes_gt_rpow_le hY
  linarith

lemma tsum_nat_rpow_neg_ge {σ : ℝ} (hσ : 1 < σ) :
    1 / (σ - 1) ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
  have hsum_R : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    exact h1.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [positivity; exact le_rfl])
  have hpart : ∀ N : ℕ, (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤
      ∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    intro N
    have h1 : ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
        ∑ n ∈ Icc 1 N, (n : ℝ) ^ (-σ) := by
      rw [Finset.sum_range_succ', if_pos rfl, add_zero]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
      · intro k1 _ k2 _ h; omega
      · intro n hn; rw [mem_Icc] at hn; exact ⟨n - 1, mem_range.mpr (by omega), by omega⟩
      · intro k _; rw [if_neg (by omega)]
    rw [h1]
    have hstep : ∀ n ∈ Icc 1 N,
        (((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) ≤ (n : ℝ) ^ (-σ) := by
      intro n hn
      rw [mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
          HasDerivAt (fun t : ℝ => -(t ^ (1 - σ)) / (σ - 1)) (x ^ (-σ)) x := by
        intro x hx
        have hx_pos : 0 < x := by
          rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
          exact lt_of_lt_of_le hn_pos hx.1
        have h1' := (Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hx_pos.ne')).neg.div_const (σ - 1)
        have hval : -((1 - σ) * x ^ (1 - σ - 1)) / (σ - 1) = x ^ (-σ) := by
          rw [show 1 - σ - 1 = -σ by ring]
          have hne : σ - 1 ≠ 0 := by linarith
          field_simp [hne]; ring
        exact hval ▸ h1'
      have hint_c : IntervalIntegrable (fun x : ℝ => x ^ (-σ)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        intro x hx
        rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
        exact (Real.continuousAt_rpow_const x (-σ) (Or.inl (lt_of_lt_of_le hn_pos hx.1).ne')).continuousWithinAt
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c
      have hle_int : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (-σ) ≤
          ∫ _x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (n : ℝ) ^ (-σ) :=
        intervalIntegral.integral_mono_on (by push_cast; linarith) hint_c intervalIntegrable_const
          fun x hx => Real.rpow_le_rpow_of_nonpos hn_pos hx.1 (by linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
      have hlen : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hlen, one_mul, hint_eq] at hle_int
      have hlhs : -(((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) - -((n : ℝ) ^ (1 - σ)) / (σ - 1) =
          ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by ring
      linarith
    have htele : ∀ K : ℕ, ∑ n ∈ Icc 1 K, (((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) =
        (1 - ((K + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
      intro K
      induction K with
      | zero => simp
      | succ m ih =>
        have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp), ih]
        ring
    calc (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)
        = ∑ n ∈ Icc 1 N, (((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) := (htele N).symm
      _ ≤ ∑ n ∈ Icc 1 N, (n : ℝ) ^ (-σ) := sum_le_sum hstep
  have ht1 : Tendsto (fun N : ℕ => (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1))
      atTop (𝓝 (1 / (σ - 1))) := by
    have h0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) atTop (𝓝 0) := by
      have htop : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact (tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1)).comp htop |>.congr fun N => by
        simp [show -(σ - 1) = 1 - σ by ring]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const (σ - 1)
  have ht2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))
      atTop (𝓝 (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))) :=
    hsum_R.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall hpart)

noncomputable def Z0_fun (q₀ : ℕ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else if Nat.Coprime n q₀ then (n : ℝ) ^ (-s) else 0

private lemma tsum_shift2_rpow_ge {s : ℝ} (hs1 : 1 < s) :
    1 / (s - 1) - 1 ≤ ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-s) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs1)
  have hsm : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s)) :=
    h1.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [positivity; exact le_rfl])
  have hsm1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-s)) :=
    h1.comp_injective Nat.succ_injective
  have heq1 : (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s)) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [hsm.tsum_eq_zero_add, if_pos rfl, zero_add]
    refine tsum_congr fun k => ?_
    exact if_neg (Nat.succ_ne_zero k)
  have hge := tsum_nat_rpow_neg_ge hs1
  rw [heq1, hsm1.tsum_eq_zero_add] at hge
  have h0 : ((0 + 1 : ℕ) : ℝ) ^ (-s) = 1 := by simp
  have h2 : (∑' k : ℕ, (((k + 1) + 1 : ℕ) : ℝ) ^ (-s)) = ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-s) := rfl
  rw [h0, h2] at hge
  linarith

private lemma Z0_fun_ap_asymp {q₀ r : ℕ} (hq0 : 0 < q₀) (_hr : r < q₀)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) :
    |(∑' k : ℕ, if q₀ * k + r = 0 then 0 else ((q₀ * k + r : ℕ) : ℝ) ^ (-s)) -
      (1 / (q₀ : ℝ)) / (s - 1)| ≤ 3 := by
  have hq0_posR : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0
  have hs_sub : 0 < s - 1 := by linarith
  have hsum_rpow : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs1)
  have hsum_k : Summable (fun k : ℕ => if q₀ * k + r = 0 then (0 : ℝ) else ((q₀ * k + r : ℕ) : ℝ) ^ (-s)) := by
    refine (hsum_rpow.comp_injective (fun a b hab => Nat.eq_of_mul_eq_mul_left hq0 (Nat.add_right_cancel hab))).of_nonneg_of_le
      (fun _ => by split_ifs <;> positivity)
      (fun k => by split_ifs; exact Real.rpow_nonneg (Nat.cast_nonneg _) _; exact le_rfl)
  set T0 : ℝ := if q₀ * 0 + r = 0 then (0 : ℝ) else ((q₀ * 0 + r : ℕ) : ℝ) ^ (-s)
  have hT0_nn : 0 ≤ T0 := by dsimp [T0]; split_ifs <;> positivity
  have hT0_bd : T0 ≤ 1 := by
    dsimp [T0]
    split_ifs with h0
    · norm_num
    · have hr1 : (1 : ℝ) ≤ ((q₀ * 0 + r : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      exact (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)).trans_eq (Real.rpow_zero _)
  have hpos_k1 : ∀ k : ℕ, q₀ * (k + 1) + r ≠ 0 :=
    fun k => (Nat.add_pos_left (Nat.mul_pos hq0 (Nat.succ_pos k)) r).ne'
  have hsum_k1 : Summable (fun k : ℕ => ((q₀ * (k + 1) + r : ℕ) : ℝ) ^ (-s)) :=
    (hsum_k.comp_injective Nat.succ_injective).congr fun k => if_neg (hpos_k1 k)
  have hsum_m1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-s)) :=
    hsum_rpow.comp_injective Nat.succ_injective
  have hsum_m2 : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ (-s)) :=
    hsum_rpow.comp_injective (fun a b h => by omega)
  have htail_eq : (∑' k : ℕ, if q₀ * (k + 1) + r = 0 then (0 : ℝ) else ((q₀ * (k + 1) + r : ℕ) : ℝ) ^ (-s)) =
      ∑' k : ℕ, ((q₀ * (k + 1) + r : ℕ) : ℝ) ^ (-s) :=
    tsum_congr fun k => if_neg (hpos_k1 k)
  set Ttail : ℝ := ∑' k : ℕ, ((q₀ * (k + 1) + r : ℕ) : ℝ) ^ (-s)
  have hub : Ttail ≤ (1 / (q₀ : ℝ)) * (1 + 1 / (s - 1)) := by
    have hpw : ∀ k : ℕ, ((q₀ * (k + 1) + r : ℕ) : ℝ) ^ (-s) ≤
        (1 / (q₀ : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (-s) := by
      intro k
      have hpos1 : (0 : ℝ) < ((q₀ * (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hq0 (Nat.succ_pos k)
      have hq0_le : (q₀ : ℝ) ^ (-s) ≤ 1 / (q₀ : ℝ) := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq0) (by linarith)
      calc ((q₀ * (k + 1) + r : ℕ) : ℝ) ^ (-s)
          ≤ ((q₀ * (k + 1) : ℕ) : ℝ) ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos hpos1 (by exact_mod_cast Nat.le_add_right _ r) (by linarith)
        _ = (q₀ : ℝ) ^ (-s) * ((k + 1 : ℕ) : ℝ) ^ (-s) := by
            rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        _ ≤ (1 / (q₀ : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_right hq0_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have htsum_m1 : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
      have hsm : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s)) :=
        hsum_rpow.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> [positivity; exact le_rfl])
      have h1 : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s)) =
          ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s) := by
        rw [hsm.tsum_eq_zero_add, if_pos rfl, zero_add]
        refine tsum_congr fun k => ?_
        have hne : k + 1 ≠ 0 := by omega
        exact (if_neg hne).symm
      rw [h1]
      exact tsum_nat_rpow_neg_le hs1
    calc Ttail ≤ ∑' k : ℕ, (1 / (q₀ : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (-s) :=
          Summable.tsum_le_tsum hpw hsum_k1 (hsum_m1.mul_left _)
      _ = (1 / (q₀ : ℝ)) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s) := tsum_mul_left
      _ ≤ (1 / (q₀ : ℝ)) * (1 + 1 / (s - 1)) :=
          mul_le_mul_of_nonneg_left htsum_m1 (by positivity)
  have hlb : (1 / (q₀ : ℝ)) / (s - 1) - 2 ≤ Ttail := by
    have hpw : ∀ k : ℕ, (q₀ : ℝ) ^ (-s) * ((k + 2 : ℕ) : ℝ) ^ (-s) ≤
        ((q₀ * (k + 1) + r : ℕ) : ℝ) ^ (-s) := by
      intro k
      have hpos1 : (0 : ℝ) < ((q₀ * (k + 1) + r : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hpos_k1 k)
      have hle : q₀ * (k + 1) + r ≤ q₀ * (k + 2) := by
        rw [show q₀ * (k + 2) = q₀ * (k + 1) + q₀ by ring]; omega
      calc (q₀ : ℝ) ^ (-s) * ((k + 2 : ℕ) : ℝ) ^ (-s)
          = ((q₀ * (k + 2) : ℕ) : ℝ) ^ (-s) := by
            rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        _ ≤ ((q₀ * (k + 1) + r : ℕ) : ℝ) ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos hpos1 (by exact_mod_cast hle) (by linarith)
    have hq0_lb : (1 / (q₀ : ℝ)) * (1 - (s - 1) * (q₀ : ℝ)) ≤ (q₀ : ℝ) ^ (-s) := by
      have hsplit_q : (q₀ : ℝ) ^ (-s) = (1 / (q₀ : ℝ)) * (q₀ : ℝ) ^ (-(s - 1)) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hq0_posR]; ring_nf
      have hlog_le : Real.log (q₀ : ℝ) ≤ (q₀ : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hq0_posR]
      have hexp_ge : 1 - (s - 1) * (q₀ : ℝ) ≤ (q₀ : ℝ) ^ (-(s - 1)) := by
        rw [Real.rpow_def_of_pos hq0_posR]
        have harg : -((s - 1) * (q₀ : ℝ)) ≤ Real.log (q₀ : ℝ) * -(s - 1) := by nlinarith
        linarith [Real.add_one_le_exp (Real.log (q₀ : ℝ) * -(s - 1))]
      rw [hsplit_q]
      exact mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    have htail_ge : (q₀ : ℝ) ^ (-s) * (1 / (s - 1) - 1) ≤ Ttail := by
      calc (q₀ : ℝ) ^ (-s) * (1 / (s - 1) - 1)
          ≤ (q₀ : ℝ) ^ (-s) * ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_left (tsum_shift2_rpow_ge hs1) (Real.rpow_nonneg hq0_posR.le _)
        _ = ∑' k : ℕ, (q₀ : ℝ) ^ (-s) * ((k + 2 : ℕ) : ℝ) ^ (-s) := tsum_mul_left.symm
        _ ≤ Ttail := Summable.tsum_le_tsum hpw (hsum_m2.mul_left _) hsum_k1
    have h1s_nn : 0 ≤ 1 / (s - 1) - 1 := by
      have : 1 ≤ 1 / (s - 1) := (one_le_div hs_sub).mpr (by linarith)
      linarith
    have h1 : (1 / (q₀ : ℝ)) * (1 - (s - 1) * (q₀ : ℝ)) * (1 / (s - 1) - 1) =
        (1 / (q₀ : ℝ)) / (s - 1) - 1 / (q₀ : ℝ) - 1 + (s - 1) := by
      field_simp [hq0_posR.ne', hs_sub.ne']; ring
    have hq1_inv : 1 / (q₀ : ℝ) ≤ 1 := (div_le_one hq0_posR).mpr (by exact_mod_cast hq0)
    calc (1 / (q₀ : ℝ)) / (s - 1) - 2
        ≤ (1 / (q₀ : ℝ)) * (1 - (s - 1) * (q₀ : ℝ)) * (1 / (s - 1) - 1) := by linarith
      _ ≤ (q₀ : ℝ) ^ (-s) * (1 / (s - 1) - 1) :=
          mul_le_mul_of_nonneg_right hq0_lb h1s_nn
      _ ≤ Ttail := htail_ge
  have hsum_eq : (∑' k : ℕ, if q₀ * k + r = 0 then (0 : ℝ) else ((q₀ * k + r : ℕ) : ℝ) ^ (-s)) =
      T0 + Ttail := by
    rw [hsum_k.tsum_eq_zero_add, htail_eq]
  rw [hsum_eq]
  have hq1_inv : 1 / (q₀ : ℝ) ≤ 1 := (div_le_one hq0_posR).mpr (by exact_mod_cast hq0)
  have hup_tot : T0 + Ttail ≤ (1 / (q₀ : ℝ)) / (s - 1) + 2 := by
    have h1q : (1 / (q₀ : ℝ)) * (1 + 1 / (s - 1)) = 1 / (q₀ : ℝ) + (1 / (q₀ : ℝ)) / (s - 1) := by ring
    linarith
  have hlo_tot : (1 / (q₀ : ℝ)) / (s - 1) - 2 ≤ T0 + Ttail := by linarith
  rw [abs_le]
  constructor <;> linarith

lemma Z0_fun_asymp {q₀ : ℕ} [NeZero q₀] {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) :
    |Z0_fun q₀ s - ((q₀.totient : ℝ) / (q₀ : ℝ)) / (s - 1)| ≤ 3 * (q₀ : ℝ) := by
  have hq0_pos : 0 < q₀ := NeZero.pos q₀
  have hsum_rpow : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs1)
  let f : ℕ → ℝ := fun n => if n = 0 then 0 else if Nat.Coprime n q₀ then (n : ℝ) ^ (-s) else 0
  have hf_nn : ∀ n, 0 ≤ f n := fun n => by simp only [f]; split_ifs <;> positivity
  have hsum_f : Summable f :=
    hsum_rpow.of_nonneg_of_le hf_nn
      (fun n => by simp only [f]; split_ifs <;> [positivity; exact le_rfl; positivity])
  have hpart : Z0_fun q₀ s = ∑ r ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
      ∑' k : ℕ, if q₀ * k + r = 0 then 0 else ((q₀ * k + r : ℕ) : ℝ) ^ (-s) := by
    have hsplit : Z0_fun q₀ s = ∑ r ∈ Finset.range q₀, ∑' n : ℕ, if n % q₀ = r then f n else 0 := by
      have hsm : ∀ r ∈ Finset.range q₀, Summable (fun n : ℕ => if n % q₀ = r then f n else 0) :=
        fun r _ => hsum_f.of_nonneg_of_le
          (fun n => by split_ifs; exact hf_nn n; exact le_rfl)
          (fun n => by split_ifs; exact le_rfl; exact hf_nn n)
      rw [← Summable.tsum_finsetSum hsm]
      unfold Z0_fun
      congr 1; ext n
      rw [Finset.sum_eq_single (n % q₀)]
      · simp [f]
      · intro r _ hr; simp [hr.symm]
      · intro hnot; exact absurd (mem_range.mpr (Nat.mod_lt n hq0_pos)) hnot
    rw [hsplit]
    have hkill : ∀ r ∈ Finset.range q₀,
        (∑' n : ℕ, if n % q₀ = r then f n else 0) =
          if Nat.Coprime r q₀ then
            ∑' k : ℕ, if q₀ * k + r = 0 then 0 else ((q₀ * k + r : ℕ) : ℝ) ^ (-s)
          else 0 := by
      intro r hr
      have hr_lt : r < q₀ := mem_range.mp hr
      by_cases hcop : Nat.Coprime r q₀
      · rw [if_pos hcop]
        refine tsum_eq_tsum_of_ne_zero_bij
          (f := fun n : ℕ => if n % q₀ = r then f n else 0)
          (g := fun k : ℕ => if q₀ * k + r = 0 then 0 else ((q₀ * k + r : ℕ) : ℝ) ^ (-s))
          (i := fun x => q₀ * x.1 + r)
          (fun x y hxy => Subtype.ext (Nat.eq_of_mul_eq_mul_left hq0_pos (Nat.add_right_cancel (m := r) hxy)))
          (fun n hn => ?_) (fun x => ?_)
        · have hcond : n % q₀ = r ∧ n ≠ 0 := by
            by_contra hc; apply hn
            by_cases hmod : n % q₀ = r
            · have hn0 : n = 0 := by by_contra hne; exact hc ⟨hmod, hne⟩
              subst hn0; simp [f, hmod]
            · simp [hmod]
          let k := n / q₀
          have hkr : q₀ * k + r = n := by
            have := Nat.div_add_mod n q₀; rw [hcond.1] at this; exact this
          have hne_g : (if q₀ * k + r = 0 then (0 : ℝ) else ((q₀ * k + r : ℕ) : ℝ) ^ (-s)) ≠ 0 := by
            rw [hkr, if_neg hcond.2]
            exact (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hcond.2) _).ne'
          exact ⟨⟨k, hne_g⟩, hkr⟩
        · have hne0 : q₀ * x.1 + r ≠ 0 := by
            by_contra h0; exact x.2 (by simp [h0])
          have hmod : (q₀ * x.1 + r) % q₀ = r := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          have hcop_n : Nat.Coprime (q₀ * x.1 + r) q₀ := by
            rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec, hmod]
            exact hcop
          rw [if_pos hmod]
          dsimp [f]
          rw [if_neg hne0, if_pos hcop_n, if_neg hne0]
      · rw [if_neg hcop]
        have hzero : ∀ n : ℕ, (if n % q₀ = r then f n else 0) = 0 := by
          intro n
          by_cases hmod : n % q₀ = r
          · have hcop_n : ¬ Nat.Coprime n q₀ := by
              intro hc
              apply hcop
              have hgcd : Nat.gcd (n % q₀) q₀ = 1 := by
                rw [← Nat.gcd_rec, Nat.gcd_comm]
                exact hc
              rw [Nat.Coprime, ← hmod]
              exact hgcd
            simp [f, hmod, hcop_n]
          · exact if_neg hmod
        rw [tsum_congr hzero, tsum_zero]
    rw [sum_congr rfl hkill, ← sum_filter]
  rw [hpart]
  have hcard_tot : ((Finset.range q₀).filter (fun r => Nat.Coprime r q₀)).card = q₀.totient := by
    have hfilt : (Finset.range q₀).filter (fun r => Nat.Coprime r q₀) = (Finset.range q₀).filter (Nat.Coprime q₀) :=
      Finset.filter_congr (fun _ _ => Nat.coprime_comm)
    rw [hfilt, ← Nat.totient_eq_card_coprime]
  have hr_bd : ∀ r ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
      |(∑' k : ℕ, if q₀ * k + r = 0 then 0 else ((q₀ * k + r : ℕ) : ℝ) ^ (-s)) -
        (1 / (q₀ : ℝ)) / (s - 1)| ≤ 3 :=
    fun r hr => Z0_fun_ap_asymp hq0_pos (mem_range.mp (mem_filter.mp hr).1) hs1 hs2
  have hsum_const : ∑ _r ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀), ((1 / (q₀ : ℝ)) / (s - 1)) =
      ((q₀.totient : ℝ) / (q₀ : ℝ)) / (s - 1) := by
    rw [sum_const, hcard_tot, nsmul_eq_mul]
    ring
  rw [← hsum_const, ← sum_sub_distrib]
  calc |∑ r ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
        ((∑' k : ℕ, if q₀ * k + r = 0 then 0 else ((q₀ * k + r : ℕ) : ℝ) ^ (-s)) - (1 / (q₀ : ℝ)) / (s - 1))|
      ≤ ∑ r ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
          |(∑' k : ℕ, if q₀ * k + r = 0 then 0 else ((q₀ * k + r : ℕ) : ℝ) ^ (-s)) - (1 / (q₀ : ℝ)) / (s - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀), (3 : ℝ) := sum_le_sum hr_bd
    _ = ((q₀.totient : ℝ)) * 3 := by rw [sum_const, hcard_tot, nsmul_eq_mul]
    _ ≤ 3 * (q₀ : ℝ) := by
        have ht : (q₀.totient : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast Nat.totient_le q₀
        linarith

private lemma Z0_fun_ratio_tendsto {q₀ j : ℕ} [NeZero q₀] (hj : 1 ≤ j) :
    Tendsto (fun Y : ℕ => Z0_fun q₀ (1 + (j : ℝ) / Real.log (Y : ℝ)) /
        Z0_fun q₀ (1 + 1 / Real.log (Y : ℝ)))
      atTop (𝓝 (1 / (j : ℝ))) := by
  have hq0_pos : 0 < q₀ := NeZero.pos q₀
  have htot_pos : (0 : ℝ) < (q₀.totient : ℝ) / (q₀ : ℝ) := by
    have ht : 0 < q₀.totient := Nat.totient_pos.mpr hq0_pos
    positivity
  have hσ_tend : Tendsto (fun Y : ℕ => 1 / Real.log (Y : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hZ_asymp_k : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun Y : ℕ => (1 / Real.log (Y : ℝ)) * Z0_fun q₀ (1 + (k : ℝ) / Real.log (Y : ℝ)))
        atTop (𝓝 ((q₀.totient : ℝ) / (q₀ : ℝ) / (k : ℝ))) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hev : ∀ᶠ Y : ℕ in atTop,
        |(1 / Real.log (Y : ℝ)) * Z0_fun q₀ (1 + (k : ℝ) / Real.log (Y : ℝ)) -
          (q₀.totient : ℝ) / (q₀ : ℝ) / (k : ℝ)| ≤
          (3 * (q₀ : ℝ)) * (1 / Real.log (Y : ℝ)) := by
      have hev_log : ∀ᶠ Y : ℕ in atTop, (k : ℝ) ≤ Real.log (Y : ℝ) :=
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (k : ℝ))
      filter_upwards [hev_log] with Y hlogk
      have hlog_pos : 0 < Real.log (Y : ℝ) := lt_of_lt_of_le hk_pos hlogk
      have hdiv_pos : 0 < (k : ℝ) / Real.log (Y : ℝ) := div_pos hk_pos hlog_pos
      let s := 1 + (k : ℝ) / Real.log (Y : ℝ)
      have hs1 : 1 < s := by dsimp [s]; linarith
      have hs2 : s ≤ 2 := by
        dsimp [s]
        have : (k : ℝ) / Real.log (Y : ℝ) ≤ 1 := (div_le_one hlog_pos).mpr hlogk
        linarith
      have ha := Z0_fun_asymp (q₀ := q₀) hs1 hs2
      have hsub : s - 1 = (k : ℝ) / Real.log (Y : ℝ) := by dsimp [s]; ring
      have heq : (1 / Real.log (Y : ℝ)) * Z0_fun q₀ s - (q₀.totient : ℝ) / (q₀ : ℝ) / (k : ℝ) =
          (1 / Real.log (Y : ℝ)) * (Z0_fun q₀ s - ((q₀.totient : ℝ) / (q₀ : ℝ)) / (s - 1)) := by
        rw [hsub]
        field_simp [hlog_pos.ne', hk_pos.ne']
      rw [heq, abs_mul, abs_of_pos (show 0 < 1 / Real.log (Y : ℝ) by positivity)]
      calc (1 / Real.log (Y : ℝ)) * |Z0_fun q₀ s - ((q₀.totient : ℝ) / (q₀ : ℝ)) / (s - 1)|
          ≤ (1 / Real.log (Y : ℝ)) * (3 * (q₀ : ℝ)) := mul_le_mul_of_nonneg_left ha (by positivity)
        _ = (3 * (q₀ : ℝ)) * (1 / Real.log (Y : ℝ)) := by ring
    have hlim0 : Tendsto (fun Y : ℕ => (3 * (q₀ : ℝ)) * (1 / Real.log (Y : ℝ))) atTop (𝓝 0) := by
      simpa using hσ_tend.const_mul (3 * (q₀ : ℝ))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hev hlim0)
  have hnum := hZ_asymp_k j hj
  have hden := hZ_asymp_k 1 le_rfl
  have hden_ne : (q₀.totient : ℝ) / (q₀ : ℝ) / ((1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hquot := hnum.div hden hden_ne
  have hlim_eq : ((q₀.totient : ℝ) / (q₀ : ℝ) / (j : ℝ)) /
      ((q₀.totient : ℝ) / (q₀ : ℝ) / ((1 : ℕ) : ℝ)) = 1 / (j : ℝ) := by
    have hj_ne : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    have htot_ne : (q₀.totient : ℝ) / (q₀ : ℝ) ≠ 0 := htot_pos.ne'
    simp only [Nat.cast_one, div_one]
    field_simp [hj_ne, htot_ne]
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (0 : ℝ)))] with Y hlog
  have hσ_ne : 1 / Real.log (Y : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply, Nat.cast_one]
  exact mul_div_mul_left _ _ hσ_ne

noncomputable def twistPowHom (q₀ : ℕ) (u : ℕ →*₀ ℂ) (s : ℝ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else if Nat.Coprime n q₀ then u n * Complex.ofReal ((n : ℝ) ^ (-s)) else 0
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · subst hm; simp
    by_cases hn : n = 0
    · subst hn; simp
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [hm, hn, hmn, ↓reduceIte, Nat.coprime_mul_iff_left]
    by_cases hcm : Nat.Coprime m q₀ <;> by_cases hcn : Nat.Coprime n q₀
    · rw [if_pos ⟨hcm, hcn⟩, if_pos hcm, if_pos hcn, map_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), Complex.ofReal_mul]
      ring
    · rw [if_neg (fun h => hcn h.2), if_pos hcm, if_neg hcn, mul_zero]
    · rw [if_neg (fun h => hcm h.1), if_neg hcm, zero_mul]
    · rw [if_neg (fun h => hcm h.1), if_neg hcm, zero_mul]

noncomputable def unitCMul : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else 1
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · subst hm; simp
    by_cases hn : n = 0
    · subst hn; simp
    simp [hm, hn, mul_ne_zero hm hn]

private lemma twistPowHom_norm_le {q₀ : ℕ} {u : ℕ →*₀ ℂ}
    (hu : ∀ n, 1 ≤ n → ‖u n‖ = 1) (s : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ‖twistPowHom q₀ u s n‖ ≤ (n : ℝ) ^ (-s) := by
  have hn0 : n ≠ 0 := by omega
  simp only [twistPowHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hn0, ↓reduceIte]
  split_ifs
  · rw [norm_mul, hu n hn, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  · simp; positivity

private lemma twistPowHom_tsum_ne_zero {q₀ : ℕ} {u : ℕ →*₀ ℂ}
    (hu : ∀ n, 1 ≤ n → ‖u n‖ = 1) {s : ℝ} (hs : 1 < s) :
    ∑' n : ℕ, twistPowHom q₀ u s n ≠ 0 := by
  have hbd := euler_norm_bounds (f := twistPowHom q₀ u s) hs (fun n hn => twistPowHom_norm_le hu s n hn)
  have hpos : 0 < ‖∑' n : ℕ, twistPowHom q₀ u s n‖ := lt_of_lt_of_le (Real.exp_pos _) hbd.1
  exact norm_pos_iff.mp hpos

lemma L0_ratio_tendsto {q₀ j : ℕ} [NeZero q₀] (hj : 1 ≤ j)
    {h : ℕ →*₀ ℂ} (hh_norm : ∀ n, 1 ≤ n → ‖h n‖ = 1)
    {Q : ℝ} (hh_dist : ∀ X : ℕ, ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) ≤ 2 * Q) :
    let L0 : ℝ → ℂ := fun s => ∑' n : ℕ,
      if n = 0 then 0 else if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-s)) else 0
    Tendsto (fun Y : ℕ => L0 (1 + (j : ℝ) / Real.log (Y : ℝ)) / L0 (1 + 1 / Real.log (Y : ℝ)))
      atTop (𝓝 (1 / (j : ℂ))) := by
  intro L0
  have hu_norm : ∀ n, 1 ≤ n → ‖unitCMul n‖ = 1 := fun n hn => by
    have hn0 : n ≠ 0 := by omega
    simp [unitCMul, hn0]
  have hL_eq : ∀ s : ℝ, L0 s = ∑' n : ℕ, twistPowHom q₀ h s n := fun _ => rfl
  have hZ_eq : ∀ s : ℝ, ((Z0_fun q₀ s : ℝ) : ℂ) = ∑' n : ℕ, twistPowHom q₀ unitCMul s n := by
    intro s
    have hsm : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else if Nat.Coprime n q₀ then (n : ℝ) ^ (-s) else 0) →
        ((Z0_fun q₀ s : ℝ) : ℂ) = ∑' n : ℕ, twistPowHom q₀ unitCMul s n := by
      intro _hsm
      unfold Z0_fun
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0; simp [twistPowHom, unitCMul]
      · simp only [twistPowHom, unitCMul, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hn0, ↓reduceIte]
        by_cases hcop : Nat.Coprime n q₀
        · rw [if_pos hcop, if_pos hcop, one_mul]
        · rw [if_neg hcop, if_neg hcop, Complex.ofReal_zero]
    by_cases hs1 : 1 < s
    · apply hsm
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs1)
      exact h1.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [positivity; exact le_rfl; positivity])
    · unfold Z0_fun
      have hnot_case : ¬ Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else if Nat.Coprime n q₀ then (n : ℝ) ^ (-s) else 0) →
          ((∑' n : ℕ, if n = 0 then (0 : ℝ) else if Nat.Coprime n q₀ then (n : ℝ) ^ (-s) else 0 : ℝ) : ℂ) =
            ∑' n : ℕ, twistPowHom q₀ unitCMul s n := by
        intro hnot
        have hnotC : ¬ Summable (fun n : ℕ => twistPowHom q₀ unitCMul s n) := by
          intro hsmC
          apply hnot
          have hre : Summable (fun n : ℕ => (twistPowHom q₀ unitCMul s n).re) :=
            Complex.reCLM.summable hsmC
          refine hre.congr fun n => ?_
          by_cases hn0 : n = 0
          · subst hn0; simp [twistPowHom, unitCMul]
          · by_cases hcop : Nat.Coprime n q₀
            · simp only [twistPowHom, unitCMul, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hn0, ↓reduceIte]
              rw [if_pos hcop, if_pos hcop, one_mul, Complex.ofReal_re]
            · simp only [twistPowHom, unitCMul, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hn0, ↓reduceIte]
              rw [if_neg hcop, if_neg hcop, Complex.zero_re]
        rw [tsum_eq_zero_of_not_summable hnot, tsum_eq_zero_of_not_summable hnotC, Complex.ofReal_zero]
      by_cases hsm' : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else if Nat.Coprime n q₀ then (n : ℝ) ^ (-s) else 0)
      · exact hsm hsm'
      · exact hnot_case hsm'
  have hsum_dist : Summable (fun n : ℕ => if n.Prime then (1 - (h n).re) / (n : ℝ) else 0) := by
    refine summable_of_sum_range_le (c := 2 * Q) (fun n => by
      by_cases hn : n.Prime
      · rw [if_pos hn]; apply div_nonneg _ (Nat.cast_nonneg _)
        have := (Complex.abs_re_le_norm (h n)).trans_eq (hh_norm n hn.one_le)
        linarith [(abs_le.mp this).2]
      · simp [hn]) fun N => ?_
    calc ∑ n ∈ Finset.range N, (if n.Prime then (1 - (h n).re) / (n : ℝ) else 0)
        ≤ ∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) := by
          rw [← Finset.sum_filter]
          refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_
          · intro p hp
            rw [mem_filter, mem_range] at hp
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.2.one_le, hp.1.le⟩, hp.2⟩
          · have hpp := (mem_filter.mp hp).2
            apply div_nonneg _ (Nat.cast_nonneg _)
            have := (Complex.abs_re_le_norm (h p)).trans_eq (hh_norm p hpp.one_le)
            linarith [(abs_le.mp this).2]
      _ ≤ 2 * Q := hh_dist N
  let Tail : ℕ → ℝ := fun P₀ => ∑' p : Nat.Primes,
    if P₀ ≤ (p : ℕ) then (1 - (h p).re) / ((p : ℕ) : ℝ) else 0
  have hTail_sum : ∀ P₀ : ℕ, Summable (fun p : Nat.Primes =>
      if P₀ ≤ (p : ℕ) then (1 - (h p).re) / ((p : ℕ) : ℝ) else 0) := by
    intro P₀
    have hsmP : Summable (fun p : Nat.Primes => (1 - (h p).re) / ((p : ℕ) : ℝ)) := by
      have hcomp := hsum_dist.comp_injective (Subtype.val_injective (p := Nat.Prime))
      refine hcomp.congr fun p => ?_
      change (if (p : ℕ).Prime then (1 - (h p).re) / ((p : ℕ) : ℝ) else 0) = _
      rw [if_pos p.prop]
    exact hsmP.of_nonneg_of_le
      (fun p => by
        by_cases hP : P₀ ≤ (p : ℕ)
        · rw [if_pos hP]; apply div_nonneg _ (Nat.cast_nonneg _)
          have := (Complex.abs_re_le_norm (h p)).trans_eq (hh_norm p p.prop.one_le)
          linarith [(abs_le.mp this).2]
        · rw [if_neg hP])
      (fun p => by
        by_cases hP : P₀ ≤ (p : ℕ)
        · rw [if_pos hP]
        · rw [if_neg hP]; apply div_nonneg _ (Nat.cast_nonneg _)
          have := (Complex.abs_re_le_norm (h p)).trans_eq (hh_norm p p.prop.one_le)
          linarith [(abs_le.mp this).2])
  have htail_dist : Tendsto Tail atTop (𝓝 0) := by
    let totD : ℝ := ∑' n : ℕ, if n.Prime then (1 - (h n).re) / (n : ℝ) else 0
    have ht := hsum_dist.hasSum.tendsto_sum_nat
    have hzero : Tendsto (fun P₀ : ℕ =>
        totD - ∑ n ∈ Finset.range P₀, if n.Prime then (1 - (h n).re) / (n : ℝ) else 0) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := totD)).sub ht
      simpa [totD] using h1
    refine squeeze_zero' (Eventually.of_forall fun P₀ => tsum_nonneg fun p => by
      by_cases hP : P₀ ≤ (p : ℕ)
      · rw [if_pos hP]; apply div_nonneg _ (Nat.cast_nonneg _)
        have := (Complex.abs_re_le_norm (h p)).trans_eq (hh_norm p p.prop.one_le)
        linarith [(abs_le.mp this).2]
      · rw [if_neg hP]) ?_ hzero
    refine Eventually.of_forall fun P₀ => ?_
    have htailN : (∑' n : ℕ, if P₀ ≤ n then (if n.Prime then (1 - (h n).re) / (n : ℝ) else 0) else 0) =
        totD - ∑ n ∈ Finset.range P₀, if n.Prime then (1 - (h n).re) / (n : ℝ) else 0 := by
      have hsplitN := hsum_dist.sum_add_tsum_nat_add P₀
      have htail_shift : (∑' n : ℕ, if P₀ ≤ n then (if n.Prime then (1 - (h n).re) / (n : ℝ) else 0) else 0) =
          ∑' k : ℕ, (if (k + P₀).Prime then (1 - (h (k + P₀)).re) / ((k + P₀ : ℕ) : ℝ) else 0) := by
        refine tsum_eq_tsum_of_ne_zero_bij (i := fun x => x.1 + P₀)
          (fun x y hxy => Subtype.ext (Nat.add_right_cancel hxy))
          (fun n hn => ?_) (fun x => ?_)
        · have hge : P₀ ≤ n := by
            by_contra hlt; apply hn; dsimp only; rw [if_neg hlt]
          refine ⟨⟨n - P₀, ?_⟩, Nat.sub_add_cancel hge⟩
          simpa [Nat.sub_add_cancel hge, hge] using hn
        · simp [Nat.le_add_left P₀ x.1]
      rw [htail_shift]
      dsimp [totD]
      linarith
    rw [← htailN]
    refine le_of_eq (tsum_eq_tsum_of_ne_zero_bij
      (f := fun p : Nat.Primes => if P₀ ≤ (p : ℕ) then (1 - (h p).re) / ((p : ℕ) : ℝ) else 0)
      (g := fun n : ℕ => if P₀ ≤ n then (if n.Prime then (1 - (h n).re) / (n : ℝ) else 0) else 0)
      (i := fun x => ⟨x.1, by by_contra hnp; apply x.2; by_cases hP : P₀ ≤ x.1 <;> simp [hP, hnp]⟩)
      (fun x y hxy => Subtype.ext (congrArg (fun p : Nat.Primes => (p : ℕ)) hxy)) ?_ ?_)
    · intro p hp
      have hP : P₀ ≤ (p : ℕ) := by by_contra hlt; apply hp; simp [hlt]
      refine ⟨⟨(p : ℕ), ?_⟩, Subtype.ext rfl⟩
      simpa [hP, p.prop] using hp
    · intro x
      simp only []
      by_cases hP : P₀ ≤ x.1
      · have hx_p : x.1.Prime := by by_contra hnp; apply x.2; simp [hP, hnp]
        simp [hP, hx_p]
      · exfalso; apply x.2; simp [hP]
  let U : ℕ → ℂ := fun Y =>
    (L0 (1 + (j : ℝ) / Real.log (Y : ℝ)) * ((Z0_fun q₀ (1 + 1 / Real.log (Y : ℝ)) : ℝ) : ℂ)) /
      (L0 (1 + 1 / Real.log (Y : ℝ)) * ((Z0_fun q₀ (1 + (j : ℝ) / Real.log (Y : ℝ)) : ℝ) : ℂ))
  have hU_bd : ∀ P₀ Y : ℕ, 3 ≤ P₀ → 3 ≤ Y →
      ‖U Y - 1‖ ≤ Real.exp (4 * (j : ℝ) * (P₀ : ℝ) * Real.log (P₀ : ℝ) * (1 / Real.log (Y : ℝ)) +
        Real.sqrt (32 * Tail P₀ * (33 * (j : ℝ) ^ 2 + 20))) - 1 := by
    intro P₀ Y hP0 hY
    have hlogY_gt1 : 1 < Real.log (Y : ℝ) := by
      have h1 : Real.exp 1 < (Y : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (3 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
        linarith
      exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < Y))).mpr h1
    have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
    set σ : ℝ := 1 / Real.log (Y : ℝ)
    have hσ_pos : 0 < σ := by dsimp [σ]; positivity
    have hs1 : 1 < 1 + σ := by linarith
    have hsj : 1 < 1 + (j : ℝ) * σ := by
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      linarith [mul_pos hj_pos hσ_pos]
    let f1 : ℕ →*₀ ℂ := twistPowHom q₀ h (1 + (j : ℝ) * σ)
    let f2 : ℕ →*₀ ℂ := twistPowHom q₀ h (1 + σ)
    let g1 : ℕ →*₀ ℂ := twistPowHom q₀ unitCMul (1 + (j : ℝ) * σ)
    let g2 : ℕ →*₀ ℂ := twistPowHom q₀ unitCMul (1 + σ)
    have hf1_bd : ∀ n, 1 ≤ n → ‖f1 n‖ ≤ (n : ℝ) ^ (-(1 + (j : ℝ) * σ)) := twistPowHom_norm_le hh_norm _
    have hf2_bd : ∀ n, 1 ≤ n → ‖f2 n‖ ≤ (n : ℝ) ^ (-(1 + σ)) := twistPowHom_norm_le hh_norm _
    have hg1_bd : ∀ n, 1 ≤ n → ‖g1 n‖ ≤ (n : ℝ) ^ (-(1 + (j : ℝ) * σ)) := twistPowHom_norm_le hu_norm _
    have hg2_bd : ∀ n, 1 ≤ n → ‖g2 n‖ ≤ (n : ℝ) ^ (-(1 + σ)) := twistPowHom_norm_le hu_norm _
    have hsum_f1 : Summable (fun n => ‖f1 n‖) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + (j : ℝ) * σ))) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hsj)
      refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [map_zero]; rw [Real.zero_rpow (by linarith)]
      · exact hf1_bd n (by omega)
    have hsum_f2 : Summable (fun n => ‖f2 n‖) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + σ))) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs1)
      refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [map_zero]; rw [Real.zero_rpow (by linarith)]
      · exact hf2_bd n (by omega)
    have hsum_g1 : Summable (fun n => ‖g1 n‖) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + (j : ℝ) * σ))) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hsj)
      refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [map_zero]; rw [Real.zero_rpow (by linarith)]
      · exact hg1_bd n (by omega)
    have hsum_g2 : Summable (fun n => ‖g2 n‖) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + σ))) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs1)
      refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [map_zero]; rw [Real.zero_rpow (by linarith)]
      · exact hg2_bd n (by omega)
    have he_f1 := EulerProduct.eulerProduct_completely_multiplicative hsum_f1
    have he_f2 := EulerProduct.eulerProduct_completely_multiplicative hsum_f2
    have he_g1 := EulerProduct.eulerProduct_completely_multiplicative hsum_g1
    have he_g2 := EulerProduct.eulerProduct_completely_multiplicative hsum_g2
    have hf2_ne : ∑' n, f2 n ≠ 0 := twistPowHom_tsum_ne_zero hh_norm hs1
    have hg1_ne : ∑' n, g1 n ≠ 0 := twistPowHom_tsum_ne_zero hu_norm hsj
    have hU_eq_tf : U Y = ((∑' n, f1 n) * (∑' n, g2 n)) / ((∑' n, f2 n) * (∑' n, g1 n)) := by
      have heq1 : L0 (1 + (j : ℝ) / Real.log (Y : ℝ)) = ∑' n, f1 n := by
        dsimp [f1, σ]; simp only [hL_eq, twistPowHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, mul_one_div]
      have heq2 : L0 (1 + 1 / Real.log (Y : ℝ)) = ∑' n, f2 n := by
        dsimp [f2, σ]; exact hL_eq _
      have heq3 : ((Z0_fun q₀ (1 + (j : ℝ) / Real.log (Y : ℝ)) : ℝ) : ℂ) = ∑' n, g1 n := by
        rw [hZ_eq]; dsimp [g1, σ]; simp only [twistPowHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, mul_one_div]
      have heq4 : ((Z0_fun q₀ (1 + 1 / Real.log (Y : ℝ)) : ℝ) : ℂ) = ∑' n, g2 n :=
        hZ_eq _
      dsimp [U]
      rw [heq1, heq2, heq3, heq4]
    have htend_U : Tendsto (fun N : ℕ =>
        ∏ p ∈ N.primesBelow, ((1 - g1 p) * (1 - f2 p)) / ((1 - f1 p) * (1 - g2 p)))
        atTop (𝓝 (U Y)) := by
      rw [hU_eq_tf]
      have hqt := (he_f1.mul he_g2).div (he_f2.mul he_g1) (mul_ne_zero hf2_ne hg1_ne)
      refine hqt.congr fun N => ?_
      calc ((fun x : ℕ => (∏ p ∈ x.primesBelow, (1 - f1 p)⁻¹) * (∏ p ∈ x.primesBelow, (1 - g2 p)⁻¹)) /
              fun x : ℕ => (∏ p ∈ x.primesBelow, (1 - f2 p)⁻¹) * (∏ p ∈ x.primesBelow, (1 - g1 p)⁻¹)) N
          = ((∏ p ∈ N.primesBelow, (1 - f1 p)⁻¹) * (∏ p ∈ N.primesBelow, (1 - g2 p)⁻¹)) /
              ((∏ p ∈ N.primesBelow, (1 - f2 p)⁻¹) * (∏ p ∈ N.primesBelow, (1 - g1 p)⁻¹)) := rfl
        _ = ∏ p ∈ N.primesBelow, (((1 - f1 p)⁻¹ * (1 - g2 p)⁻¹) / ((1 - f2 p)⁻¹ * (1 - g1 p)⁻¹)) := by
            symm; rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = ∏ p ∈ N.primesBelow, ((1 - g1 p) * (1 - f2 p)) / ((1 - f1 p) * (1 - g2 p)) := by
            refine prod_congr rfl fun p _ => ?_
            simp only [div_eq_mul_inv, mul_inv, inv_inv]
            ring
    let δ : ℕ → ℂ := fun p =>
      if Nat.Coprime p q₀ then
        (1 - h p) * Complex.ofReal ((p : ℝ) ^ (-(1 + σ)) - (p : ℝ) ^ (-(1 + (j : ℝ) * σ))) /
          ((1 - f1 p) * (1 - g2 p))
      else 0
    have hprod_δ : ∀ N : ℕ,
        ∏ p ∈ N.primesBelow, ((1 - g1 p) * (1 - f2 p)) / ((1 - f1 p) * (1 - g2 p)) =
          ∏ p ∈ N.primesBelow, (1 + δ p) := by
      intro N
      refine prod_congr rfl fun p hp => ?_
      have hpp := Nat.prime_of_mem_primesBelow hp
      by_cases hcop : Nat.Coprime p q₀
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have hne_f1 : 1 - f1 p ≠ 0 := by
          intro h0
          have h1 : ‖f1 p‖ ≤ 1 / 2 := by
            calc ‖f1 p‖ ≤ (p : ℝ) ^ (-(1 + (j : ℝ) * σ)) := hf1_bd p hpp.one_le
              _ ≤ (2 : ℝ) ^ (-(1 + (j : ℝ) * σ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
              _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
          have : f1 p = 1 := (sub_eq_zero.mp h0).symm
          rw [this, norm_one] at h1; linarith
        have hne_g2 : 1 - g2 p ≠ 0 := by
          intro h0
          have h1 : ‖g2 p‖ ≤ 1 / 2 := by
            calc ‖g2 p‖ ≤ (p : ℝ) ^ (-(1 + σ)) := hg2_bd p hpp.one_le
              _ ≤ (2 : ℝ) ^ (-(1 + σ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
              _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
          have : g2 p = 1 := (sub_eq_zero.mp h0).symm
          rw [this, norm_one] at h1; linarith
        have hden_ne : (1 - f1 p) * (1 - g2 p) ≠ 0 := mul_ne_zero hne_f1 hne_g2
        have hf1p : f1 p = h p * Complex.ofReal ((p : ℝ) ^ (-(1 + (j : ℝ) * σ))) := by
          simp [f1, twistPowHom, hpp.ne_zero, hcop]
        have hf2p : f2 p = h p * Complex.ofReal ((p : ℝ) ^ (-(1 + σ))) := by
          simp [f2, twistPowHom, hpp.ne_zero, hcop]
        have hg1p : g1 p = Complex.ofReal ((p : ℝ) ^ (-(1 + (j : ℝ) * σ))) := by
          simp [g1, twistPowHom, unitCMul, hpp.ne_zero, hcop]
        have hg2p : g2 p = Complex.ofReal ((p : ℝ) ^ (-(1 + σ))) := by
          simp [g2, twistPowHom, unitCMul, hpp.ne_zero, hcop]
        simp only [δ, if_pos hcop]
        field_simp [hne_f1, hne_g2, hden_ne]
        rw [hf1p, hf2p, hg1p, hg2p]
        push_cast
        ring
      · have hf1p : f1 p = 0 := by simp [f1, twistPowHom, hpp.ne_zero, hcop]
        have hf2p : f2 p = 0 := by simp [f2, twistPowHom, hpp.ne_zero, hcop]
        have hg1p : g1 p = 0 := by simp [g1, twistPowHom, unitCMul, hpp.ne_zero, hcop]
        have hg2p : g2 p = 0 := by simp [g2, twistPowHom, unitCMul, hpp.ne_zero, hcop]
        rw [hf1p, hf2p, hg1p, hg2p]
        simp [δ, hcop]
    have hδ_le : ∀ p : ℕ, p.Prime →
        ‖δ p‖ ≤ 4 * ‖1 - h p‖ * (p : ℝ)⁻¹ * ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)) := by
      intro p hpp
      by_cases hcop : Nat.Coprime p q₀
      · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
        have hf1p_half : ‖f1 p‖ ≤ 1 / 2 := by
          calc ‖f1 p‖ ≤ (p : ℝ) ^ (-(1 + (j : ℝ) * σ)) := hf1_bd p hpp.one_le
            _ ≤ (2 : ℝ) ^ (-(1 + (j : ℝ) * σ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
            _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
        have hg2p_half : ‖g2 p‖ ≤ 1 / 2 := by
          calc ‖g2 p‖ ≤ (p : ℝ) ^ (-(1 + σ)) := hg2_bd p hpp.one_le
            _ ≤ (2 : ℝ) ^ (-(1 + σ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
            _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
        have hden_lb : 1 / 4 ≤ ‖(1 - f1 p) * (1 - g2 p)‖ := by
          have h1 : 1 / 2 ≤ ‖1 - f1 p‖ := by
            have := norm_sub_norm_le (1 : ℂ) (f1 p); rw [norm_one] at this; linarith
          have h2 : 1 / 2 ≤ ‖1 - g2 p‖ := by
            have := norm_sub_norm_le (1 : ℂ) (g2 p); rw [norm_one] at this; linarith
          rw [norm_mul]
          nlinarith
        have hdiff_nn : 0 ≤ (p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ) := by
          have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          have := Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith : -(j : ℝ) * σ ≤ -σ)
          linarith
        have hfac : (p : ℝ) ^ (-(1 + σ)) - (p : ℝ) ^ (-(1 + (j : ℝ) * σ)) =
            (p : ℝ)⁻¹ * ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)) := by
          have h1 : (p : ℝ) ^ (-(1 + σ)) = (p : ℝ)⁻¹ * (p : ℝ) ^ (-σ) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hp_pos]; ring_nf
          have h2 : (p : ℝ) ^ (-(1 + (j : ℝ) * σ)) = (p : ℝ)⁻¹ * (p : ℝ) ^ (-(j : ℝ) * σ) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hp_pos]; ring_nf
          rw [h1, h2]; ring
        have hdiff_nn' : 0 ≤ (p : ℝ) ^ (-(1 + σ)) - (p : ℝ) ^ (-(1 + (j : ℝ) * σ)) := by
          rw [hfac]; exact mul_nonneg (inv_nonneg.mpr hp_pos.le) hdiff_nn
        simp only [δ, if_pos hcop]
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn', hfac]
        have hinv4 : ‖(1 - f1 p) * (1 - g2 p)‖⁻¹ ≤ 4 := by
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hden_lb
          linarith
        rw [div_eq_mul_inv]
        calc (‖1 - h p‖ * ((p : ℝ)⁻¹ * ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)))) * ‖(1 - f1 p) * (1 - g2 p)‖⁻¹
            ≤ (‖1 - h p‖ * ((p : ℝ)⁻¹ * ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)))) * 4 :=
              mul_le_mul_of_nonneg_left hinv4 (mul_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hp_pos.le) hdiff_nn))
          _ = 4 * ‖1 - h p‖ * (p : ℝ)⁻¹ * ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)) := by ring
      · simp only [δ, if_neg hcop, norm_zero]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
        have hdiff_nn : 0 ≤ (p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ) := by
          have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          have := Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith : -(j : ℝ) * σ ≤ -σ)
          linarith
        positivity
    have hsum_fin_le : ∀ N : ℕ, ∑ p ∈ N.primesBelow, ‖δ p‖ ≤
        4 * (j : ℝ) * (P₀ : ℝ) * Real.log (P₀ : ℝ) * σ +
          Real.sqrt (32 * Tail P₀ * (33 * (j : ℝ) ^ 2 + 20)) := by
      intro N
      have hsplitN : ∑ p ∈ N.primesBelow, ‖δ p‖ =
          (∑ p ∈ N.primesBelow.filter (fun p => p < P₀), ‖δ p‖) +
          (∑ p ∈ N.primesBelow.filter (fun p => ¬ p < P₀), ‖δ p‖) :=
        (Finset.sum_filter_add_sum_filter_not N.primesBelow (fun p => p < P₀) (fun p => ‖δ p‖)).symm
      rw [hsplitN]
      have hlo : ∑ p ∈ N.primesBelow.filter (fun p => p < P₀), ‖δ p‖ ≤
          4 * (j : ℝ) * (P₀ : ℝ) * Real.log (P₀ : ℝ) * σ := by
        have hterm : ∀ p ∈ N.primesBelow.filter (fun p => p < P₀),
            ‖δ p‖ ≤ 4 * (j : ℝ) * Real.log (P₀ : ℝ) * σ := by
          intro p hp
          have hmem := mem_filter.mp hp
          have hpp := Nat.prime_of_mem_primesBelow hmem.1
          have hp_lt : p < P₀ := hmem.2
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
          have hlogP0_nn : 0 ≤ Real.log (P₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P₀))
          have hnorm1h : ‖1 - h p‖ ≤ 2 := by
            calc ‖1 - h p‖ ≤ ‖(1 : ℂ)‖ + ‖h p‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_one, hh_norm p hpp.one_le]; norm_num
          have hdiff_le : (p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ) ≤ (j : ℝ) * σ * Real.log (P₀ : ℝ) := by
            have h1 : (p : ℝ) ^ (-σ) ≤ 1 :=
              (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith : -σ ≤ 0)).trans_eq (Real.rpow_zero _)
            have h2 : 1 - (p : ℝ) ^ (-((j : ℝ) - 1) * σ) ≤ ((j : ℝ) - 1) * σ * Real.log (p : ℝ) := by
              have hexp : (p : ℝ) ^ (-((j : ℝ) - 1) * σ) = Real.exp (-(((j : ℝ) - 1) * σ * Real.log (p : ℝ))) := by
                rw [Real.rpow_def_of_pos hp_pos]; congr 1; ring
              rw [hexp]
              linarith [Real.add_one_le_exp (-(((j : ℝ) - 1) * σ * Real.log (p : ℝ)))]
            have hsplit_p : (p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ) =
                (p : ℝ) ^ (-σ) * (1 - (p : ℝ) ^ (-((j : ℝ) - 1) * σ)) := by
              have hadd : (p : ℝ) ^ (-σ) * (p : ℝ) ^ (-((j : ℝ) - 1) * σ) = (p : ℝ) ^ (-(j : ℝ) * σ) := by
                rw [← Real.rpow_add hp_pos]; congr 1; ring
              linarith
            have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
            have h1_sub_nn : 0 ≤ 1 - (p : ℝ) ^ (-((j : ℝ) - 1) * σ) := by
              have : (p : ℝ) ^ (-((j : ℝ) - 1) * σ) ≤ 1 :=
                (Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith)).trans_eq (Real.rpow_zero _)
              linarith
            have hlogp_le : Real.log (p : ℝ) ≤ Real.log (P₀ : ℝ) :=
              Real.log_le_log hp_pos (by exact_mod_cast hp_lt.le)
            calc (p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)
                = (p : ℝ) ^ (-σ) * (1 - (p : ℝ) ^ (-((j : ℝ) - 1) * σ)) := hsplit_p
              _ ≤ 1 * (((j : ℝ) - 1) * σ * Real.log (p : ℝ)) :=
                  mul_le_mul h1 h2 h1_sub_nn zero_le_one
              _ ≤ (j : ℝ) * σ * Real.log (p : ℝ) := by
                  have := Real.log_nonneg hp1; nlinarith
              _ ≤ (j : ℝ) * σ * Real.log (P₀ : ℝ) := by
                  gcongr
          have hinvp : (p : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
          calc ‖δ p‖ ≤ 4 * ‖1 - h p‖ * (p : ℝ)⁻¹ * ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)) := hδ_le p hpp
            _ ≤ 4 * 2 * (1 / 2) * ((j : ℝ) * σ * Real.log (P₀ : ℝ)) := by
                have hdiff_nn : 0 ≤ (p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ) := by
                  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
                  have := Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith : -(j : ℝ) * σ ≤ -σ)
                  linarith
                gcongr
            _ = 4 * (j : ℝ) * Real.log (P₀ : ℝ) * σ := by ring
        have hcard : ((N.primesBelow.filter (fun p => p < P₀)).card : ℝ) ≤ (P₀ : ℝ) := by
          have hsub : N.primesBelow.filter (fun p => p < P₀) ⊆ Finset.range P₀ := by
            intro p hp; exact mem_range.mpr (mem_filter.mp hp).2
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range P₀)
        have hlogP0_nn : 0 ≤ Real.log (P₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P₀))
        calc ∑ p ∈ N.primesBelow.filter (fun p => p < P₀), ‖δ p‖
            ≤ ∑ _p ∈ N.primesBelow.filter (fun p => p < P₀), 4 * (j : ℝ) * Real.log (P₀ : ℝ) * σ := sum_le_sum hterm
          _ = ((N.primesBelow.filter (fun p => p < P₀)).card : ℝ) * (4 * (j : ℝ) * Real.log (P₀ : ℝ) * σ) := by simp
          _ ≤ (P₀ : ℝ) * (4 * (j : ℝ) * Real.log (P₀ : ℝ) * σ) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 4 * (j : ℝ) * (P₀ : ℝ) * Real.log (P₀ : ℝ) * σ := by ring
      have hhi : ∑ p ∈ N.primesBelow.filter (fun p => ¬ p < P₀), ‖δ p‖ ≤
          Real.sqrt (32 * Tail P₀ * (33 * (j : ℝ) ^ 2 + 20)) := by
        let Shi := N.primesBelow.filter (fun p => ¬ p < P₀)
        let ufn : ℕ → ℝ := fun p => 4 * ‖1 - h p‖ / Real.sqrt (p : ℝ)
        let vfn : ℕ → ℝ := fun p => ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)) / Real.sqrt (p : ℝ)
        have hstep : ∑ p ∈ Shi, ‖δ p‖ ≤ ∑ p ∈ Shi, ufn p * vfn p := by
          refine sum_le_sum fun p hp => ?_
          have hpp := Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
          calc ‖δ p‖ ≤ 4 * ‖1 - h p‖ * (p : ℝ)⁻¹ * ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)) := hδ_le p hpp
            _ = ufn p * vfn p := by
                dsimp [ufn, vfn]
                rw [div_mul_div_comm, Real.mul_self_sqrt hp_pos.le, div_eq_mul_inv]
                ring
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Shi ufn vfn
        let S_pr : Finset Nat.Primes := Shi.attach.map
          ⟨fun p => (⟨p.1, Nat.prime_of_mem_primesBelow (mem_filter.mp p.2).1⟩ : Nat.Primes),
           fun _ _ h => Subtype.ext (by injection h)⟩
        have hu_sum : ∑ p ∈ Shi, (ufn p) ^ 2 ≤ 32 * Tail P₀ := by
          have hpw : ∀ p ∈ Shi, (ufn p) ^ 2 = 32 * (if P₀ ≤ p then (1 - (h p).re) / (p : ℝ) else 0) := by
            intro p hp
            have hmem := mem_filter.mp hp
            have hpp := Nat.prime_of_mem_primesBelow hmem.1
            have hge : P₀ ≤ p := Nat.not_lt.mp hmem.2
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
            have hnorm_sq : ‖1 - h p‖ ^ 2 = 2 * (1 - (h p).re) := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              have hre2 : ((h p).re) ^ 2 + ((h p).im) ^ 2 = 1 := by
                have := Complex.normSq_eq_norm_sq (h p)
                rw [Complex.normSq_apply, hh_norm p hpp.one_le] at this
                linarith [show ((h p).re) ^ 2 + ((h p).im) ^ 2 = (h p).re * (h p).re + (h p).im * (h p).im by ring]
              simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
              nlinarith
            rw [if_pos hge]
            dsimp [ufn]
            rw [div_pow, mul_pow, Real.sq_sqrt hp_pos.le, hnorm_sq]
            ring
          rw [sum_congr rfl hpw, ← mul_sum]
          gcongr
          have hmap_eq : ∑ p ∈ S_pr, (if P₀ ≤ (p : ℕ) then (1 - (h p).re) / ((p : ℕ) : ℝ) else 0) =
              ∑ p ∈ Shi, (if P₀ ≤ p then (1 - (h p).re) / (p : ℝ) else 0) := by
            rw [Finset.sum_map]
            exact Finset.sum_attach Shi (fun p => if P₀ ≤ p then (1 - (h p).re) / (p : ℝ) else 0)
          rw [← hmap_eq]
          exact (hTail_sum P₀).sum_le_tsum S_pr fun p _ => by
            by_cases hP : P₀ ≤ (p : ℕ)
            · rw [if_pos hP]; apply div_nonneg _ (Nat.cast_nonneg _)
              have := (Complex.abs_re_le_norm (h p)).trans_eq (hh_norm p p.prop.one_le)
              linarith [(abs_le.mp this).2]
            · rw [if_neg hP]
        have hv_sum : ∑ p ∈ Shi, (vfn p) ^ 2 ≤ 33 * (j : ℝ) ^ 2 + 20 := by
          have hpw : ∀ p ∈ Shi, (vfn p) ^ 2 =
              ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / (p : ℝ) := by
            intro p hp
            have hpp := Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
            dsimp [vfn]
            rw [div_pow, Real.sq_sqrt hp_pos.le]
          rw [sum_congr rfl hpw]
          have hmap_eq : ∑ p ∈ S_pr, (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ) =
              ∑ p ∈ Shi, ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / (p : ℝ) := by
            rw [Finset.sum_map]
            exact Finset.sum_attach Shi (fun p => ((p : ℝ) ^ (-σ) - (p : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / (p : ℝ))
          rw [← hmap_eq]
          have hsum_all_p : Summable (fun p : Nat.Primes =>
              (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ)) := by
            refine (summable_primes_rpow hs1).of_nonneg_of_le (fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) fun p => ?_
            have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_le
            have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
            have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
            have h0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ) := by
              have := Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith : -(j : ℝ) * σ ≤ -σ)
              linarith
            have hle1 : ((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ) ≤ ((p : ℕ) : ℝ) ^ (-σ) := by
              linarith [Real.rpow_nonneg hp_pos.le (-(j : ℝ) * σ)]
            have hsq := pow_le_pow_left₀ h0 hle1 2
            have h2s : (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 = ((p : ℕ) : ℝ) ^ (-(2 * σ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; ring_nf
            have h2s_le : ((p : ℕ) : ℝ) ^ (-(2 * σ)) ≤ ((p : ℕ) : ℝ) ^ (-σ) :=
              Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
            calc (((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-(j : ℝ) * σ)) ^ 2 / ((p : ℕ) : ℝ)
                ≤ ((p : ℕ) : ℝ) ^ (-σ) / ((p : ℕ) : ℝ) := by
                  gcongr; exact hsq.trans (h2s ▸ h2s_le)
              _ = ((p : ℕ) : ℝ) ^ (-(1 + σ)) := by
                  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]; ring_nf
          exact (hsum_all_p.sum_le_tsum S_pr fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)).trans
            (primes_rpow_diff_sq_sum_le hY hj)
        have hu_nn : 0 ≤ ∑ p ∈ Shi, (ufn p) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        have hv_nn : 0 ≤ ∑ p ∈ Shi, (vfn p) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        have hTail_nn : 0 ≤ Tail P₀ := tsum_nonneg fun p => by
          by_cases hP : P₀ ≤ (p : ℕ)
          · rw [if_pos hP]; apply div_nonneg _ (Nat.cast_nonneg _)
            have := (Complex.abs_re_le_norm (h p)).trans_eq (hh_norm p p.prop.one_le)
            linarith [(abs_le.mp this).2]
          · rw [if_neg hP]
        have hsq_bd : (∑ p ∈ Shi, ‖δ p‖) ^ 2 ≤ 32 * Tail P₀ * (33 * (j : ℝ) ^ 2 + 20) := by
          calc (∑ p ∈ Shi, ‖δ p‖) ^ 2 ≤ (∑ p ∈ Shi, ufn p * vfn p) ^ 2 :=
                pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hstep 2
            _ ≤ (∑ p ∈ Shi, (ufn p) ^ 2) * (∑ p ∈ Shi, (vfn p) ^ 2) := hcs
            _ ≤ (32 * Tail P₀) * (33 * (j : ℝ) ^ 2 + 20) := mul_le_mul hu_sum hv_sum hv_nn (mul_nonneg (by norm_num) hTail_nn)
        exact Real.le_sqrt_of_sq_le hsq_bd
      linarith
    have hfin_bd : ∀ N : ℕ,
        ‖(∏ p ∈ N.primesBelow, ((1 - g1 p) * (1 - f2 p)) / ((1 - f1 p) * (1 - g2 p))) - 1‖ ≤
          Real.exp (4 * (j : ℝ) * (P₀ : ℝ) * Real.log (P₀ : ℝ) * σ +
            Real.sqrt (32 * Tail P₀ * (33 * (j : ℝ) ^ 2 + 20))) - 1 := by
      intro N
      rw [hprod_δ N]
      calc ‖(∏ p ∈ N.primesBelow, (1 + δ p)) - 1‖
          ≤ Real.exp (∑ p ∈ N.primesBelow, ‖δ p‖) - 1 := finProd_sub_one_le _ _
        _ ≤ Real.exp (4 * (j : ℝ) * (P₀ : ℝ) * Real.log (P₀ : ℝ) * σ +
              Real.sqrt (32 * Tail P₀ * (33 * (j : ℝ) ^ 2 + 20))) - 1 := by
            gcongr; exact hsum_fin_le N
    exact le_of_tendsto (htend_U.sub tendsto_const_nhds).norm (Eventually.of_forall hfin_bd)
  have hU_tend : Tendsto U atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlog_pos_et : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    set η : ℝ := Real.log (1 + ε)
    have hsqrt_tend : Tendsto (fun P₀ : ℕ => Real.sqrt (32 * Tail P₀ * (33 * (j : ℝ) ^ 2 + 20))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun P₀ : ℕ => 32 * Tail P₀ * (33 * (j : ℝ) ^ 2 + 20)) atTop (𝓝 0) := by
        simpa using (htail_dist.const_mul 32).mul_const (33 * (j : ℝ) ^ 2 + 20)
      have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
      rw [Real.sqrt_zero] at h1
      exact h1
    obtain ⟨P₀, hP₀_bd⟩ := (Metric.tendsto_atTop.mp hsqrt_tend) (η / 2) (by linarith)
    set P1 := max P₀ 3
    have hP1_sqrt : Real.sqrt (32 * Tail P1 * (33 * (j : ℝ) ^ 2 + 20)) ≤ η / 2 := by
      have h := hP₀_bd P1 (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h
      exact h.le
    have hσ_tend : Tendsto (fun Y : ℕ => 4 * (j : ℝ) * (P1 : ℝ) * Real.log (P1 : ℝ) * (1 / Real.log (Y : ℝ)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun Y : ℕ => 1 / Real.log (Y : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using h1.const_mul (4 * (j : ℝ) * (P1 : ℝ) * Real.log (P1 : ℝ))
    obtain ⟨Y₀, hY₀_bd⟩ := (Metric.tendsto_atTop.mp hσ_tend) (η / 2) (by linarith)
    refine ⟨max Y₀ 3, fun Y hY => ?_⟩
    have hY3 : 3 ≤ Y := le_trans (le_max_right _ _) hY
    have hY_lo := hY₀_bd Y (le_trans (le_max_left _ _) hY)
    have hlogY_gt1 : 1 < Real.log (Y : ℝ) := by
      have h1 : Real.exp 1 < (Y : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (3 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY3
        linarith
      exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < Y))).mpr h1
    have hP1_log : 0 ≤ Real.log (P1 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P1))
    have hlo_nn : 0 ≤ 4 * (j : ℝ) * (P1 : ℝ) * Real.log (P1 : ℝ) * (1 / Real.log (Y : ℝ)) := by
      have hlp : 0 < Real.log (Y : ℝ) := by linarith
      positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hlo_nn] at hY_lo
    have hbd := hU_bd P1 Y (le_max_right _ _) hY3
    have hlt_exp : 4 * (j : ℝ) * (P1 : ℝ) * Real.log (P1 : ℝ) * (1 / Real.log (Y : ℝ)) +
        Real.sqrt (32 * Tail P1 * (33 * (j : ℝ) ^ 2 + 20)) < η := by linarith
    rw [dist_eq_norm]
    calc ‖U Y - 1‖
        ≤ Real.exp (4 * (j : ℝ) * (P1 : ℝ) * Real.log (P1 : ℝ) * (1 / Real.log (Y : ℝ)) +
            Real.sqrt (32 * Tail P1 * (33 * (j : ℝ) ^ 2 + 20))) - 1 := hbd
      _ < Real.exp η - 1 := by gcongr
      _ = ε := by rw [Real.exp_log (by linarith)]; ring
  have hZ_tendC : Tendsto (fun Y : ℕ => ((Z0_fun q₀ (1 + (j : ℝ) / Real.log (Y : ℝ)) : ℝ) : ℂ) /
      ((Z0_fun q₀ (1 + 1 / Real.log (Y : ℝ)) : ℝ) : ℂ)) atTop (𝓝 (1 / (j : ℂ))) := by
    have hlim : Tendsto (fun Y : ℕ => ((Z0_fun q₀ (1 + (j : ℝ) / Real.log (Y : ℝ)) /
        Z0_fun q₀ (1 + 1 / Real.log (Y : ℝ)) : ℝ) : ℂ)) atTop (𝓝 (((1 / (j : ℝ) : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.tendsto _).comp (Z0_fun_ratio_tendsto hj)
    have hlim_eq : (((1 / (j : ℝ) : ℝ) : ℂ)) = 1 / (j : ℂ) := by push_cast; ring
    rw [hlim_eq] at hlim
    refine hlim.congr fun Y => by push_cast; rfl
  have hmul_tend := hU_tend.mul hZ_tendC
  rw [one_mul] at hmul_tend
  refine hmul_tend.congr' ?_
  have hev_log : ∀ᶠ Y : ℕ in atTop, 3 ≤ Y := eventually_ge_atTop 3
  filter_upwards [hev_log] with Y hY3
  have hlogY_gt1 : 1 < Real.log (Y : ℝ) := by
    have h1 : Real.exp 1 < (Y : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY3
      linarith
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < Y))).mpr h1
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hs1 : 1 < 1 + 1 / Real.log (Y : ℝ) := by linarith [show 0 < 1 / Real.log (Y : ℝ) by positivity]
  have hsj : 1 < 1 + (j : ℝ) / Real.log (Y : ℝ) := by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    linarith [div_pos hj_pos hlogY_pos]
  have hL1_ne : L0 (1 + 1 / Real.log (Y : ℝ)) ≠ 0 := by
    rw [hL_eq]; exact twistPowHom_tsum_ne_zero hh_norm hs1
  have hZ1_ne : ((Z0_fun q₀ (1 + 1 / Real.log (Y : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    rw [hZ_eq]; exact twistPowHom_tsum_ne_zero hu_norm hs1
  have hZj_ne : ((Z0_fun q₀ (1 + (j : ℝ) / Real.log (Y : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    rw [hZ_eq]; exact twistPowHom_tsum_ne_zero hu_norm hsj
  set Lsj : ℂ := L0 (1 + (j : ℝ) / Real.log (Y : ℝ))
  set Ls1 : ℂ := L0 (1 + 1 / Real.log (Y : ℝ))
  set Zsj : ℂ := ((Z0_fun q₀ (1 + (j : ℝ) / Real.log (Y : ℝ)) : ℝ) : ℂ)
  set Zs1 : ℂ := ((Z0_fun q₀ (1 + 1 / Real.log (Y : ℝ)) : ℝ) : ℂ)
  change ((Lsj * Zs1) / (Ls1 * Zsj)) * (Zsj / Zs1) = Lsj / Ls1
  field_simp [hL1_ne, hZ1_ne, hZj_ne]


/- ### Group 4: Real-parameter equidistribution, finite transfer, and main theorem -/

private lemma rpow_nat_diff_sum_le {Xr : ℝ} (hX100 : (100 : ℝ) ≤ Xr) :
    let X : ℕ := Nat.floor Xr
    let s₀ : ℝ := 1 + 1 / Real.log Xr
    let sNat : ℝ := 1 + 1 / Real.log (X : ℝ)
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else |(n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-sNat)|) ≤ 48 := by
  intro X s₀ sNat
  have hX100N : 100 ≤ X := Nat.le_floor hX100
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXr_pos : (0 : ℝ) < Xr := by linarith
  have hX_le_Xr : (X : ℝ) ≤ Xr := Nat.floor_le (by linarith)
  have hXr_lt_X1 : Xr < (X : ℝ) + 1 := Nat.lt_floor_add_one Xr
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have h1 : Real.exp 1 < (X : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100N
      linarith
    exact (Real.lt_log_iff_exp_lt hXpos).mpr h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hlogXr_ge : Real.log (X : ℝ) ≤ Real.log Xr := Real.log_le_log hXpos hX_le_Xr
  have hlogXr_gt1 : 1 < Real.log Xr := lt_of_lt_of_le hlogX_gt1 hlogXr_ge
  have hlogXr_pos : 0 < Real.log Xr := by linarith
  have hs0_gt1 : 1 < s₀ := by dsimp [s₀]; linarith [show 0 < 1 / Real.log Xr by positivity]
  have hsNat_ge_s0 : s₀ ≤ sNat := by
    dsimp [s₀, sNat]
    linarith [one_div_le_one_div_of_le hlogX_pos hlogXr_ge]
  set ε : ℝ := sNat - s₀
  have hε_nn : 0 ≤ ε := by linarith
  have hlog_diff : Real.log Xr - Real.log (X : ℝ) ≤ 1 / (X : ℝ) := by
    rw [← Real.log_div hXr_pos.ne' hXpos.ne']
    have hsub := Real.log_le_sub_one_of_pos (div_pos hXr_pos hXpos)
    have hdiv_le : Xr / (X : ℝ) - 1 ≤ 1 / (X : ℝ) := by
      rw [div_sub_one hXpos.ne', div_le_div_iff_of_pos_right hXpos]
      linarith
    exact hsub.trans hdiv_le
  have hε_le : ε ≤ 1 / (X : ℝ) := by
    have hε_eq : ε = (Real.log Xr - Real.log (X : ℝ)) / (Real.log (X : ℝ) * Real.log Xr) := by
      dsimp [ε, sNat, s₀]
      rw [add_sub_add_left_eq_sub, div_sub_div _ _ hlogX_pos.ne' hlogXr_pos.ne', one_mul, mul_one]
    rw [hε_eq]
    have hden_ge1 : 1 ≤ Real.log (X : ℝ) * Real.log Xr := by nlinarith
    calc (Real.log Xr - Real.log (X : ℝ)) / (Real.log (X : ℝ) * Real.log Xr)
        ≤ (Real.log Xr - Real.log (X : ℝ)) / 1 :=
          div_le_div_of_nonneg_left (by linarith) zero_lt_one hden_ge1
      _ = Real.log Xr - Real.log (X : ℝ) := div_one _
      _ ≤ 1 / (X : ℝ) := hlog_diff
  set δ : ℝ := 1 / (2 * Real.log Xr)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have h1d_gt1 : 1 < 1 + δ := by linarith
  have hsum_d : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + δ))) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr h1d_gt1)
    exact h1.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [positivity; exact le_rfl])
  have hpw : ∀ n : ℕ, (if n = 0 then (0 : ℝ) else |(n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-sNat)|) ≤
      (2 * Real.log Xr / (X : ℝ)) * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) := by
    intro n
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hge0 : 0 ≤ (n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-sNat) := by
        have := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -sNat ≤ -s₀)
        linarith
      rw [abs_of_nonneg hge0]
      have hfac : (n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-sNat) =
          (n : ℝ) ^ (-s₀) * (1 - (n : ℝ) ^ (-ε)) := by
        have hm : (n : ℝ) ^ (-s₀) * (n : ℝ) ^ (-ε) = (n : ℝ) ^ (-sNat) := by
          rw [← Real.rpow_add hn_pos]; congr 1; dsimp [ε]; ring
        linarith
      have h1_sub : 1 - (n : ℝ) ^ (-ε) ≤ ε * Real.log (n : ℝ) := by
        have hexp : (n : ℝ) ^ (-ε) = Real.exp (-(ε * Real.log (n : ℝ))) := by
          rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
        rw [hexp]
        linarith [Real.add_one_le_exp (-(ε * Real.log (n : ℝ)))]
      have hlogn_le : Real.log (n : ℝ) ≤ 2 * Real.log Xr * (n : ℝ) ^ δ := by
        have hnd : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos δ
        have hl := Real.log_le_sub_one_of_pos hnd
        rw [Real.log_rpow hn_pos] at hl
        have hmult : δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by linarith
        have hdiv := mul_le_mul_of_nonneg_left hmult (by positivity : 0 ≤ 2 * Real.log Xr)
        have hcancel : 2 * Real.log Xr * (δ * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
          dsimp [δ]; field_simp [hlogXr_pos.ne']
        linarith
      have hpow_comb : (n : ℝ) ^ (-s₀) * (n : ℝ) ^ δ = (n : ℝ) ^ (-(1 + δ)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; dsimp [s₀, δ]; ring
      calc (n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-sNat)
          = (n : ℝ) ^ (-s₀) * (1 - (n : ℝ) ^ (-ε)) := hfac
        _ ≤ (n : ℝ) ^ (-s₀) * (ε * (2 * Real.log Xr * (n : ℝ) ^ δ)) := by
            gcongr
            exact h1_sub.trans (mul_le_mul_of_nonneg_left hlogn_le hε_nn)
        _ = (ε * (2 * Real.log Xr)) * ((n : ℝ) ^ (-s₀) * (n : ℝ) ^ δ) := by ring
        _ = (ε * (2 * Real.log Xr)) * (n : ℝ) ^ (-(1 + δ)) := by rw [hpow_comb]
        _ ≤ ((1 / (X : ℝ)) * (2 * Real.log Xr)) * (n : ℝ) ^ (-(1 + δ)) := by
            gcongr
        _ = (2 * Real.log Xr / (X : ℝ)) * (n : ℝ) ^ (-(1 + δ)) := by ring
  have hsum_lhs : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else |(n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-sNat)|) :=
    (hsum_d.mul_left _).of_nonneg_of_le (fun _ => by split_ifs <;> positivity) hpw
  have htsum_d_le : (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) ≤ 3 * Real.log Xr := by
    have h1 := tsum_nat_rpow_neg_le h1d_gt1
    have hinv : 1 / (1 + δ - 1) = 2 * Real.log Xr := by
      dsimp [δ]; simp only [add_sub_cancel_left, one_div_one_div]
    rw [hinv] at h1
    linarith
  have hlogXr_sq : (Real.log Xr) ^ 2 ≤ 4 * Xr := by
    have hsqrt_pos : 0 < Xr ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hXr_pos _
    have hl := Real.log_le_sub_one_of_pos hsqrt_pos
    rw [Real.log_rpow hXr_pos] at hl
    have hle : (1 / 2 : ℝ) * Real.log Xr ≤ Xr ^ (1 / 2 : ℝ) := by linarith
    have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log Xr := by linarith
    have hsq := pow_le_pow_left₀ hlog_nn hle 2
    have hsq_r : (Xr ^ (1 / 2 : ℝ)) ^ 2 = Xr := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXr_pos.le]; norm_num
    rw [hsq_r] at hsq
    nlinarith
  have hXr_le_2X : Xr ≤ 2 * (X : ℝ) := by
    have : (1 : ℝ) ≤ (X : ℝ) := by linarith
    linarith
  calc (∑' n : ℕ, if n = 0 then (0 : ℝ) else |(n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-sNat)|)
      ≤ ∑' n : ℕ, (2 * Real.log Xr / (X : ℝ)) * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) :=
        Summable.tsum_le_tsum hpw hsum_lhs (hsum_d.mul_left _)
    _ = (2 * Real.log Xr / (X : ℝ)) * ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) :=
        tsum_mul_left
    _ ≤ (2 * Real.log Xr / (X : ℝ)) * (3 * Real.log Xr) :=
        mul_le_mul_of_nonneg_left htsum_d_le (by positivity)
    _ = 6 * (Real.log Xr) ^ 2 / (X : ℝ) := by ring
    _ ≤ 6 * (4 * (2 * (X : ℝ))) / (X : ℝ) := by
        gcongr; exact hlogXr_sq.trans (by linarith)
    _ = 48 := by field_simp [hXpos.ne']; ring

lemma equidist_h_good_shift_r {q₀ k H a m N₀ : ℕ} {Xr : ℝ} [NeZero q₀] (hk : 2 ≤ k) (hH : 4 ≤ H)
    (hX100 : (100 : ℝ) ≤ Xr) (hN0 : 1 ≤ N₀)
    (hgood : isGoodRes q₀ k H a) (hm : m ∈ Icc 1 (2 * H))
    {Q : ℝ} (hQ : 1 ≤ Q) (hq0Q : (q₀ : ℝ) ≤ Q)
    {h : ℕ →*₀ ℂ} (hh_norm : ∀ n, 1 ≤ n → ‖h n‖ = 1)
    (hh_q0 : ∀ p, p.Prime → p ∣ q₀ → h p = 1)
    (hh_dist : ∀ X : ℕ, ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) ≤ 2 * Q) :
    let s₀ : ℝ := 1 + 1 / Real.log Xr
    let L₀ : ℂ := ∑' n : ℕ, if n = 0 then (0 : ℂ) else
      if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0
    ‖(∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then h (n + m) * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) -
      (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * L₀‖ ≤
      8 * (H : ℝ) +
      (1 + (1 / ((q₀ ^ k : ℕ) : ℝ)) * (Real.log ((N₀ + 2 * H : ℕ) : ℝ) + 1)) +
      ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log Xr) ^ (1 / 4 : ℝ) +
      2 * Real.log ((q₀ ^ k : ℕ) : ℝ) + 96 := by
  intro s₀ L₀
  set X : ℕ := Nat.floor Xr
  have hX100N : 100 ≤ X := Nat.le_floor hX100
  have hX_le_Xr : (X : ℝ) ≤ Xr := Nat.floor_le (by linarith)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogXr_ge : Real.log (X : ℝ) ≤ Real.log Xr := Real.log_le_log hXpos hX_le_Xr
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have h1 : Real.exp 1 < (X : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100N
      linarith
    exact (Real.lt_log_iff_exp_lt hXpos).mpr h1
  have hlogXr_pos : 0 < Real.log Xr := by linarith
  set sNat : ℝ := 1 + 1 / Real.log (X : ℝ)
  have hs0 : 1 < s₀ := by dsimp [s₀]; linarith [show 0 < 1 / Real.log Xr by positivity]
  have hsNat : 1 < sNat := by dsimp [sNat]; linarith [show 0 < 1 / Real.log (X : ℝ) by positivity]
  have hdiff_sum : (∑' n : ℕ, if n = 0 then (0 : ℝ) else |(n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-sNat)|) ≤ 48 :=
    rpow_nat_diff_sum_le hX100
  have hsum_diff : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else |(n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-sNat)|) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-s₀)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs0)
    have h2 : Summable (fun n : ℕ => (n : ℝ) ^ (-sNat)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hsNat)
    refine (h1.add h2).of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun n => ?_
    split_ifs
    · positivity
    · exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
            abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)])
  let Tr : ℂ := ∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then h (n + m) * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0
  let Tn : ℂ := ∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then h (n + m) * Complex.ofReal ((n : ℝ) ^ (-sNat)) else 0
  let Ln : ℂ := ∑' n : ℕ, if n = 0 then (0 : ℂ) else if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-sNat)) else 0
  have hTr_sum : Summable (fun n : ℕ => if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then h (n + m) * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-s₀)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs0)
    refine Summable.of_norm_bounded h1 fun n => ?_
    split_ifs with hc
    · rw [norm_mul, hh_norm (n + m) (by omega), one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hTn_sum : Summable (fun n : ℕ => if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then h (n + m) * Complex.ofReal ((n : ℝ) ^ (-sNat)) else 0) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-sNat)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hsNat)
    refine Summable.of_norm_bounded h1 fun n => ?_
    split_ifs with hc
    · rw [norm_mul, hh_norm (n + m) (by omega), one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hLr_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-s₀)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs0)
    refine Summable.of_norm_bounded h1 fun n => ?_
    split_ifs with hn0 hc
    · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · rw [norm_mul, hh_norm n (by omega), one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hLn_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-sNat)) else 0) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-sNat)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hsNat)
    refine Summable.of_norm_bounded h1 fun n => ?_
    split_ifs with hn0 hc
    · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · rw [norm_mul, hh_norm n (by omega), one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hT_diff : ‖Tr - Tn‖ ≤ 48 := by
    have hsub : Tr - Tn = ∑' n : ℕ, (if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
        h (n + m) * Complex.ofReal ((n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-sNat)) else 0) := by
      rw [← hTr_sum.tsum_sub hTn_sum]
      congr 1; ext n; split_ifs <;> [push_cast; skip] <;> ring
    rw [hsub]
    have hpw : ∀ n : ℕ, ‖if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
        h (n + m) * Complex.ofReal ((n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-sNat)) else 0‖ ≤
        (if n = 0 then (0 : ℝ) else |(n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-sNat)|) := by
      intro n
      by_cases hc : N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k)
      · have hn0 : n ≠ 0 := by omega
        rw [if_pos hc, if_neg hn0, norm_mul, hh_norm (n + m) (by omega), one_mul,
          Complex.norm_real, Real.norm_eq_abs]
      · rw [if_neg hc, norm_zero]
        split_ifs <;> positivity
    have hsum_pw := hsum_diff.of_nonneg_of_le (fun _ => norm_nonneg _) hpw
    exact (norm_tsum_le_tsum_norm hsum_pw).trans ((Summable.tsum_le_tsum hpw hsum_pw hsum_diff).trans hdiff_sum)
  have hL_diff : ‖Ln - L₀‖ ≤ 48 := by
    have hsub : Ln - L₀ = ∑' n : ℕ, (if n = 0 then (0 : ℂ) else if Nat.Coprime n q₀ then
        h n * Complex.ofReal ((n : ℝ) ^ (-sNat) - (n : ℝ) ^ (-s₀)) else 0) := by
      rw [← hLn_sum.tsum_sub hLr_sum]
      congr 1; ext n; split_ifs <;> [skip; push_cast; skip] <;> ring
    rw [hsub]
    have hpw : ∀ n : ℕ, ‖if n = 0 then (0 : ℂ) else if Nat.Coprime n q₀ then
        h n * Complex.ofReal ((n : ℝ) ^ (-sNat) - (n : ℝ) ^ (-s₀)) else 0‖ ≤
        (if n = 0 then (0 : ℝ) else |(n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-sNat)|) := by
      intro n
      by_cases hn0 : n = 0
      · simp [hn0]
      · by_cases hc : Nat.Coprime n q₀
        · rw [if_neg hn0, if_pos hc, if_neg hn0, norm_mul, hh_norm n (by omega), one_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        · rw [if_neg hn0, if_neg hc, if_neg hn0, norm_zero]; positivity
    have hsum_pw := hsum_diff.of_nonneg_of_le (fun _ => norm_nonneg _) hpw
    exact (norm_tsum_le_tsum_norm hsum_pw).trans ((Summable.tsum_le_tsum hpw hsum_pw hsum_diff).trans hdiff_sum)
  have hnat_eq := equidist_h_good_shift (q₀ := q₀) (k := k) (H := H) (a := a) (m := m) (N₀ := N₀)
    (X := X) hk hH hX100N hN0 hgood hm hQ hq0Q hh_norm hh_q0 (hh_dist X)
  have hphi_ge1 : (1 : ℝ) ≤ ((q₀ ^ k).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos (NeZero.pos q₀) k)
  have hinv_phi : ‖(1 / ((q₀ ^ k).totient : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_natCast]
    exact (div_le_one (by positivity)).mpr hphi_ge1
  have hrpow_log : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log Xr) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hlogX_pos.le hlogXr_ge (by norm_num)
  have htri : Tr - (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * L₀ =
      (Tr - Tn) + (Tn - (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * Ln) +
      (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * (Ln - L₀) := by ring
  calc ‖Tr - (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * L₀‖
      ≤ ‖(Tr - Tn) + (Tn - (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * Ln)‖ +
          ‖(1 / ((q₀ ^ k).totient : ℝ) : ℂ) * (Ln - L₀)‖ := by
          rw [htri]; exact norm_add_le _ _
    _ ≤ (‖Tr - Tn‖ + ‖Tn - (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * Ln‖) +
          ‖(1 / ((q₀ ^ k).totient : ℝ) : ℂ)‖ * ‖Ln - L₀‖ := by
          gcongr; exact norm_add_le _ _; exact le_of_eq (norm_mul _ _)
    _ ≤ 48 + (8 * (H : ℝ) +
          (1 + (1 / ((q₀ ^ k : ℕ) : ℝ)) * (Real.log ((N₀ + 2 * H : ℕ) : ℝ) + 1)) +
          ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) +
          2 * Real.log ((q₀ ^ k : ℕ) : ℝ)) + 1 * 48 := by
          gcongr
    _ ≤ 8 * (H : ℝ) +
          (1 + (1 / ((q₀ ^ k : ℕ) : ℝ)) * (Real.log ((N₀ + 2 * H : ℕ) : ℝ) + 1)) +
          ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log Xr) ^ (1 / 4 : ℝ) +
          2 * Real.log ((q₀ ^ k : ℕ) : ℝ) + 96 := by
          have hexp_nn : 0 ≤ ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) := by positivity
          have h1 : ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤
              ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log Xr) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hrpow_log hexp_nn
          linarith

lemma tildeChi_shift_eq_of_mod_eq {q₀ k H a n m : ℕ} [NeZero q₀] (hk : 2 ≤ k)
    (χ₀ : DirichletCharacter ℂ q₀) (tildeχ : ℕ →*₀ ℂ)
    (htilde_cop : ∀ p, p.Prime → ¬ p ∣ q₀ → tildeχ p = χ₀ (p : ZMod q₀))
    (hgood : isGoodRes q₀ k H a) (hm : m ∈ Icc 1 (2 * H))
    (hmod : n % (q₀ ^ k) = a % (q₀ ^ k)) :
    tildeχ (n + m) = tildeχ (a + m) := by
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have hmod_am : (n + m) % (q₀ ^ k) = (a + m) % (q₀ ^ k) := by
    rw [Nat.add_mod, hmod, ← Nat.add_mod]
  have hgood_n : isGoodRes q₀ k H n := by
    intro p hp hpd m' hm' hpk_dvd
    have hpk_qk : p ^ k ∣ q₀ ^ k := pow_dvd_pow_of_dvd hpd k
    have hmod_m' : (n + m') % (q₀ ^ k) = (a + m') % (q₀ ^ k) := by
      rw [Nat.add_mod, hmod, ← Nat.add_mod]
    have hpk_mod : (n + m') % (p ^ k) = (a + m') % (p ^ k) := by
      have h := congrArg (fun x => x % (p ^ k)) hmod_m'
      rwa [Nat.mod_mod_of_dvd _ hpk_qk, Nat.mod_mod_of_dvd _ hpk_qk] at h
    have h0 : (a + m') % (p ^ k) = 0 := by
      rw [← hpk_mod, Nat.mod_eq_zero_of_dvd hpk_dvd]
    exact hgood p hp hpd m' hm' (Nat.dvd_of_mod_eq_zero h0)
  obtain ⟨hda_dvd, hfa⟩ := tildeChi_good_factor hk χ₀ tildeχ htilde_cop hgood hm
  obtain ⟨_, hfn⟩ := tildeChi_good_factor hk χ₀ tildeχ htilde_cop hgood_n hm
  have hd_eq : Nat.gcd (n + m) (q₀ ^ k) = Nat.gcd (a + m) (q₀ ^ k) := by
    rw [Nat.gcd_comm (n + m), Nat.gcd_rec, hmod_am, ← Nat.gcd_rec, Nat.gcd_comm]
  set d := Nat.gcd (a + m) (q₀ ^ k)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd_dvd_a : d ∣ a + m := Nat.gcd_dvd_left _ _
  have hd_dvd_n : d ∣ n + m := hd_eq ▸ Nat.gcd_dvd_left _ _
  have hdq_dvd : d * q₀ ∣ q₀ ^ k := by
    have hk_eq : k - 1 + 1 = k := by omega
    calc d * q₀ ∣ q₀ ^ (k - 1) * q₀ := mul_dvd_mul_right hda_dvd q₀
      _ = q₀ ^ k := by rw [← pow_succ, hk_eq]
  have hdiv_mod : ((n + m) / d : ℕ) % q₀ = ((a + m) / d : ℕ) % q₀ := by
    have ha_div := Nat.div_add_mod a (q₀ ^ k)
    have hn_div := Nat.div_add_mod n (q₀ ^ k)
    rw [hmod] at hn_div
    rcases le_total a n with han | hna
    · have hqk_sub : q₀ ^ k ∣ (n + m) - (a + m) := by
        refine ⟨n / (q₀ ^ k) - a / (q₀ ^ k), ?_⟩
        rw [Nat.mul_sub]
        omega
      have hdq_sub : d * q₀ ∣ (n + m) - (a + m) := hdq_dvd.trans hqk_sub
      have hmul_sub : d * ((n + m) / d - (a + m) / d) = (n + m) - (a + m) := by
        rw [Nat.mul_sub, Nat.mul_div_cancel' hd_dvd_n, Nat.mul_div_cancel' hd_dvd_a]
      rw [← hmul_sub] at hdq_sub
      have hq_sub : q₀ ∣ (n + m) / d - (a + m) / d := (Nat.mul_dvd_mul_iff_left hd_pos).mp hdq_sub
      rcases hq_sub with ⟨c, hc⟩
      have hle_div : (a + m) / d ≤ (n + m) / d := Nat.div_le_div_right (by omega)
      have heq_sum : (n + m) / d = (a + m) / d + q₀ * c := by omega
      rw [heq_sum, Nat.add_mul_mod_self_left]
    · have hqk_sub : q₀ ^ k ∣ (a + m) - (n + m) := by
        refine ⟨a / (q₀ ^ k) - n / (q₀ ^ k), ?_⟩
        rw [Nat.mul_sub]
        omega
      have hdq_sub : d * q₀ ∣ (a + m) - (n + m) := hdq_dvd.trans hqk_sub
      have hmul_sub : d * ((a + m) / d - (n + m) / d) = (a + m) - (n + m) := by
        rw [Nat.mul_sub, Nat.mul_div_cancel' hd_dvd_a, Nat.mul_div_cancel' hd_dvd_n]
      rw [← hmul_sub] at hdq_sub
      have hq_sub : q₀ ∣ (a + m) / d - (n + m) / d := (Nat.mul_dvd_mul_iff_left hd_pos).mp hdq_sub
      rcases hq_sub with ⟨c, hc⟩
      have hle_div : (n + m) / d ≤ (a + m) / d := Nat.div_le_div_right (by omega)
      have heq_sum : (a + m) / d = (n + m) / d + q₀ * c := by omega
      rw [heq_sum, Nat.add_mul_mod_self_left]
  have hzmod : (((n + m) / d : ℕ) : ZMod q₀) = (((a + m) / d : ℕ) : ZMod q₀) :=
    (ZMod.natCast_eq_natCast_iff _ _ q₀).mpr hdiv_mod
  rw [hfn, hfa]
  simp only [hd_eq] at hfn ⊢
  rw [hzmod]

private lemma binom_w_bounds_Y {R Y N₀ H : ℕ} (hY100 : 100 ≤ Y) (hN0_lo : 1 ≤ N₀)
    {n : ℕ} (hn : n ∈ Icc N₀ (Y - 2 * H)) :
    let σ : ℝ := 1 / Real.log (Y : ℝ)
    let w : ℕ → ℝ := fun n => binomWeight R ((n : ℝ) ^ (-σ)) * (1 / (n : ℝ))
    0 ≤ w n ∧ w n ≤ 1 / (n : ℝ) := by
  intro σ w
  rw [mem_Icc] at hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hx0 : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
  have hx1 : (n : ℝ) ^ (-σ) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans_eq (Real.rpow_zero _)
  have hbw := binomWeight_bounds R hx0 hx1
  refine ⟨mul_nonneg hbw.1 (by positivity), ?_⟩
  exact (mul_le_mul_of_nonneg_right hbw.2 (by positivity : 0 ≤ 1 / (n : ℝ))).trans_eq (one_mul _)

private lemma binom_w_sum_class {q₀ k R Y N₀ H : ℕ} [NeZero q₀] (hY100 : 100 ≤ Y)
    (hqk_lt_N0 : q₀ ^ k < N₀) (a : ℕ) :
    let σ : ℝ := 1 / Real.log (Y : ℝ)
    let w : ℕ → ℝ := fun n => binomWeight R ((n : ℝ) ^ (-σ)) * (1 / (n : ℝ))
    ∑ n ∈ Icc N₀ (Y - 2 * H), (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n else 0) ≤
      (6 / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) := by
  intro σ w
  have hN01 : 1 ≤ N₀ := by omega
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hpw : ∀ n ∈ Icc N₀ (Y - 2 * H),
      (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n else 0) ≤
        3 * (if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then (n : ℝ) ^ (-(1 + σ)) else 0) := by
    intro n hn
    have hn_mem := mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_leY : (n : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : n ≤ Y)
    have hn_σ_le : (n : ℝ) ^ σ ≤ 3 := by
      calc (n : ℝ) ^ σ ≤ (Y : ℝ) ^ σ := Real.rpow_le_rpow hn_pos.le hn_leY hσ_pos.le
        _ = Real.exp (Real.log (Y : ℝ) * σ) := Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < Y)) σ
        _ = Real.exp 1 := by congr 1; dsimp [σ]; field_simp [hlogY_pos.ne']
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hinv_le : 1 / (n : ℝ) ≤ 3 * (n : ℝ) ^ (-(1 + σ)) := by
      have h1 : (n : ℝ) ^ (-(1 + σ)) = (1 / (n : ℝ)) * ((n : ℝ) ^ σ)⁻¹ := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; ring_nf
      rw [h1]
      have hpos_r : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos hn_pos σ
      have h3 : (1 : ℝ) ≤ 3 * ((n : ℝ) ^ σ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos_r]; linarith
      calc 1 / (n : ℝ) = (1 / (n : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (1 / (n : ℝ)) * (3 * ((n : ℝ) ^ σ)⁻¹) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 3 * ((1 / (n : ℝ)) * ((n : ℝ) ^ σ)⁻¹) := by ring
    by_cases hmod : n % (q₀ ^ k) = a % (q₀ ^ k)
    · rw [if_pos hmod, if_pos ⟨hn_mem.1, hmod⟩]
      exact (binom_w_bounds_Y (R := R) (H := H) hY100 hN01 hn).2.trans hinv_le
    · rw [if_neg hmod, if_neg (fun hc => hmod hc.2), mul_zero]
  have hgb := good_class_weight_bound (q₀ := q₀) (k := k) hY100 hqk_lt_N0 a
  calc ∑ n ∈ Icc N₀ (Y - 2 * H), (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n else 0)
      ≤ ∑ n ∈ Icc N₀ (Y - 2 * H), 3 * (if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then (n : ℝ) ^ (-(1 + σ)) else 0) :=
        sum_le_sum hpw
    _ = 3 * ∑ n ∈ Icc N₀ (Y - 2 * H), (if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then (n : ℝ) ^ (-(1 + σ)) else 0) :=
        (mul_sum _ _ _).symm
    _ ≤ 3 * ∑' n : ℕ, (if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then (n : ℝ) ^ (-(1 + σ)) else 0) := by
        gcongr; exact hgb.1.sum_le_tsum _ (fun _ _ => by split_ifs <;> positivity)
    _ ≤ 3 * ((2 / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ)) := by gcongr; exact hgb.2
    _ = (6 / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) := by ring


private lemma finset_summable_sum {α : Type*} (S : Finset α) (f : α → ℕ → ℂ)
    (hf : ∀ s ∈ S, Summable (f s)) : Summable (fun n => ∑ s ∈ S, f s n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [summable_zero]
  | @insert a S' ha ih =>
    simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self _ _)).add
      (ih (fun s hs => hf s (Finset.mem_insert_of_mem hs)))

private lemma binom_w_exp_mul {R Y : ℕ} (_hY100 : 100 ≤ Y) {n : ℕ} (hn1 : 1 ≤ n) :
    let σ : ℝ := 1 / Real.log (Y : ℝ)
    let w : ℕ → ℝ := fun n => binomWeight R ((n : ℝ) ^ (-σ)) * (1 / (n : ℝ))
    ((w n : ℝ) : ℂ) = ∑ s ∈ Icc (9 * R) (10 * R), (binomCoeff R s : ℂ) * Complex.ofReal ((n : ℝ) ^ (-(1 + (s : ℝ) * σ))) := by
  intro σ w
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hreal : w n = ∑ s ∈ Icc (9 * R) (10 * R), binomCoeff R s * (n : ℝ) ^ (-(1 + (s : ℝ) * σ)) := by
    dsimp [w]
    rw [binomWeight_eq_sum_binomCoeff, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_assoc]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
    congr 1; ring
  rw [hreal, Complex.ofReal_sum]
  refine sum_congr rfl fun s _ => by rw [Complex.ofReal_mul]

private lemma good_class_Q01_le {q₀ k H R Y N₀ a H' : ℕ} [NeZero q₀]
    (χ₀ : DirichletCharacter ℂ q₀) (hk : 2 ≤ k) (hY100 : 100 ≤ Y) (hqk_lt_N0 : q₀ ^ k < N₀)
    (hH'_le : H' ≤ 2 * H) (ha_good : isGoodRes q₀ k H a)
    {g tildeχ h : ℕ →*₀ ℂ} {t : ℝ}
    (htilde_norm : ∀ n, 1 ≤ n → ‖tildeχ n‖ = 1)
    (htilde_cop : ∀ p, p.Prime → ¬ p ∣ q₀ → tildeχ p = χ₀ (p : ZMod q₀))
    (hh_norm : ∀ n, 1 ≤ n → ‖h n‖ = 1)
    (hg_fac : ∀ n, 1 ≤ n → g n = tildeχ n * Complex.exp (Complex.I * t * Real.log (n : ℝ)) * h n) :
    let σ : ℝ := 1 / Real.log (Y : ℝ)
    let w : ℕ → ℝ := fun n => binomWeight R ((n : ℝ) ^ (-σ)) * (1 / (n : ℝ))
    let Q0 : ℂ := ∑ n ∈ Icc N₀ (Y - 2 * H),
      if n % (q₀ ^ k) = a % (q₀ ^ k) then
        ((w n : ℝ) : ℂ) * ((∑ m ∈ Icc 1 H', g (n + m)) * Complex.exp (-Complex.I * t * Real.log (n : ℝ)))
      else 0
    let Q1 : ℂ := ∑ n ∈ Icc N₀ (Y - 2 * H),
      if n % (q₀ ^ k) = a % (q₀ ^ k) then
        ((w n : ℝ) : ℂ) * (∑ m ∈ Icc 1 H', tildeχ (a + m) * h (n + m))
      else 0
    ‖Q0 - Q1‖ ≤ (24 * |t| * (H : ℝ) ^ 2 / (N₀ : ℝ)) / ((q₀ ^ k : ℕ) : ℝ) * Real.log (Y : ℝ) := by
  intro σ w Q0 Q1
  have hN01 : 1 ≤ N₀ := by omega
  have hsub : Q0 - Q1 = ∑ n ∈ Icc N₀ (Y - 2 * H),
      if n % (q₀ ^ k) = a % (q₀ ^ k) then
        ((w n : ℝ) : ℂ) * ∑ m ∈ Icc 1 H',
          tildeχ (a + m) * (Complex.exp (Complex.I * (t * (Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ)) : ℝ)) - 1) * h (n + m)
      else 0 := by
    dsimp [Q0, Q1]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    by_cases hmod : n % (q₀ ^ k) = a % (q₀ ^ k)
    · rw [if_pos hmod, if_pos hmod, if_pos hmod, ← mul_sub]
      congr 1
      rw [sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun m hm => ?_
      have hm2H : m ∈ Icc 1 (2 * H) := mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans hH'_le⟩
      have hn1 : 1 ≤ n := by have := (mem_Icc.mp hn).1; omega
      have hnm1 : 1 ≤ n + m := by omega
      rw [hg_fac (n + m) hnm1, tildeChi_shift_eq_of_mod_eq hk χ₀ tildeχ htilde_cop ha_good hm2H hmod]
      have hexp_mul : Complex.exp (Complex.I * ↑t * ↑(Real.log ↑(n + m))) *
          Complex.exp (-Complex.I * ↑t * ↑(Real.log ↑n)) =
          Complex.exp (Complex.I * ((t * (Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ)) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc tildeχ (a + m) * Complex.exp (Complex.I * ↑t * ↑(Real.log ↑(n + m))) * h (n + m) *
            Complex.exp (-Complex.I * ↑t * ↑(Real.log ↑n)) - tildeχ (a + m) * h (n + m)
          = tildeχ (a + m) * (Complex.exp (Complex.I * ↑t * ↑(Real.log ↑(n + m))) *
              Complex.exp (-Complex.I * ↑t * ↑(Real.log ↑n)) - 1) * h (n + m) := by ring
        _ = tildeχ (a + m) * (Complex.exp (Complex.I * ((t * (Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ)) : ℝ) : ℂ)) - 1) * h (n + m) := by
            rw [hexp_mul]
    · simp [hmod]
  rw [hsub]
  have hterm : ∀ n ∈ Icc N₀ (Y - 2 * H),
      ‖if n % (q₀ ^ k) = a % (q₀ ^ k) then
        ((w n : ℝ) : ℂ) * ∑ m ∈ Icc 1 H',
          tildeχ (a + m) * (Complex.exp (Complex.I * (t * (Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ)) : ℝ)) - 1) * h (n + m)
      else 0‖ ≤
      (4 * |t| * (H : ℝ) ^ 2 / (N₀ : ℝ)) * (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n else 0) := by
    intro n hn
    by_cases hmod : n % (q₀ ^ k) = a % (q₀ ^ k)
    · have hwn0 : 0 ≤ w n := (binom_w_bounds_Y hY100 hN01 hn).1
      rw [if_pos hmod, if_pos hmod, norm_mul, Complex.norm_real, Real.norm_of_nonneg hwn0]
      have hn_ge_N0 : N₀ ≤ n := (mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
      have hm_bd : ∀ m ∈ Icc 1 H',
          ‖tildeχ (a + m) * (Complex.exp (Complex.I * (t * (Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ)) : ℝ)) - 1) * h (n + m)‖ ≤
            |t| * (2 * (H : ℝ)) / (N₀ : ℝ) := by
        intro m hm
        have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
        have hm_le : (m : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast (mem_Icc.mp hm).2.trans hH'_le
        rw [norm_mul, norm_mul, htilde_norm (a + m) (by omega), hh_norm (n + m) (by omega), one_mul, mul_one]
        have hlog_sub : 0 ≤ Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) ∧
            Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
          have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by positivity
          rw [← Real.log_div hnm_pos.ne' hn_pos.ne']
          constructor
          · exact Real.log_nonneg ((one_le_div hn_pos).mpr (by exact_mod_cast (by omega : n ≤ n + m)))
          · have hl := Real.log_le_sub_one_of_pos (div_pos hnm_pos hn_pos)
            have hsub1 : ((n + m : ℕ) : ℝ) / (n : ℝ) - 1 = (m : ℝ) / (n : ℝ) := by
              push_cast; field_simp [hn_pos.ne']; ring
            linarith
        have harg_le : |t * (Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ))| ≤ |t| * (2 * (H : ℝ)) / (N₀ : ℝ) := by
          rw [abs_mul, abs_of_nonneg hlog_sub.1]
          calc |t| * (Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ))
              ≤ |t| * ((m : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hlog_sub.2 (abs_nonneg t)
            _ ≤ |t| * (2 * (H : ℝ) / (N₀ : ℝ)) := by gcongr
            _ = |t| * (2 * (H : ℝ)) / (N₀ : ℝ) := by ring
        exact (norm_exp_I_mul_sub_one_le _).trans harg_le
      have hsum_bd : ‖∑ m ∈ Icc 1 H',
          tildeχ (a + m) * (Complex.exp (Complex.I * (t * (Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ)) : ℝ)) - 1) * h (n + m)‖ ≤
          4 * |t| * (H : ℝ) ^ 2 / (N₀ : ℝ) := by
        calc ‖∑ m ∈ Icc 1 H', _‖
            ≤ ∑ m ∈ Icc 1 H', ‖tildeχ (a + m) * (Complex.exp (Complex.I * (t * (Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ)) : ℝ)) - 1) * h (n + m)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _m ∈ Icc 1 H', (|t| * (2 * (H : ℝ)) / (N₀ : ℝ)) := sum_le_sum hm_bd
          _ = (H' : ℝ) * (|t| * (2 * (H : ℝ)) / (N₀ : ℝ)) := by
              rw [sum_const, Nat.card_Icc, show H' + 1 - 1 = H' by omega, nsmul_eq_mul]
          _ ≤ (2 * (H : ℝ)) * (|t| * (2 * (H : ℝ)) / (N₀ : ℝ)) := by
              gcongr; exact_mod_cast hH'_le
          _ = 4 * |t| * (H : ℝ) ^ 2 / (N₀ : ℝ) := by ring
      calc w n * ‖∑ m ∈ Icc 1 H', _‖
          ≤ w n * (4 * |t| * (H : ℝ) ^ 2 / (N₀ : ℝ)) := mul_le_mul_of_nonneg_left hsum_bd hwn0
        _ = (4 * |t| * (H : ℝ) ^ 2 / (N₀ : ℝ)) * w n := by ring
    · simp [hmod]
  calc ‖∑ n ∈ Icc N₀ (Y - 2 * H), _‖
      ≤ ∑ n ∈ Icc N₀ (Y - 2 * H), ‖if n % (q₀ ^ k) = a % (q₀ ^ k) then _ else 0‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc N₀ (Y - 2 * H), (4 * |t| * (H : ℝ) ^ 2 / (N₀ : ℝ)) * (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n else 0) :=
        sum_le_sum hterm
    _ = (4 * |t| * (H : ℝ) ^ 2 / (N₀ : ℝ)) * ∑ n ∈ Icc N₀ (Y - 2 * H), (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n else 0) :=
        (mul_sum _ _ _).symm
    _ ≤ (4 * |t| * (H : ℝ) ^ 2 / (N₀ : ℝ)) * ((6 / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ)) := by
        gcongr; exact binom_w_sum_class hY100 hqk_lt_N0 a
    _ = (24 * |t| * (H : ℝ) ^ 2 / (N₀ : ℝ)) / ((q₀ ^ k : ℕ) : ℝ) * Real.log (Y : ℝ) := by ring

private lemma good_class_Q12_le {q₀ k H R Y N₀ a H' : ℕ} [NeZero q₀]
    (hH : 4 ≤ H) (hR : 1 ≤ R) (hY100 : 100 ≤ Y)
    (hN0_lo : q₀ ^ k + 2 * H + 2 ≤ N₀) (hN0_hi : N₀ + 2 * H ≤ Y) (hH'_le : H' ≤ 2 * H)
    {tildeχ h : ℕ →*₀ ℂ}
    (htilde_norm : ∀ n, 1 ≤ n → ‖tildeχ n‖ = 1)
    (hh_norm : ∀ n, 1 ≤ n → ‖h n‖ = 1) :
    let σ : ℝ := 1 / Real.log (Y : ℝ)
    let w : ℕ → ℝ := fun n => binomWeight R ((n : ℝ) ^ (-σ)) * (1 / (n : ℝ))
    let Q1 : ℂ := ∑ n ∈ Icc N₀ (Y - 2 * H),
      if n % (q₀ ^ k) = a % (q₀ ^ k) then
        ((w n : ℝ) : ℂ) * (∑ m ∈ Icc 1 H', tildeχ (a + m) * h (n + m))
      else 0
    let Q2 : ℂ := ∑ m ∈ Icc 1 H', tildeχ (a + m) * ∑' n : ℕ,
      if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then ((w n : ℝ) : ℂ) * h (n + m) else 0
    ‖Q1 - Q2‖ ≤ (16 * (H : ℝ) * (1 / 16 : ℝ) ^ R / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) +
      2 * (H : ℝ) := by
  intro σ w Q1 Q2
  have hlogY_gt1 : 1 < Real.log (Y : ℝ) := by
    have h1 : Real.exp 1 < (Y : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (100 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY100
      linarith
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < Y))).mpr h1
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hqk_lt_N0 : q₀ ^ k < N₀ := by omega
  have hQ1_swap : Q1 = ∑ m ∈ Icc 1 H', tildeχ (a + m) *
      ∑ n ∈ Icc N₀ (Y - 2 * H), if n % (q₀ ^ k) = a % (q₀ ^ k) then ((w n : ℝ) : ℂ) * h (n + m) else 0 := by
    dsimp [Q1]
    have h1 : ∀ n ∈ Icc N₀ (Y - 2 * H),
        (if n % (q₀ ^ k) = a % (q₀ ^ k) then ((w n : ℝ) : ℂ) * ∑ m ∈ Icc 1 H', tildeχ (a + m) * h (n + m) else 0) =
        ∑ m ∈ Icc 1 H', if n % (q₀ ^ k) = a % (q₀ ^ k) then tildeχ (a + m) * (((w n : ℝ) : ℂ) * h (n + m)) else 0 := by
      intro n _
      by_cases hmod : n % (q₀ ^ k) = a % (q₀ ^ k)
      · rw [if_pos hmod, mul_sum]
        refine sum_congr rfl fun m _ => by rw [if_pos hmod]; ring
      · simp [hmod]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => by split_ifs <;> ring
  have hsm_s : ∀ s ∈ Icc (9 * R) (10 * R), ∀ m ∈ Icc 1 H',
      Summable (fun n : ℕ => if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
        h (n + m) * Complex.ofReal ((n : ℝ) ^ (-(1 + (s : ℝ) * σ))) else 0) := by
    intro s hs m _
    have hs1 : 1 < 1 + (s : ℝ) * σ := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp hs).1; omega : 0 < s)
      linarith [mul_pos hs_pos hσ_pos]
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + (s : ℝ) * σ))) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs1)
    refine Summable.of_norm_bounded h1 fun n => ?_
    split_ifs with hc
    · rw [norm_mul, hh_norm (n + m) (by omega), one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsm_w : ∀ m ∈ Icc 1 H',
      Summable (fun n : ℕ => if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
        ((w n : ℝ) : ℂ) * h (n + m) else 0) := by
    intro m hm
    have hsum_fin : Summable (fun n : ℕ => ∑ s ∈ Icc (9 * R) (10 * R),
        if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
          (binomCoeff R s : ℂ) * (h (n + m) * Complex.ofReal ((n : ℝ) ^ (-(1 + (s : ℝ) * σ))))
        else 0) := by
      refine finset_summable_sum _ (fun s n => if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
          (binomCoeff R s : ℂ) * (h (n + m) * Complex.ofReal ((n : ℝ) ^ (-(1 + (s : ℝ) * σ)))) else 0) fun s hs => ?_
      refine ((hsm_s s hs m hm).mul_left (binomCoeff R s : ℂ)).congr fun n => ?_
      by_cases hc : N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) <;> simp [hc]
    refine hsum_fin.congr fun n => ?_
    by_cases hc : N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k)
    · have hn1 : 1 ≤ n := by omega
      simp only [hc]
      dsimp [w]
      rw [binom_w_exp_mul (R := R) hY100 hn1, sum_mul]
      refine sum_congr rfl fun s _ => ?_
      dsimp [σ]; simp only [one_div]; ring
    · simp [hc]
  have hm_err : ∀ m ∈ Icc 1 H',
      ‖(∑ n ∈ Icc N₀ (Y - 2 * H), if n % (q₀ ^ k) = a % (q₀ ^ k) then ((w n : ℝ) : ℂ) * h (n + m) else 0) -
        (∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then ((w n : ℝ) : ℂ) * h (n + m) else 0)‖ ≤
        1 + (8 * (1 / 16 : ℝ) ^ R / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) := by
    intro m hm
    let F : ℕ → ℂ := fun n => if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then ((w n : ℝ) : ℂ) * h (n + m) else 0
    have hF_sum : Summable F := hsm_w m hm
    have hsplit := hF_sum.sum_add_tsum_nat_add (Y - 2 * H + 1)
    have hfin_eq : ∑ n ∈ Finset.range (Y - 2 * H + 1), F n =
        ∑ n ∈ Icc N₀ (Y - 2 * H), if n % (q₀ ^ k) = a % (q₀ ^ k) then ((w n : ℝ) : ℂ) * h (n + m) else 0 := by
      have hsub : Icc N₀ (Y - 2 * H) ⊆ Finset.range (Y - 2 * H + 1) := by
        intro n hn; rw [mem_Icc] at hn; exact mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub (fun n hn hnot => by
        dsimp [F]; rw [mem_range] at hn; rw [mem_Icc] at hnot
        rw [if_neg (fun hc => hnot ⟨hc.1, by omega⟩)])]
      refine sum_congr rfl fun n hn => by
        dsimp [F]; have := (mem_Icc.mp hn).1
        by_cases hmod : n % (q₀ ^ k) = a % (q₀ ^ k)
        · rw [if_pos ⟨this, hmod⟩, if_pos hmod]
        · rw [if_neg (fun hc => hmod hc.2), if_neg hmod]
    rw [← hfin_eq, ← hsplit, sub_add_cancel_left, norm_neg]
    have hF_shift : Summable (fun r : ℕ => F (r + (Y - 2 * H + 1))) :=
      hF_sum.comp_injective (fun _ _ h => Nat.add_right_cancel h)
    have hsplit2 := hF_shift.sum_add_tsum_nat_add (2 * H)
    rw [← hsplit2]
    have hmid_le : ‖∑ r ∈ Finset.range (2 * H), F (r + (Y - 2 * H + 1))‖ ≤ 1 := by
      have hterm : ∀ r ∈ Finset.range (2 * H), ‖F (r + (Y - 2 * H + 1))‖ ≤ 1 / ((2 * H : ℕ) : ℝ) := by
        intro r hr
        have hr_lt : r < 2 * H := mem_range.mp hr
        set n := r + (Y - 2 * H + 1)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hn_ge2H : 2 * H ≤ n := by omega
        dsimp [F]
        split_ifs with hc
        · rw [norm_mul, hh_norm (n + m) (by omega), mul_one, Complex.norm_real]
          have hx0 : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
          have hx1 : (n : ℝ) ^ (-σ) ≤ 1 :=
            (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans_eq (Real.rpow_zero _)
          have hbw := binomWeight_bounds R hx0 hx1
          have hwn0 : 0 ≤ w n := mul_nonneg hbw.1 (by positivity)
          rw [Real.norm_of_nonneg hwn0]
          calc w n ≤ 1 * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right hbw.2 (by positivity)
            _ = 1 / (n : ℝ) := one_mul _
            _ ≤ 1 / ((2 * H : ℕ) : ℝ) :=
                one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < 2 * H)) (by exact_mod_cast hn_ge2H)
        · rw [norm_zero]; positivity
      calc ‖∑ r ∈ Finset.range (2 * H), F (r + (Y - 2 * H + 1))‖
          ≤ ∑ r ∈ Finset.range (2 * H), ‖F (r + (Y - 2 * H + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.range (2 * H), (1 / ((2 * H : ℕ) : ℝ)) := sum_le_sum hterm
        _ = 1 := by
            rw [sum_const, Finset.card_range, nsmul_eq_mul]
            have hne : ((2 * H : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * H ≠ 0)
            field_simp [hne]
    have hgb := good_class_weight_bound (q₀ := q₀) (k := k) hY100 hqk_lt_N0 a
    let G : ℕ → ℝ := fun n => if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then (n : ℝ) ^ (-(1 + σ)) else 0
    have htail_le : ‖∑' r : ℕ, F (r + (2 * H) + (Y - 2 * H + 1))‖ ≤
        (8 * (1 / 16 : ℝ) ^ R / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) := by
      have hF_shift2 : Summable (fun r : ℕ => F (r + (2 * H) + (Y - 2 * H + 1))) :=
        hF_shift.comp_injective (fun _ _ h => Nat.add_right_cancel h)
      have hG_shift2 : Summable (fun r : ℕ => 4 * (1 / 16 : ℝ) ^ R * G (r + (2 * H) + (Y - 2 * H + 1))) :=
        (hgb.1.comp_injective (fun r₁ r₂ (h : r₁ + (2 * H) + (Y - 2 * H + 1) = r₂ + (2 * H) + (Y - 2 * H + 1)) => by omega)).mul_left _
      have hpw_tail : ∀ r : ℕ,
          ‖F (r + (2 * H) + (Y - 2 * H + 1))‖ ≤
            4 * (1 / 16 : ℝ) ^ R * G (r + (2 * H) + (Y - 2 * H + 1)) := by
        intro r
        set n := r + (2 * H) + (Y - 2 * H + 1)
        have hn_gt_Y : Y < n := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        dsimp [F, G]
        split_ifs with hc
        · rw [norm_mul, hh_norm (n + m) (by omega), mul_one, Complex.norm_real]
          have hx0 : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg hn_pos.le _
          have hx_le25 : (n : ℝ) ^ (-σ) ≤ 2 / 5 := by
            have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
            have h1 : (n : ℝ) ^ (-σ) ≤ (Y : ℝ) ^ (-σ) :=
              Real.rpow_le_rpow_of_nonpos hY_pos (by exact_mod_cast hn_gt_Y.le) (by linarith)
            have hY_eq : (Y : ℝ) ^ (-σ) = Real.exp (-1) := by
              rw [Real.rpow_def_of_pos hY_pos]; congr 1; dsimp [σ]; field_simp [hlogY_pos.ne']
            have hexp_inv : Real.exp (-1) ≤ 2 / 5 := by
              rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]
              linarith [Real.exp_one_gt_d9]
            exact h1.trans (hY_eq ▸ hexp_inv)
          have hx1 : (n : ℝ) ^ (-σ) ≤ 1 := by linarith
          have hbw := binomWeight_bounds R hx0 hx1
          have hbt := binomWeight_tail_le hR hx0 hx_le25
          have hwn0 : 0 ≤ w n := mul_nonneg hbw.1 (by positivity)
          rw [Real.norm_of_nonneg hwn0]
          have hsplit_n : (n : ℝ) ^ (-σ) * (1 / (n : ℝ)) = (n : ℝ) ^ (-(1 + σ)) := by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; ring_nf
          calc w n = binomWeight R ((n : ℝ) ^ (-σ)) * (1 / (n : ℝ)) := rfl
            _ ≤ (4 * (1 / 16 : ℝ) ^ R * (n : ℝ) ^ (-σ)) * (1 / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hbt (by positivity)
            _ = 4 * (1 / 16 : ℝ) ^ R * ((n : ℝ) ^ (-σ) * (1 / (n : ℝ))) := by ring
            _ = 4 * (1 / 16 : ℝ) ^ R * (n : ℝ) ^ (-(1 + σ)) := by rw [hsplit_n]
        · rw [norm_zero]; positivity
      have hG_tail : (∑' r : ℕ, G (r + (2 * H) + (Y - 2 * H + 1))) ≤ ∑' n : ℕ, G n := by
        have hidx : ∀ r : ℕ, r + (2 * H) + (Y - 2 * H + 1) = r + (Y + 1) := fun r => by omega
        simp_rw [hidx]
        have hs_all := hgb.1.sum_add_tsum_nat_add (Y + 1)
        have hsum_nn : 0 ≤ ∑ n ∈ Finset.range (Y + 1), G n := sum_nonneg fun _ _ => by dsimp [G]; split_ifs <;> positivity
        linarith
      calc ‖∑' r : ℕ, F (r + (2 * H) + (Y - 2 * H + 1))‖
          ≤ ∑' r : ℕ, ‖F (r + (2 * H) + (Y - 2 * H + 1))‖ := norm_tsum_le_tsum_norm hF_shift2.norm
        _ ≤ ∑' r : ℕ, 4 * (1 / 16 : ℝ) ^ R * G (r + (2 * H) + (Y - 2 * H + 1)) :=
            Summable.tsum_le_tsum hpw_tail hF_shift2.norm hG_shift2
        _ = 4 * (1 / 16 : ℝ) ^ R * ∑' r : ℕ, G (r + (2 * H) + (Y - 2 * H + 1)) := tsum_mul_left
        _ ≤ 4 * (1 / 16 : ℝ) ^ R * ∑' n : ℕ, G n :=
            mul_le_mul_of_nonneg_left hG_tail (by positivity)
        _ ≤ 4 * (1 / 16 : ℝ) ^ R * ((2 / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ)) :=
            mul_le_mul_of_nonneg_left hgb.2 (by positivity)
        _ = (8 * (1 / 16 : ℝ) ^ R / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) := by ring
    calc ‖(∑ r ∈ Finset.range (2 * H), F (r + (Y - 2 * H + 1))) +
          ∑' r : ℕ, F (r + (2 * H) + (Y - 2 * H + 1))‖
        ≤ ‖∑ r ∈ Finset.range (2 * H), F (r + (Y - 2 * H + 1))‖ +
            ‖∑' r : ℕ, F (r + (2 * H) + (Y - 2 * H + 1))‖ := norm_add_le _ _
      _ ≤ 1 + (8 * (1 / 16 : ℝ) ^ R / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) := add_le_add hmid_le htail_le
  rw [hQ1_swap]
  dsimp [Q2]
  rw [← sum_sub_distrib]
  calc ‖∑ m ∈ Icc 1 H', _‖
      ≤ ∑ m ∈ Icc 1 H', ‖tildeχ (a + m) * _ - tildeχ (a + m) * _‖ := norm_sum_le _ _
    _ = ∑ m ∈ Icc 1 H', ‖_ - _‖ := by
        refine sum_congr rfl fun m hm => ?_
        rw [← mul_sub, norm_mul, htilde_norm (a + m) (by have := (mem_Icc.mp hm).1; omega), one_mul]
    _ ≤ ∑ _m ∈ Icc 1 H', (1 + (8 * (1 / 16 : ℝ) ^ R / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ)) :=
        sum_le_sum hm_err
    _ = (H' : ℝ) * (1 + (8 * (1 / 16 : ℝ) ^ R / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ)) := by
        rw [sum_const, Nat.card_Icc, show H' + 1 - 1 = H' by omega, nsmul_eq_mul]
    _ ≤ (2 * (H : ℝ)) * (1 + (8 * (1 / 16 : ℝ) ^ R / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ)) := by
        gcongr; exact_mod_cast hH'_le
    _ = (16 * (H : ℝ) * (1 / 16 : ℝ) ^ R / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) + 2 * (H : ℝ) := by ring

private lemma good_class_Q23_le {q₀ k H R Y N₀ a H' : ℕ} [NeZero q₀]
    (hk : 2 ≤ k) (hH : 4 ≤ H) (hR : 1 ≤ R) (hY100 : 100 ≤ Y)
    (hN0_lo : 1 ≤ N₀) (hXr100 : (100 : ℝ) ≤ (Y : ℝ) ^ (1 / ((10 * R : ℕ) : ℝ)))
    (ha_good : isGoodRes q₀ k H a) (hH'_le : H' ≤ 2 * H)
    {Q : ℝ} (hQ : 1 ≤ Q) (hq0Q : (q₀ : ℝ) ≤ Q)
    {tildeχ h : ℕ →*₀ ℂ}
    (htilde_norm : ∀ n, 1 ≤ n → ‖tildeχ n‖ = 1)
    (hh_norm : ∀ n, 1 ≤ n → ‖h n‖ = 1)
    (hh_q0 : ∀ p, p.Prime → p ∣ q₀ → h p = 1)
    (hh_dist : ∀ X : ℕ, ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) ≤ 2 * Q) :
    let σ : ℝ := 1 / Real.log (Y : ℝ)
    let w : ℕ → ℝ := fun n => binomWeight R ((n : ℝ) ^ (-σ)) * (1 / (n : ℝ))
    let L₀ : ℝ → ℂ := fun s => ∑' n : ℕ, if n = 0 then (0 : ℂ) else
      if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-s)) else 0
    let c₁ : ℂ := ∑ s ∈ Icc (9 * R) (10 * R), (binomCoeff R s : ℂ) * L₀ (1 + (s : ℝ) * σ)
    let Q2 : ℂ := ∑ m ∈ Icc 1 H', tildeχ (a + m) * ∑' n : ℕ,
      if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then ((w n : ℝ) : ℂ) * h (n + m) else 0
    let Q3 : ℂ := (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * c₁ * (∑ m ∈ Icc 1 H', tildeχ (a + m))
    ‖Q2 - Q3‖ ≤ 2 * (H : ℝ) * (∑ s ∈ Icc (9 * R) (10 * R), |binomCoeff R s|) *
      (8 * (H : ℝ) + (1 + (1 / ((q₀ ^ k : ℕ) : ℝ)) * (Real.log ((N₀ + 2 * H : ℕ) : ℝ) + 1)) +
        ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) +
        2 * Real.log ((q₀ ^ k : ℕ) : ℝ) + 96) := by
  intro σ w L₀ c₁ Q2 Q3
  have hlogY_gt1 : 1 < Real.log (Y : ℝ) := by
    have h1 : Real.exp 1 < (Y : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (100 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY100
      linarith
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < Y))).mpr h1
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  set C_coeff : ℝ := ∑ s ∈ Icc (9 * R) (10 * R), |binomCoeff R s|
  set E_ap : ℝ := 8 * (H : ℝ) + (1 + (1 / ((q₀ ^ k : ℕ) : ℝ)) * (Real.log ((N₀ + 2 * H : ℕ) : ℝ) + 1)) +
    ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) +
    2 * Real.log ((q₀ ^ k : ℕ) : ℝ) + 96
  have hsm_s : ∀ s ∈ Icc (9 * R) (10 * R), ∀ m ∈ Icc 1 H',
      Summable (fun n : ℕ => if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
        h (n + m) * Complex.ofReal ((n : ℝ) ^ (-(1 + (s : ℝ) * σ))) else 0) := by
    intro s hs m _
    have hs1 : 1 < 1 + (s : ℝ) * σ := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp hs).1; omega : 0 < s)
      linarith [mul_pos hs_pos hσ_pos]
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + (s : ℝ) * σ))) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs1)
    refine Summable.of_norm_bounded h1 fun n => ?_
    split_ifs with hc
    · rw [norm_mul, hh_norm (n + m) (by omega), one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hm_err2 : ∀ m ∈ Icc 1 H',
      ‖(∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then ((w n : ℝ) : ℂ) * h (n + m) else 0) -
        (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * c₁‖ ≤ C_coeff * E_ap := by
    intro m hm
    have hm2H : m ∈ Icc 1 (2 * H) := mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans hH'_le⟩
    have hsum_s : (∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then ((w n : ℝ) : ℂ) * h (n + m) else 0) =
        ∑ s ∈ Icc (9 * R) (10 * R), (binomCoeff R s : ℂ) *
          ∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
            h (n + m) * Complex.ofReal ((n : ℝ) ^ (-(1 + (s : ℝ) * σ))) else 0 := by
      have hsm_sw : ∀ s ∈ Icc (9 * R) (10 * R), Summable (fun n : ℕ =>
          if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
            (binomCoeff R s : ℂ) * (h (n + m) * Complex.ofReal ((n : ℝ) ^ (-(1 + (s : ℝ) * σ)))) else 0) := by
        intro s hs
        refine ((hsm_s s hs m hm).mul_left (binomCoeff R s : ℂ)).congr fun n => ?_
        by_cases hc : N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) <;> simp [hc]
      have hswap := Summable.tsum_finsetSum (s := Icc (9 * R) (10 * R)) hsm_sw
      have hinner : ∀ s ∈ Icc (9 * R) (10 * R),
          (∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
            (binomCoeff R s : ℂ) * (h (n + m) * Complex.ofReal ((n : ℝ) ^ (-(1 + (s : ℝ) * σ)))) else 0) =
          (binomCoeff R s : ℂ) * ∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
            h (n + m) * Complex.ofReal ((n : ℝ) ^ (-(1 + (s : ℝ) * σ))) else 0 := by
        intro s _
        rw [← tsum_mul_left]
        refine tsum_congr fun n => by split_ifs <;> ring
      rw [sum_congr rfl (fun s hs => (hinner s hs).symm), ← hswap]
      refine tsum_congr fun n => ?_
      by_cases hc : N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k)
      · have hn1 : 1 ≤ n := by omega
        simp only [hc]
        dsimp [w]
        rw [binom_w_exp_mul (R := R) hY100 hn1, sum_mul]
        refine sum_congr rfl fun s _ => ?_
        dsimp [σ]; simp only [one_div]; ring
      · simp [hc]
    rw [hsum_s]
    dsimp [c₁]
    rw [mul_sum, ← sum_sub_distrib]
    have hs_bd : ∀ s ∈ Icc (9 * R) (10 * R),
        ‖(binomCoeff R s : ℂ) * (∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
          h (n + m) * Complex.ofReal ((n : ℝ) ^ (-(1 + (s : ℝ) * σ))) else 0) -
        (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * ((binomCoeff R s : ℂ) * L₀ (1 + (s : ℝ) * σ))‖ ≤
          |binomCoeff R s| * E_ap := by
      intro s hs
      have hs_ge : 1 ≤ s := by have := (mem_Icc.mp hs).1; omega
      have hs_le : s ≤ 10 * R := (mem_Icc.mp hs).2
      set Xr : ℝ := (Y : ℝ) ^ (1 / (s : ℝ))
      have hYposR : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
      have hXr_ge100 : (100 : ℝ) ≤ Xr := by
        have h100pow : (100 : ℝ) ^ (s : ℝ) ≤ (100 : ℝ) ^ ((10 * R : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hs_le)
        have hpow_le_Y : (100 : ℝ) ^ ((10 * R : ℕ) : ℝ) ≤ (Y : ℝ) := by
          have hs_pos : (0 : ℝ) < ((10 * R : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 10 * R)
          have h1 := Real.rpow_le_rpow (by norm_num) hXr100 hs_pos.le
          rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hs_pos.ne', Real.rpow_one] at h1
        have hle_Y : (100 : ℝ) ^ (s : ℝ) ≤ (Y : ℝ) := h100pow.trans hpow_le_Y
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_ge
        have h1 := Real.rpow_le_rpow (by positivity) hle_Y (by positivity : 0 ≤ 1 / (s : ℝ))
        rwa [← Real.rpow_mul (by norm_num), mul_one_div_cancel hs_pos.ne', Real.rpow_one] at h1
      have hlog_eq : Real.log Xr = Real.log (Y : ℝ) / (s : ℝ) := by
        dsimp [Xr]; rw [Real.log_rpow hYposR]; ring
      have hs_eq : 1 + 1 / Real.log Xr = 1 + (s : ℝ) * σ := by
        rw [hlog_eq]; dsimp [σ]; field_simp [(by exact_mod_cast (by omega : s ≠ 0) : (s : ℝ) ≠ 0), hlogY_pos.ne']
      have hlog_le_Y : Real.log Xr ≤ Real.log (Y : ℝ) := by
        rw [hlog_eq]; exact div_le_self hlogY_pos.le (by exact_mod_cast hs_ge)
      have hlog_nn : 0 ≤ Real.log Xr := by rw [hlog_eq]; positivity
      have heq_r := equidist_h_good_shift_r (q₀ := q₀) (k := k) (H := H) (a := a) (m := m) (N₀ := N₀)
        (Xr := Xr) hk hH hXr_ge100 hN0_lo ha_good hm2H hQ hq0Q hh_norm hh_q0 hh_dist
      simp only [hs_eq] at heq_r
      have hrpow_le : (Real.log Xr) ^ (1 / 4 : ℝ) ≤ (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hlog_nn hlog_le_Y (by norm_num)
      set Ts : ℂ := ∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then
        h (n + m) * Complex.ofReal ((n : ℝ) ^ (-(1 + (s : ℝ) * σ))) else 0
      have he_sub : (binomCoeff R s : ℂ) * Ts -
          (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * ((binomCoeff R s : ℂ) * L₀ (1 + (s : ℝ) * σ)) =
          (binomCoeff R s : ℂ) * (Ts - (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * L₀ (1 + (s : ℝ) * σ)) := by ring
      rw [he_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left (heq_r.trans ?_) (abs_nonneg _)
      have hexp_nn : 0 ≤ ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hrpow_le hexp_nn
      dsimp [E_ap]; linarith
    calc ‖∑ s ∈ Icc (9 * R) (10 * R), _‖
        ≤ ∑ s ∈ Icc (9 * R) (10 * R), ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ Icc (9 * R) (10 * R), |binomCoeff R s| * E_ap := sum_le_sum hs_bd
      _ = C_coeff * E_ap := (sum_mul _ _ _).symm
  have hQ3_eq : Q3 = ∑ m ∈ Icc 1 H', tildeχ (a + m) * ((1 / ((q₀ ^ k).totient : ℝ) : ℂ) * c₁) := by
    dsimp [Q3]; rw [mul_sum]; refine sum_congr rfl fun m _ => by ring
  rw [hQ3_eq]
  dsimp [Q2]
  rw [← sum_sub_distrib]
  have hC_nn : 0 ≤ C_coeff := sum_nonneg fun _ _ => abs_nonneg _
  have hE_nn : 0 ≤ E_ap := by dsimp [E_ap]; positivity
  calc ‖∑ m ∈ Icc 1 H',
        (tildeχ (a + m) * (∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then ((w n : ℝ) : ℂ) * h (n + m) else 0) -
         tildeχ (a + m) * ((1 / ((q₀ ^ k).totient : ℝ) : ℂ) * c₁))‖
      ≤ ∑ m ∈ Icc 1 H',
          ‖tildeχ (a + m) * (∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then ((w n : ℝ) : ℂ) * h (n + m) else 0) -
           tildeχ (a + m) * ((1 / ((q₀ ^ k).totient : ℝ) : ℂ) * c₁)‖ := norm_sum_le _ _
    _ = ∑ m ∈ Icc 1 H', ‖(∑' n : ℕ, if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then ((w n : ℝ) : ℂ) * h (n + m) else 0) -
          (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * c₁‖ := by
        refine sum_congr rfl fun m hm => ?_
        rw [← mul_sub, norm_mul, htilde_norm (a + m) (by have := (mem_Icc.mp hm).1; omega), one_mul]
    _ ≤ ∑ _m ∈ Icc 1 H', C_coeff * E_ap := sum_le_sum hm_err2
    _ = (H' : ℝ) * (C_coeff * E_ap) := by
        rw [sum_const, Nat.card_Icc, show H' + 1 - 1 = H' by omega, nsmul_eq_mul]
    _ ≤ (2 * (H : ℝ)) * (C_coeff * E_ap) := by
        gcongr; exact_mod_cast hH'_le
    _ = 2 * (H : ℝ) * C_coeff * E_ap := by ring

private lemma good_class_l2_finish
    {q₀ k H Y N₀ : ℕ} [NeZero q₀]
    (hH : 4 ≤ H) (hN0_lo : q₀ ^ k + 2 * H + 2 ≤ N₀) (hN0_hi : N₀ + 2 * H ≤ Y)
    {Q B α : ℝ} (hα_pos : 0 < α) (hα_eq : α = (1 / 20 : ℝ) * Real.exp (-(3 * Q + 47)))
    (hlogY_pos : 0 < Real.log (Y : ℝ))
    {g tildeχ : ℕ →*₀ ℂ}
    (w : ℕ → ℝ)
    (hw_bd : ∀ n ∈ Icc N₀ (Y - 2 * H), 0 ≤ w n ∧ w n ≤ 1 / (n : ℝ))
    (hL2_Y : ∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, g j‖ ^ 2 ≤ 2 * B * Real.log (Y : ℝ))
    (hpoint : ∀ a ∈ goodClasses q₀ k H, ∀ H' ∈ Ioc H (2 * H),
      ‖∑ m ∈ Icc 1 H', tildeχ (a + m)‖ ^ 2 ≤
        (12 * ((q₀ ^ k : ℕ) : ℝ) / (α ^ 2 * Real.log (Y : ℝ))) *
          (∑ n ∈ Icc N₀ (Y - 2 * H),
            (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0)) + 8) :
    (1 / ((q₀ ^ k : ℕ) : ℝ)) * ∑ a ∈ goodClasses q₀ k H,
      (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖∑ m ∈ Icc 1 H', tildeχ (a + m)‖ ^ 2 ≤
      57600 * B * Real.exp (6 * Q + 94) + 10 := by
  have hqk_pos : 0 < q₀ ^ k := pow_pos (NeZero.pos q₀) k
  have hqk_posR : (0 : ℝ) < ((q₀ ^ k : ℕ) : ℝ) := by exact_mod_cast hqk_pos
  have hHposR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hsum_H'_bd : ∀ H' ∈ Ioc H (2 * H),
      ∑ n ∈ Icc N₀ (Y - 2 * H), w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 ≤ 12 * B * Real.log (Y : ℝ) := by
    intro H' hH'
    have hH'_le : H' ≤ 2 * H := (mem_Ioc.mp hH').2
    have hpw : ∀ n ∈ Icc N₀ (Y - 2 * H),
        w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 ≤
          2 * ((1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2) +
          2 * ((1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, g j‖ ^ 2) := by
      intro n hn
      rw [sum_Icc_shift_eq (fun k => g k) n H']
      have hsq_tri : ‖(∑ j ∈ Icc 1 (n + H'), g j) - ∑ j ∈ Icc 1 n, g j‖ ^ 2 ≤
          2 * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2 + 2 * ‖∑ j ∈ Icc 1 n, g j‖ ^ 2 := by
        have h1 : ‖(∑ j ∈ Icc 1 (n + H'), g j) - ∑ j ∈ Icc 1 n, g j‖ ≤
            ‖∑ j ∈ Icc 1 (n + H'), g j‖ + ‖∑ j ∈ Icc 1 n, g j‖ := norm_sub_le _ _
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖∑ j ∈ Icc 1 (n + H'), g j‖ - ‖∑ j ∈ Icc 1 n, g j‖)]
      calc w n * ‖(∑ j ∈ Icc 1 (n + H'), g j) - ∑ j ∈ Icc 1 n, g j‖ ^ 2
          ≤ (1 / (n : ℝ)) * ‖(∑ j ∈ Icc 1 (n + H'), g j) - ∑ j ∈ Icc 1 n, g j‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hw_bd n hn).2 (sq_nonneg _)
        _ ≤ (1 / (n : ℝ)) * (2 * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2 + 2 * ‖∑ j ∈ Icc 1 n, g j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_tri (by positivity)
        _ = 2 * ((1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2) +
              2 * ((1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, g j‖ ^ 2) := by ring
    have hsum1 : ∑ n ∈ Icc N₀ (Y - 2 * H), (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, g j‖ ^ 2 ≤ 2 * B * Real.log (Y : ℝ) := by
      have hsub : Icc N₀ (Y - 2 * H) ⊆ Icc 1 Y := by
        intro n hn; rw [mem_Icc] at hn ⊢; omega
      exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hL2_Y
    have hsum2 : ∑ n ∈ Icc N₀ (Y - 2 * H), (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2 ≤ 4 * B * Real.log (Y : ℝ) := by
      have hpw2 : ∑ n ∈ Icc N₀ (Y - 2 * H), (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2 ≤
          2 * ∑ n ∈ Icc N₀ (Y - 2 * H), (1 / ((n + H' : ℕ) : ℝ)) * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun n hn => ?_
        have hn_ge : 2 * H ≤ n := by have := (mem_Icc.mp hn).1; omega
        have hle_n : ((n + H' : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + H' ≤ 2 * n)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnh_pos : (0 : ℝ) < ((n + H' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + H')
        have hdiv : 1 / (n : ℝ) ≤ 2 * (1 / ((n + H' : ℕ) : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ hn_pos hnh_pos]; linarith
        calc (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2
            ≤ (2 * (1 / ((n + H' : ℕ) : ℝ))) * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
          _ = 2 * ((1 / ((n + H' : ℕ) : ℝ)) * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2) := by ring
      have hshift_le : ∑ n ∈ Icc N₀ (Y - 2 * H), (1 / ((n + H' : ℕ) : ℝ)) * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2 ≤
          ∑ j ∈ Icc 1 Y, (1 / (j : ℝ)) * ‖∑ l ∈ Icc 1 j, g l‖ ^ 2 := by
        have heq_map : ∑ n ∈ Icc N₀ (Y - 2 * H), (1 / ((n + H' : ℕ) : ℝ)) * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2 =
            ∑ m ∈ (Icc N₀ (Y - 2 * H)).map (addRightEmbedding H'), (1 / (m : ℝ)) * ‖∑ l ∈ Icc 1 m, g l‖ ^ 2 := by
          rw [sum_map]; simp only [addRightEmbedding_apply]
        rw [heq_map]
        have hsub : (Icc N₀ (Y - 2 * H)).map (addRightEmbedding H') ⊆ Icc 1 Y := by
          intro m hm
          simp only [Finset.mem_map, addRightEmbedding_apply, mem_Icc] at hm ⊢
          rcases hm with ⟨n, ⟨hn1, hn2⟩, rfl⟩
          omega
        exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      calc ∑ n ∈ Icc N₀ (Y - 2 * H), (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2
          ≤ 2 * ∑ n ∈ Icc N₀ (Y - 2 * H), (1 / ((n + H' : ℕ) : ℝ)) * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2 := hpw2
        _ ≤ 2 * ∑ j ∈ Icc 1 Y, (1 / (j : ℝ)) * ‖∑ l ∈ Icc 1 j, g l‖ ^ 2 := by gcongr
        _ ≤ 2 * (2 * B * Real.log (Y : ℝ)) := by gcongr
        _ = 4 * B * Real.log (Y : ℝ) := by ring
    calc ∑ n ∈ Icc N₀ (Y - 2 * H), w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2
        ≤ ∑ n ∈ Icc N₀ (Y - 2 * H), (2 * ((1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2) +
            2 * ((1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, g j‖ ^ 2)) := sum_le_sum hpw
      _ = 2 * (∑ n ∈ Icc N₀ (Y - 2 * H), (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 (n + H'), g j‖ ^ 2) +
          2 * (∑ n ∈ Icc N₀ (Y - 2 * H), (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, g j‖ ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 2 * (4 * B * Real.log (Y : ℝ)) + 2 * (2 * B * Real.log (Y : ℝ)) := by gcongr
      _ = 12 * B * Real.log (Y : ℝ) := by ring
  have hsum_good_n : ∀ H' ∈ Ioc H (2 * H),
      ∑ a ∈ goodClasses q₀ k H, ∑ n ∈ Icc N₀ (Y - 2 * H),
        (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0) ≤
        12 * B * Real.log (Y : ℝ) := by
    intro H' hH'
    rw [sum_comm]
    calc ∑ n ∈ Icc N₀ (Y - 2 * H), ∑ a ∈ goodClasses q₀ k H,
          (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0)
        ≤ ∑ n ∈ Icc N₀ (Y - 2 * H), w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 := by
          refine sum_le_sum fun n hn => ?_
          have hnn : 0 ≤ w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 :=
            mul_nonneg (hw_bd n hn).1 (sq_nonneg _)
          have hcard_le1 : ((goodClasses q₀ k H).filter (fun a => n % (q₀ ^ k) = a % (q₀ ^ k))).card ≤ 1 := by
            rw [card_le_one]
            intro a₁ ha₁ a₂ ha₂
            have ha₁_icc : a₁ ∈ Icc 1 (q₀ ^ k) := (mem_filter.mp (mem_filter.mp ha₁).1).1
            have ha₂_icc : a₂ ∈ Icc 1 (q₀ ^ k) := (mem_filter.mp (mem_filter.mp ha₂).1).1
            have hm1 : n % (q₀ ^ k) = a₁ % (q₀ ^ k) := (mem_filter.mp ha₁).2
            have hm2 : n % (q₀ ^ k) = a₂ % (q₀ ^ k) := (mem_filter.mp ha₂).2
            have hmod12 : a₁ % (q₀ ^ k) = a₂ % (q₀ ^ k) := hm1.symm.trans hm2
            rw [mem_Icc] at ha₁_icc ha₂_icc
            rcases eq_or_lt_of_le ha₁_icc.2 with rfl | hlt1 <;> rcases eq_or_lt_of_le ha₂_icc.2 with rfl | hlt2
            · rfl
            · rw [Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hmod12; omega
            · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_self] at hmod12; omega
            · rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod12
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          calc (((goodClasses q₀ k H).filter (fun a => n % (q₀ ^ k) = a % (q₀ ^ k))).card : ℝ) *
                (w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2)
              ≤ 1 * (w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2) := by gcongr; exact_mod_cast hcard_le1
            _ = w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 := one_mul _
      _ ≤ 12 * B * Real.log (Y : ℝ) := hsum_H'_bd H' hH'
  have havg_a : ∀ a ∈ goodClasses q₀ k H,
      (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖∑ m ∈ Icc 1 H', tildeχ (a + m)‖ ^ 2 ≤
        (12 * ((q₀ ^ k : ℕ) : ℝ) / (α ^ 2 * Real.log (Y : ℝ))) *
          ((1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ∑ n ∈ Icc N₀ (Y - 2 * H),
            (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0)) + 8 := by
    intro a ha
    have h1 := sum_le_sum fun H' hH' => hpoint a ha H' hH'
    rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ioc, show 2 * H - H = H by omega, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (H : ℝ))
    calc (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖∑ m ∈ Icc 1 H', tildeχ (a + m)‖ ^ 2
        ≤ (1 / (H : ℝ)) * ((12 * ((q₀ ^ k : ℕ) : ℝ) / (α ^ 2 * Real.log (Y : ℝ))) *
            (∑ H' ∈ Ioc H (2 * H), ∑ n ∈ Icc N₀ (Y - 2 * H),
              (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0)) +
            (H : ℝ) * 8) := h2
      _ = (12 * ((q₀ ^ k : ℕ) : ℝ) / (α ^ 2 * Real.log (Y : ℝ))) *
            ((1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ∑ n ∈ Icc N₀ (Y - 2 * H),
              (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0)) + 8 := by
          rw [mul_add, ← mul_assoc (1 / (H : ℝ)) ((H : ℝ)) 8, one_div_mul_cancel hHposR.ne', one_mul]
          ring
  have hsum_full :
      (1 / ((q₀ ^ k : ℕ) : ℝ)) * ∑ a ∈ goodClasses q₀ k H,
        (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖∑ m ∈ Icc 1 H', tildeχ (a + m)‖ ^ 2 ≤
        (144 * B / α ^ 2) + 8 := by
    have h1 := sum_le_sum havg_a
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h1
    have hswap_aH :
        ∑ a ∈ goodClasses q₀ k H, ∑ H' ∈ Ioc H (2 * H), ∑ n ∈ Icc N₀ (Y - 2 * H),
          (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0) ≤
          (H : ℝ) * (12 * B * Real.log (Y : ℝ)) := by
      rw [sum_comm]
      calc ∑ H' ∈ Ioc H (2 * H), ∑ a ∈ goodClasses q₀ k H, ∑ n ∈ Icc N₀ (Y - 2 * H),
            (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0)
          ≤ ∑ _H' ∈ Ioc H (2 * H), (12 * B * Real.log (Y : ℝ)) := sum_le_sum hsum_good_n
        _ = (H : ℝ) * (12 * B * Real.log (Y : ℝ)) := by
            rw [sum_const, Nat.card_Ioc, show 2 * H - H = H by omega, nsmul_eq_mul]
    have hcard_le : ((goodClasses q₀ k H).card : ℝ) ≤ ((q₀ ^ k : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card (filter_subset _ _)).trans_eq (by rw [Nat.card_Icc]; omega)
    have h2 : ∑ a ∈ goodClasses q₀ k H,
          (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖∑ m ∈ Icc 1 H', tildeχ (a + m)‖ ^ 2 ≤
        (12 * ((q₀ ^ k : ℕ) : ℝ) / (α ^ 2 * Real.log (Y : ℝ))) *
          ((1 / (H : ℝ)) * ((H : ℝ) * (12 * B * Real.log (Y : ℝ)))) + ((q₀ ^ k : ℕ) : ℝ) * 8 := by
      calc ∑ a ∈ goodClasses q₀ k H, (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖∑ m ∈ Icc 1 H', tildeχ (a + m)‖ ^ 2
          ≤ (∑ a ∈ goodClasses q₀ k H,
              (12 * ((q₀ ^ k : ℕ) : ℝ) / (α ^ 2 * Real.log (Y : ℝ))) *
                ((1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ∑ n ∈ Icc N₀ (Y - 2 * H),
                  (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0))) +
              ((goodClasses q₀ k H).card : ℝ) * 8 := h1
        _ = (12 * ((q₀ ^ k : ℕ) : ℝ) / (α ^ 2 * Real.log (Y : ℝ))) *
              ((1 / (H : ℝ)) * ∑ a ∈ goodClasses q₀ k H, ∑ H' ∈ Ioc H (2 * H), ∑ n ∈ Icc N₀ (Y - 2 * H),
                (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0)) +
              ((goodClasses q₀ k H).card : ℝ) * 8 := by rw [← mul_sum, ← mul_sum]
        _ ≤ (12 * ((q₀ ^ k : ℕ) : ℝ) / (α ^ 2 * Real.log (Y : ℝ))) *
              ((1 / (H : ℝ)) * ((H : ℝ) * (12 * B * Real.log (Y : ℝ)))) +
              ((q₀ ^ k : ℕ) : ℝ) * 8 := by gcongr
    calc (1 / ((q₀ ^ k : ℕ) : ℝ)) * ∑ a ∈ goodClasses q₀ k H,
            (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖∑ m ∈ Icc 1 H', tildeχ (a + m)‖ ^ 2
        ≤ (1 / ((q₀ ^ k : ℕ) : ℝ)) * ((12 * ((q₀ ^ k : ℕ) : ℝ) / (α ^ 2 * Real.log (Y : ℝ))) *
            ((1 / (H : ℝ)) * ((H : ℝ) * (12 * B * Real.log (Y : ℝ)))) +
            ((q₀ ^ k : ℕ) : ℝ) * 8) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 144 * B / α ^ 2 + 8 := by
          field_simp [hqk_posR.ne', hHposR.ne', hα_pos.ne', hlogY_pos.ne']; ring
  have hα_sq : α ^ 2 = (1 / 400 : ℝ) * Real.exp (-(6 * Q + 94)) := by
    rw [hα_eq, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have hfinal_eq : 144 * B / α ^ 2 + 8 = 57600 * B * Real.exp (6 * Q + 94) + 8 := by
    rw [hα_sq, Real.exp_neg]
    field_simp; ring
  linarith

lemma good_class_l2_transfer_fin
    {q₀ k H R Y N₀ : ℕ} [NeZero q₀] (χ₀ : DirichletCharacter ℂ q₀)
    (hk : 2 ≤ k) (hH : 4 ≤ H) (hR : 1 ≤ R)
    (hY100 : 100 ≤ Y) (hN0_lo : q₀ ^ k + 2 * H + 2 ≤ N₀) (hN0_hi : N₀ + 2 * H ≤ Y)
    (hXr100 : (100 : ℝ) ≤ (Y : ℝ) ^ (1 / ((10 * R : ℕ) : ℝ)))
    {Q B : ℝ} (hQ : 1 ≤ Q) (hq0Q : (q₀ : ℝ) ≤ Q) (_hB : 1 ≤ B)
    {g tildeχ h : ℕ →*₀ ℂ} {t : ℝ}
    (_hg_norm : ∀ n, 1 ≤ n → ‖g n‖ = 1)
    (htilde_norm : ∀ n, 1 ≤ n → ‖tildeχ n‖ = 1)
    (htilde_cop : ∀ p, p.Prime → ¬ p ∣ q₀ → tildeχ p = χ₀ (p : ZMod q₀))
    (hh_norm : ∀ n, 1 ≤ n → ‖h n‖ = 1)
    (hh_q0 : ∀ p, p.Prime → p ∣ q₀ → h p = 1)
    (hh_dist : ∀ X : ℕ, ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) ≤ 2 * Q)
    (hg_fac : ∀ n, 1 ≤ n → g n = tildeχ n * Complex.exp (Complex.I * t * Real.log (n : ℝ)) * h n)
    (hL2_Y : ∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, g j‖ ^ 2 ≤ 2 * B * Real.log (Y : ℝ))
    (hR_tail : 16 * (H : ℝ) * (1 / 16 : ℝ) ^ R ≤ (1 / 20 : ℝ) * Real.exp (-(3 * Q + 47)))
    (hY_err : (24 * |t| * (H : ℝ) ^ 2 / (N₀ : ℝ)) * Real.log (Y : ℝ) +
        2 * (H : ℝ) * ((q₀ ^ k : ℕ) : ℝ) +
        2 * (H : ℝ) * (∑ s ∈ Icc (9 * R) (10 * R), |binomCoeff R s|) * ((q₀ ^ k : ℕ) : ℝ) *
          (8 * (H : ℝ) + (1 + (1 / ((q₀ ^ k : ℕ) : ℝ)) * (Real.log ((N₀ + 2 * H : ℕ) : ℝ) + 1)) +
            ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) +
            2 * Real.log ((q₀ ^ k : ℕ) : ℝ) + 96) ≤
        ((1 / 20 : ℝ) * Real.exp (-(3 * Q + 47))) * Real.log (Y : ℝ))
    (hL0_lb : ((1 / 20 : ℝ) * Real.exp (-(3 * Q + 47))) * Real.log (Y : ℝ) ≤
        ‖∑ s ∈ Icc (9 * R) (10 * R), (binomCoeff R s : ℂ) * ∑' n : ℕ,
          if n = 0 then (0 : ℂ) else
            if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-(1 + (s : ℝ) / Real.log (Y : ℝ)))) else 0‖) :
    (1 / ((q₀ ^ k : ℕ) : ℝ)) * ∑ a ∈ goodClasses q₀ k H,
      (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ‖∑ m ∈ Icc 1 H', tildeχ (a + m)‖ ^ 2 ≤
      57600 * B * Real.exp (6 * Q + 94) + 10 := by
  have hlogY_gt1 : 1 < Real.log (Y : ℝ) := by
    have h1 : Real.exp 1 < (Y : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (100 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY100
      linarith
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < Y))).mpr h1
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  set σ : ℝ := 1 / Real.log (Y : ℝ)
  set α : ℝ := (1 / 20 : ℝ) * Real.exp (-(3 * Q + 47))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hq0_pos : 0 < q₀ := NeZero.pos q₀
  have hqk_pos : 0 < q₀ ^ k := pow_pos hq0_pos k
  have hqk_posR : (0 : ℝ) < ((q₀ ^ k : ℕ) : ℝ) := by exact_mod_cast hqk_pos
  have hqk_lt_N0 : q₀ ^ k < N₀ := by omega
  have hN01 : 1 ≤ N₀ := by omega
  have hHposR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  let L₀ : ℝ → ℂ := fun s => ∑' n : ℕ, if n = 0 then (0 : ℂ) else
    if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-s)) else 0
  let c₁ : ℂ := ∑ s ∈ Icc (9 * R) (10 * R), (binomCoeff R s : ℂ) * L₀ (1 + (s : ℝ) * σ)
  have hc₁_lb : α * Real.log (Y : ℝ) ≤ ‖c₁‖ := by
    convert hL0_lb using 4 with s
    simp [L₀, σ, div_eq_mul_inv]
  let w : ℕ → ℝ := fun n => binomWeight R ((n : ℝ) ^ (-σ)) * (1 / (n : ℝ))
  have hpoint : ∀ a ∈ goodClasses q₀ k H, ∀ H' ∈ Ioc H (2 * H),
      ‖∑ m ∈ Icc 1 H', tildeχ (a + m)‖ ^ 2 ≤
        (12 * ((q₀ ^ k : ℕ) : ℝ) / (α ^ 2 * Real.log (Y : ℝ))) *
          (∑ n ∈ Icc N₀ (Y - 2 * H),
            (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0)) + 8 := by
    intro a ha H' hH'
    have ha_good : isGoodRes q₀ k H a := (mem_filter.mp ha).2
    have hH'_le : H' ≤ 2 * H := (mem_Ioc.mp hH').2
    set T : ℂ := ∑ m ∈ Icc 1 H', tildeχ (a + m)
    set Q0 : ℂ := ∑ n ∈ Icc N₀ (Y - 2 * H),
      if n % (q₀ ^ k) = a % (q₀ ^ k) then
        ((w n : ℝ) : ℂ) * ((∑ m ∈ Icc 1 H', g (n + m)) * Complex.exp (-Complex.I * t * Real.log (n : ℝ)))
      else 0
    set Q1 : ℂ := ∑ n ∈ Icc N₀ (Y - 2 * H),
      if n % (q₀ ^ k) = a % (q₀ ^ k) then
        ((w n : ℝ) : ℂ) * (∑ m ∈ Icc 1 H', tildeχ (a + m) * h (n + m))
      else 0
    set Q2 : ℂ := ∑ m ∈ Icc 1 H', tildeχ (a + m) * ∑' n : ℕ,
      if N₀ ≤ n ∧ n % (q₀ ^ k) = a % (q₀ ^ k) then ((w n : ℝ) : ℂ) * h (n + m) else 0
    set Q3 : ℂ := (1 / ((q₀ ^ k).totient : ℝ) : ℂ) * c₁ * T
    have hQ01 : ‖Q0 - Q1‖ ≤ (24 * |t| * (H : ℝ) ^ 2 / (N₀ : ℝ)) / ((q₀ ^ k : ℕ) : ℝ) * Real.log (Y : ℝ) :=
      good_class_Q01_le (R := R) χ₀ hk hY100 hqk_lt_N0 hH'_le ha_good htilde_norm htilde_cop hh_norm hg_fac
    have hQ12 : ‖Q1 - Q2‖ ≤ (16 * (H : ℝ) * (1 / 16 : ℝ) ^ R / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) +
        2 * (H : ℝ) :=
      good_class_Q12_le (q₀ := q₀) (k := k) (R := R) (N₀ := N₀) (a := a) hH hR hY100 hN0_lo hN0_hi hH'_le htilde_norm hh_norm
    have hQ23 : ‖Q2 - Q3‖ ≤ 2 * (H : ℝ) * (∑ s ∈ Icc (9 * R) (10 * R), |binomCoeff R s|) *
        (8 * (H : ℝ) + (1 + (1 / ((q₀ ^ k : ℕ) : ℝ)) * (Real.log ((N₀ + 2 * H : ℕ) : ℝ) + 1)) +
          ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) +
          2 * Real.log ((q₀ ^ k : ℕ) : ℝ) + 96) :=
      good_class_Q23_le hk hH hR hY100 hN01 hXr100 ha_good hH'_le hQ hq0Q htilde_norm hh_norm hh_q0 hh_dist (H' := H')
    have hErr_tot : ‖Q0 - Q3‖ ≤ (2 * α / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) := by
      have htri : ‖Q0 - Q3‖ ≤ ‖Q0 - Q1‖ + ‖Q1 - Q2‖ + ‖Q2 - Q3‖ := by
        have : Q0 - Q3 = (Q0 - Q1) + (Q1 - Q2) + (Q2 - Q3) := by ring
        rw [this]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hR_tail_qk : (16 * (H : ℝ) * (1 / 16 : ℝ) ^ R / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) ≤
          (α / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) := by
        gcongr
      have hY_err_qk : (24 * |t| * (H : ℝ) ^ 2 / (N₀ : ℝ)) / ((q₀ ^ k : ℕ) : ℝ) * Real.log (Y : ℝ) +
          2 * (H : ℝ) +
          2 * (H : ℝ) * (∑ s ∈ Icc (9 * R) (10 * R), |binomCoeff R s|) *
            (8 * (H : ℝ) + (1 + (1 / ((q₀ ^ k : ℕ) : ℝ)) * (Real.log ((N₀ + 2 * H : ℕ) : ℝ) + 1)) +
              ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) +
              2 * Real.log ((q₀ ^ k : ℕ) : ℝ) + 96) ≤
          (α / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) := by
        have hmul := (div_le_div_iff_of_pos_right hqk_posR).mpr hY_err
        calc _ = ((24 * |t| * (H : ℝ) ^ 2 / (N₀ : ℝ)) * Real.log (Y : ℝ) +
                2 * (H : ℝ) * ((q₀ ^ k : ℕ) : ℝ) +
                2 * (H : ℝ) * (∑ s ∈ Icc (9 * R) (10 * R), |binomCoeff R s|) * ((q₀ ^ k : ℕ) : ℝ) *
                  (8 * (H : ℝ) + (1 + (1 / ((q₀ ^ k : ℕ) : ℝ)) * (Real.log ((N₀ + 2 * H : ℕ) : ℝ) + 1)) +
                    ((q₀ ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) +
                    2 * Real.log ((q₀ ^ k : ℕ) : ℝ) + 96)) / ((q₀ ^ k : ℕ) : ℝ) := by
                field_simp [hqk_posR.ne']
          _ ≤ (α * Real.log (Y : ℝ)) / ((q₀ ^ k : ℕ) : ℝ) := hmul
          _ = (α / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) := by ring
      calc ‖Q0 - Q3‖
          ≤ ‖Q0 - Q1‖ + ‖Q1 - Q2‖ + ‖Q2 - Q3‖ := htri
        _ ≤ (α / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) +
              (α / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) := by
            linarith [hQ01, hQ12, hQ23, hR_tail_qk, hY_err_qk]
        _ = (2 * α / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) := by ring
    have hT_sq : ‖T‖ ^ 2 ≤ 2 * ((q₀ ^ k : ℕ) : ℝ) ^ 2 / (α ^ 2 * Real.log (Y : ℝ) ^ 2) * ‖Q0‖ ^ 2 + 8 := by
      have hphi_le : ((q₀ ^ k).totient : ℝ) ≤ ((q₀ ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.totient_le (q₀ ^ k)
      have hphi_pos : (0 : ℝ) < ((q₀ ^ k).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqk_pos
      have hQ3_lb : (1 / ((q₀ ^ k : ℕ) : ℝ)) * (α * Real.log (Y : ℝ)) * ‖T‖ ≤ ‖Q3‖ := by
        dsimp [Q3]
        rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
        have h1 : 1 / ((q₀ ^ k : ℕ) : ℝ) ≤ 1 / ((q₀ ^ k).totient : ℝ) :=
          one_div_le_one_div_of_le hphi_pos hphi_le
        calc (1 / ((q₀ ^ k : ℕ) : ℝ)) * (α * Real.log (Y : ℝ)) * ‖T‖
            ≤ (1 / ((q₀ ^ k).totient : ℝ)) * (α * Real.log (Y : ℝ)) * ‖T‖ := by gcongr
          _ ≤ (1 / ((q₀ ^ k).totient : ℝ)) * ‖c₁‖ * ‖T‖ := by gcongr
      have hQ3_le_sum : ‖Q3‖ ≤ ‖Q0‖ + (2 * α / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) := by
        have := norm_sub_norm_le Q3 Q0
        rw [norm_sub_rev] at this
        linarith
      have hlin : (1 / ((q₀ ^ k : ℕ) : ℝ)) * (α * Real.log (Y : ℝ)) * ‖T‖ ≤
          ‖Q0‖ + (2 * α / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ) := hQ3_lb.trans hQ3_le_sum
      have hsq : ((1 / ((q₀ ^ k : ℕ) : ℝ)) * (α * Real.log (Y : ℝ)) * ‖T‖) ^ 2 ≤
          2 * ‖Q0‖ ^ 2 + 2 * ((2 * α / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ)) ^ 2 := by
        have hsq0 := pow_le_pow_left₀ (by positivity) hlin 2
        have hid : (‖Q0‖ + (2 * α / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ)) ^ 2 ≤
            2 * ‖Q0‖ ^ 2 + 2 * ((2 * α / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ)) ^ 2 := by
          nlinarith [sq_nonneg (‖Q0‖ - (2 * α / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ))]
        exact hsq0.trans hid
      have hcoeff_pos : 0 < (1 / ((q₀ ^ k : ℕ) : ℝ) * (α * Real.log (Y : ℝ))) ^ 2 := by positivity
      calc ‖T‖ ^ 2 = ((1 / ((q₀ ^ k : ℕ) : ℝ) * (α * Real.log (Y : ℝ)) * ‖T‖) ^ 2) /
            ((1 / ((q₀ ^ k : ℕ) : ℝ) * (α * Real.log (Y : ℝ))) ^ 2) := by
            field_simp [hqk_posR.ne', hα_pos.ne', hlogY_pos.ne']
        _ ≤ (2 * ‖Q0‖ ^ 2 + 2 * ((2 * α / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ)) ^ 2) /
            ((1 / ((q₀ ^ k : ℕ) : ℝ) * (α * Real.log (Y : ℝ))) ^ 2) := by gcongr
        _ = 2 * ((q₀ ^ k : ℕ) : ℝ) ^ 2 / (α ^ 2 * Real.log (Y : ℝ) ^ 2) * ‖Q0‖ ^ 2 + 8 := by
            field_simp [hqk_posR.ne', hα_pos.ne', hlogY_pos.ne']; ring
    have hQ0_cs : ‖Q0‖ ^ 2 ≤
        (∑ n ∈ Icc N₀ (Y - 2 * H), (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0)) *
        ((6 / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ)) := by
      let ufn : ℕ → ℝ := fun n =>
        if n % (q₀ ^ k) = a % (q₀ ^ k) then Real.sqrt (w n) * ‖∑ m ∈ Icc 1 H', g (n + m)‖ else 0
      let vfn : ℕ → ℝ := fun n =>
        if n % (q₀ ^ k) = a % (q₀ ^ k) then Real.sqrt (w n) else 0
      have hnorm_le : ‖Q0‖ ≤ ∑ n ∈ Icc N₀ (Y - 2 * H), ufn n * vfn n := by
        calc ‖Q0‖ ≤ ∑ n ∈ Icc N₀ (Y - 2 * H), ‖if n % (q₀ ^ k) = a % (q₀ ^ k) then
              ((w n : ℝ) : ℂ) * ((∑ m ∈ Icc 1 H', g (n + m)) * Complex.exp (-Complex.I * t * Real.log (n : ℝ)))
              else 0‖ := norm_sum_le _ _
          _ = ∑ n ∈ Icc N₀ (Y - 2 * H), ufn n * vfn n := by
              refine sum_congr rfl fun n hn => ?_
              by_cases hmod : n % (q₀ ^ k) = a % (q₀ ^ k)
              · have hwn0 : 0 ≤ w n := (binom_w_bounds_Y hY100 hN01 hn).1
                rw [if_pos hmod]
                dsimp [ufn, vfn]
                rw [if_pos hmod, if_pos hmod, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hwn0]
                have hexp_norm1 : ‖Complex.exp (-Complex.I * ↑t * ↑(Real.log ↑n))‖ = 1 := by
                  have : -Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ) =
                      ((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
                  rw [this]; exact Complex.norm_exp_ofReal_mul_I _
                rw [hexp_norm1, mul_one]
                calc w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖
                    = (Real.sqrt (w n) * Real.sqrt (w n)) * ‖∑ m ∈ Icc 1 H', g (n + m)‖ := by
                      rw [Real.mul_self_sqrt hwn0]
                  _ = Real.sqrt (w n) * ‖∑ m ∈ Icc 1 H', g (n + m)‖ * Real.sqrt (w n) := by ring
              · simp [ufn, vfn, hmod]
      have hcs := (pow_le_pow_left₀ (norm_nonneg Q0) hnorm_le 2).trans
        (sum_mul_sq_le_sq_mul_sq (Icc N₀ (Y - 2 * H)) ufn vfn)
      have hu_eq : ∑ n ∈ Icc N₀ (Y - 2 * H), (ufn n) ^ 2 =
          ∑ n ∈ Icc N₀ (Y - 2 * H), (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0) := by
        refine sum_congr rfl fun n hn => ?_
        by_cases hmod : n % (q₀ ^ k) = a % (q₀ ^ k)
        · dsimp [ufn]; rw [if_pos hmod, if_pos hmod, mul_pow, Real.sq_sqrt (binom_w_bounds_Y hY100 hN01 hn).1]
        · simp [ufn, hmod]
      have hv_eq : ∑ n ∈ Icc N₀ (Y - 2 * H), (vfn n) ^ 2 =
          ∑ n ∈ Icc N₀ (Y - 2 * H), (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n else 0) := by
        refine sum_congr rfl fun n hn => ?_
        by_cases hmod : n % (q₀ ^ k) = a % (q₀ ^ k)
        · dsimp [vfn]; rw [if_pos hmod, if_pos hmod, Real.sq_sqrt (binom_w_bounds_Y hY100 hN01 hn).1]
        · simp [vfn, hmod]
      rw [hu_eq, hv_eq] at hcs
      have hpos_u : 0 ≤ ∑ n ∈ Icc N₀ (Y - 2 * H),
          (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0) :=
        sum_nonneg fun n hn => by split_ifs; exact mul_nonneg (binom_w_bounds_Y hY100 hN01 hn).1 (sq_nonneg _); exact le_rfl
      exact hcs.trans (mul_le_mul_of_nonneg_left (binom_w_sum_class hY100 hqk_lt_N0 a) hpos_u)
    calc ‖T‖ ^ 2
        ≤ 2 * ((q₀ ^ k : ℕ) : ℝ) ^ 2 / (α ^ 2 * Real.log (Y : ℝ) ^ 2) * ‖Q0‖ ^ 2 + 8 := hT_sq
      _ ≤ 2 * ((q₀ ^ k : ℕ) : ℝ) ^ 2 / (α ^ 2 * Real.log (Y : ℝ) ^ 2) *
            ((∑ n ∈ Icc N₀ (Y - 2 * H), (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0)) *
            ((6 / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ))) + 8 := by gcongr
      _ = (12 * ((q₀ ^ k : ℕ) : ℝ) / (α ^ 2 * Real.log (Y : ℝ))) *
            (∑ n ∈ Icc N₀ (Y - 2 * H), (if n % (q₀ ^ k) = a % (q₀ ^ k) then w n * ‖∑ m ∈ Icc 1 H', g (n + m)‖ ^ 2 else 0)) + 8 := by
          have hc_eq : (2 * ((q₀ ^ k : ℕ) : ℝ) ^ 2 / (α ^ 2 * Real.log (Y : ℝ) ^ 2)) *
              ((6 / ((q₀ ^ k : ℕ) : ℝ)) * Real.log (Y : ℝ)) =
              12 * ((q₀ ^ k : ℕ) : ℝ) / (α ^ 2 * Real.log (Y : ℝ)) := by
            field_simp [hqk_posR.ne', hα_pos.ne', hlogY_pos.ne']; ring
          rw [← hc_eq]; ring
  exact good_class_l2_finish hH hN0_lo hN0_hi hα_pos rfl hlogY_pos w
    (fun _ hn => binom_w_bounds_Y hY100 hN01 hn) hL2_Y hpoint

theorem main_R2_H2 : OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R2.H2 := by
  intro gfun hg1 hgnorm hgmul ⟨q, χfun, t, M, hq1, hχ1, hχmul, hχper, hχcop, hχncop, hdist_raw⟩
  by_contra hnot_tend
  rw [tendsto_atTop] at hnot_tend
  push Not at hnot_tend
  rcases hnot_tend with ⟨B₀, hB₀⟩
  set B : ℝ := max B₀ 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB0_nn : 0 ≤ B := by linarith
  have hfreq_raw : ∃ᶠ Y : ℕ in atTop,
      (1 / (∑ n ∈ Icc 1 Y, (1 / (n : ℝ)))) *
        ∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, gfun j‖ ^ 2 ≤ B :=
    hB₀.mono (fun _Y hY => (le_of_lt hY).trans (le_max_left _ _))
  have hfreq_Y : ∃ᶠ Y : ℕ in atTop,
      3 ≤ Y ∧ ∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, gfun j‖ ^ 2 ≤ 2 * B * Real.log (Y : ℝ) := by
    refine (hfreq_raw.and_eventually (eventually_ge_atTop 3)).mono ?_
    rintro Y ⟨havg, hY3⟩
    refine ⟨hY3, ?_⟩
    have hharm_pos : 0 < ∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) := by
      have h1 : (1 : ℕ) ∈ Icc 1 Y := mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hsub := single_le_sum (f := fun n : ℕ => 1 / (n : ℝ)) (fun n _ => div_nonneg zero_le_one (Nat.cast_nonneg n)) h1
      simp only [Nat.cast_one, div_one] at hsub
      linarith
    have hlogY_ge1 : 1 ≤ Real.log (Y : ℝ) := by
      have h1 : Real.exp 1 ≤ (Y : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (3 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY3
        linarith
      have := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at this
    have hharm_le : ∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) ≤ 2 * Real.log (Y : ℝ) := by
      have hh := harmonic_sum_le_log_add_one Y
      have hmax : max (1 : ℝ) (Y : ℝ) = (Y : ℝ) := max_eq_right (by exact_mod_cast (by omega : 1 ≤ Y))
      rw [hmax] at hh
      linarith
    have hdiv : (∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, gfun j‖ ^ 2) / (∑ n ∈ Icc 1 Y, (1 / (n : ℝ))) ≤ B := by
      rwa [div_eq_mul_inv, mul_comm, ← one_div]
    have h1 := (div_le_iff₀ hharm_pos).mp hdiv
    have h2 : B * ∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) ≤ 2 * B * Real.log (Y : ℝ) := by
      calc B * ∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) ≤ B * (2 * Real.log (Y : ℝ)) :=
            mul_le_mul_of_nonneg_left hharm_le hB0_nn
        _ = 2 * B * Real.log (Y : ℝ) := by ring
    exact h1.trans h2
  let gHom : ℕ →*₀ ℂ := mkCMulHom gfun hg1 hgmul
  let χDir : DirichletCharacter ℂ q := mkDirichletChar q hq1 χfun hχ1 hχmul hχper hχncop
  set Q : ℝ := max (max M 1) (q : ℝ)
  have hQ1 : 1 ≤ Q := le_trans (le_max_right _ _) (le_max_left _ _)
  have hqQ : (q : ℝ) ≤ Q := le_max_right _ _
  have hgHom_norm : ∀ n, 1 ≤ n → ‖gHom n‖ = 1 := fun n hn => by
    have hn0 : n ≠ 0 := by omega
    simp [gHom, mkCMulHom, hn0, hgnorm n hn]
  have hdist_dir : ∀ X : ℕ, ∑ p ∈ (Icc 1 X).filter Nat.Prime,
      (1 - (gHom p * star (χDir (p : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) ≤ Q := by
    intro X
    calc ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          (1 - (gHom p * star (χDir (p : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
        = ∑ p ∈ (Icc 1 X).filter Nat.Prime,
            (1 - (gfun p * star (χfun p * Complex.exp (Complex.I * t * Real.log (p : ℝ)))).re) / (p : ℝ) := by
          refine sum_congr rfl fun p hp => ?_
          have hpp : p.Prime := (mem_filter.mp hp).2
          have hp0 : p ≠ 0 := hpp.ne_zero
          have hg_eq : gHom p = gfun p := by simp [gHom, mkCMulHom, hp0]
          have hχ_eq : χDir (p : ZMod q) = χfun p := mkDirichletChar_apply_nat hq1 χfun hχ1 hχmul hχper hχncop p
          have hexp_eq : Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)) =
              star (Complex.exp (Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))) := by
            have h1 : Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) = Complex.I * ((t * Real.log (p : ℝ) : ℝ) : ℂ) := by
              push_cast; ring
            rw [h1, star_exp_I_mul]
            congr 1; push_cast; ring
          rw [hg_eq, hχ_eq, hexp_eq, star_mul]
          ring_nf
      _ ≤ M := hdist_raw X
      _ ≤ Q := le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨q₀, hne0, χ₀, tildeχ, h, _, _, hq0Q, hprim, htilde_norm, htilde_cop, hh_norm, hh_q0, hg_fac, hh_dist⟩ :=
    primitive_factorize_all gHom hgHom_norm q hq1 χDir t Q hqQ hdist_dir
  set C_bd : ℝ := 57600 * B * Real.exp (6 * Q + 94) + 10
  have hC1 : 1 ≤ C_bd := by
    have h0 : 0 ≤ 57600 * B * Real.exp (6 * Q + 94) := mul_nonneg (mul_nonneg (by norm_num) hB0_nn) (Real.exp_pos _).le
    dsimp [C_bd]; linarith
  obtain ⟨H₀, hH₀4, hH₀_prop⟩ := tildeChi_contra_of_L2_bound q₀ C_bd hC1
  obtain ⟨k₀, hk₀2, hk₀_prop⟩ := hH₀_prop H₀ le_rfl
  set α : ℝ := (1 / 20 : ℝ) * Real.exp (-(3 * Q + 47))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hpow_tend : Tendsto (fun R : ℕ => 16 * (H₀ : ℝ) * (1 / 16 : ℝ) ^ R) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℕ => (1 / 16 : ℝ) ^ R) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.const_mul (16 * (H₀ : ℝ))
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hpow_tend) α hα_pos
  set R : ℕ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR_tail : 16 * (H₀ : ℝ) * (1 / 16 : ℝ) ^ R ≤ α := by
    have h := hR₀ R (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  set C_coeff : ℝ := ∑ s ∈ Icc (9 * R) (10 * R), |binomCoeff R s|
  let N₀fn : ℕ → ℕ := fun Y => Nat.ceil (Real.log (Y : ℝ)) + q₀ ^ k₀ + 2 * H₀ + 2
  have hev_100 : ∀ᶠ Y : ℕ in atTop, 100 ≤ Y := eventually_ge_atTop 100
  have hev_Xr100 : ∀ᶠ Y : ℕ in atTop, (100 : ℝ) ≤ (Y : ℝ) ^ (1 / ((10 * R : ℕ) : ℝ)) := by
    filter_upwards [eventually_ge_atTop (100 ^ (10 * R))] with Y hY
    have hY_R : (100 : ℝ) ^ ((10 * R : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have hpos : (0 : ℝ) < ((10 * R : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 10 * R)
    have h1 := Real.rpow_le_rpow (by positivity) hY_R (by positivity : 0 ≤ 1 / ((10 * R : ℕ) : ℝ))
    rwa [← Real.rpow_mul (by norm_num), mul_one_div_cancel hpos.ne', Real.rpow_one] at h1
  have hev_N0_hi : ∀ᶠ Y : ℕ in atTop, N₀fn Y + 2 * H₀ ≤ Y := by
    set C0 : ℕ := q₀ ^ k₀ + 4 * H₀ + 3
    filter_upwards [eventually_ge_atTop (max 100 (2 * C0))] with Y hY
    have hY100 : 100 ≤ Y := le_trans (le_max_left _ _) hY
    have hY_C0 : 2 * C0 ≤ Y := le_trans (le_max_right _ _) hY
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hsqrt_le : Real.log (Y : ℝ) ≤ (1 / 5 : ℝ) * (Y : ℝ) := by
      have hsqrt_pos : 0 < (Y : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hYpos _
      have hl := Real.log_le_sub_one_of_pos hsqrt_pos
      rw [Real.log_rpow hYpos] at hl
      have h10 : (10 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
        have : (100 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY100
        have h := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h10sq : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
          rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rwa [h10sq] at h
      have hmul : 10 * ((Y : ℝ) ^ (1 / 2 : ℝ)) ≤ ((Y : ℝ) ^ (1 / 2 : ℝ)) * ((Y : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right h10 hsqrt_pos.le
      have hsq : (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) = (Y : ℝ) := by
        rw [← Real.rpow_add hYpos]; norm_num
      linarith
    have hceil_le : (Nat.ceil (Real.log (Y : ℝ)) : ℝ) ≤ Real.log (Y : ℝ) + 1 := by
      have hlog_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
      exact (Nat.ceil_lt_add_one hlog_nn).le
    have hsumR : ((N₀fn Y + 2 * H₀ : ℕ) : ℝ) ≤ (Y : ℝ) := by
      dsimp [N₀fn]
      push_cast
      have : (C0 : ℝ) ≤ (Y : ℝ) / 2 := by
        have : 2 * (C0 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_C0
        linarith
      have hC0_eq : (q₀ ^ k₀ : ℝ) + 2 * (H₀ : ℝ) + 2 + 2 * (H₀ : ℝ) + 1 = (C0 : ℝ) := by
        dsimp [C0]; push_cast; ring
      linarith
    exact_mod_cast hsumR
  have hev_err : ∀ᶠ Y : ℕ in atTop,
      (24 * |t| * (H₀ : ℝ) ^ 2 / (N₀fn Y : ℝ)) * Real.log (Y : ℝ) +
        2 * (H₀ : ℝ) * ((q₀ ^ k₀ : ℕ) : ℝ) +
        2 * (H₀ : ℝ) * C_coeff * ((q₀ ^ k₀ : ℕ) : ℝ) *
          (8 * (H₀ : ℝ) + (1 + (1 / ((q₀ ^ k₀ : ℕ) : ℝ)) * (Real.log ((N₀fn Y + 2 * H₀ : ℕ) : ℝ) + 1)) +
            ((q₀ ^ k₀ : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) +
            2 * Real.log ((q₀ ^ k₀ : ℕ) : ℝ) + 96) ≤ α * Real.log (Y : ℝ) := by
    set C_const : ℝ := 8 * (H₀ : ℝ) + 1 + 1 / ((q₀ ^ k₀ : ℕ) : ℝ) + 2 * Real.log ((q₀ ^ k₀ : ℕ) : ℝ) + 96
    set C_pre : ℝ := 2 * (H₀ : ℝ) * C_coeff * ((q₀ ^ k₀ : ℕ) : ℝ)
    set C_exp : ℝ := ((q₀ ^ k₀ : ℕ) : ℝ) * Real.exp (640 * Q + 100)
    set C_N0 : ℕ := q₀ ^ k₀ + 4 * H₀ + 3
    have hlog_tend : Tendsto (fun Y : ℕ => Real.log (Y : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hratio_tend : Tendsto (fun Y : ℕ =>
        (24 * |t| * (H₀ : ℝ) ^ 2 / Real.log (Y : ℝ)) +
        (2 * (H₀ : ℝ) * ((q₀ ^ k₀ : ℕ) : ℝ) + C_pre * C_const) / Real.log (Y : ℝ) +
        (C_pre / ((q₀ ^ k₀ : ℕ) : ℝ) * 2 * Real.sqrt 2) * (Real.log (Y : ℝ)) ^ (-(1 / 2 : ℝ)) +
        (C_pre * C_exp) * (Real.log (Y : ℝ)) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun Y : ℕ => 24 * |t| * (H₀ : ℝ) ^ 2 / Real.log (Y : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog_tend
      have ht2 : Tendsto (fun Y : ℕ => (2 * (H₀ : ℝ) * ((q₀ ^ k₀ : ℕ) : ℝ) + C_pre * C_const) / Real.log (Y : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog_tend
      have ht3 : Tendsto (fun Y : ℕ => (C_pre / ((q₀ ^ k₀ : ℕ) : ℝ) * 2 * Real.sqrt 2) * (Real.log (Y : ℝ)) ^ (-(1 / 2 : ℝ)))
          atTop (𝓝 0) := by
        have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog_tend
        simpa using h0.const_mul (C_pre / ((q₀ ^ k₀ : ℕ) : ℝ) * 2 * Real.sqrt 2)
      have ht4 : Tendsto (fun Y : ℕ => (C_pre * C_exp) * (Real.log (Y : ℝ)) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
        have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hlog_tend
        simpa using h0.const_mul (C_pre * C_exp)
      simpa using ((ht1.add ht2).add ht3).add ht4
    have hev_small := hratio_tend.eventually (eventually_le_nhds hα_pos)
    have hev_C_N0 : ∀ᶠ Y : ℕ in atTop, (C_N0 : ℝ) ≤ Real.log (Y : ℝ) :=
      hlog_tend.eventually (eventually_ge_atTop (C_N0 : ℝ))
    have hev_log1 : ∀ᶠ Y : ℕ in atTop, (1 : ℝ) ≤ Real.log (Y : ℝ) :=
      hlog_tend.eventually (eventually_ge_atTop 1)
    filter_upwards [hev_small, hev_C_N0, hev_log1, hev_100] with Y hsmall hlogC hlog1 _hY100
    have hlog_pos : 0 < Real.log (Y : ℝ) := by linarith
    have hN0_ge_log : Real.log (Y : ℝ) ≤ (N₀fn Y : ℝ) := by
      have hceil : Real.log (Y : ℝ) ≤ (Nat.ceil (Real.log (Y : ℝ)) : ℝ) := Nat.le_ceil _
      have hN : (Nat.ceil (Real.log (Y : ℝ)) : ℝ) ≤ (N₀fn Y : ℝ) := by
        exact_mod_cast (by dsimp [N₀fn]; omega : Nat.ceil (Real.log (Y : ℝ)) ≤ N₀fn Y)
      exact hceil.trans hN
    have hN0_sum_le : ((N₀fn Y + 2 * H₀ : ℕ) : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
      have hceil : (Nat.ceil (Real.log (Y : ℝ)) : ℝ) ≤ Real.log (Y : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by linarith)).le
      dsimp [N₀fn, C_N0] at hlogC ⊢
      push_cast at hlogC ⊢
      linarith
    have hlog_N0_bd : Real.log ((N₀fn Y + 2 * H₀ : ℕ) : ℝ) ≤
        2 * Real.sqrt 2 * (Real.log (Y : ℝ)) ^ (1 / 2 : ℝ) := by
      have hpos : (0 : ℝ) < ((N₀fn Y + 2 * H₀ : ℕ) : ℝ) := by
        dsimp [N₀fn]; positivity
      have hsqrt_pos : 0 < (((N₀fn Y + 2 * H₀ : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
      have hl := Real.log_le_sub_one_of_pos hsqrt_pos
      rw [Real.log_rpow hpos] at hl
      have h1 : Real.log ((N₀fn Y + 2 * H₀ : ℕ) : ℝ) ≤ 2 * (((N₀fn Y + 2 * H₀ : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by linarith
      have h2 : (((N₀fn Y + 2 * H₀ : ℕ) : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * Real.log (Y : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hpos.le hN0_sum_le (by norm_num)
      have h3 : (2 * Real.log (Y : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt 2 * (Real.log (Y : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hlog_pos.le, Real.sqrt_eq_rpow]
      linarith
    have hrpow_12 : (Real.log (Y : ℝ)) ^ (1 / 2 : ℝ) / Real.log (Y : ℝ) = (Real.log (Y : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hlog_pos]; norm_num
    have hrpow_14 : (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) / Real.log (Y : ℝ) = (Real.log (Y : ℝ)) ^ (-(3 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hlog_pos]; norm_num
    have hdiv_le : ((24 * |t| * (H₀ : ℝ) ^ 2 / (N₀fn Y : ℝ)) * Real.log (Y : ℝ) +
        2 * (H₀ : ℝ) * ((q₀ ^ k₀ : ℕ) : ℝ) +
        C_pre * (8 * (H₀ : ℝ) + (1 + (1 / ((q₀ ^ k₀ : ℕ) : ℝ)) * (Real.log ((N₀fn Y + 2 * H₀ : ℕ) : ℝ) + 1)) +
          C_exp * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) + 2 * Real.log ((q₀ ^ k₀ : ℕ) : ℝ) + 96)) / Real.log (Y : ℝ) ≤ α := by
      have hN0_inv : 24 * |t| * (H₀ : ℝ) ^ 2 / (N₀fn Y : ℝ) ≤ 24 * |t| * (H₀ : ℝ) ^ 2 / Real.log (Y : ℝ) := by
        gcongr
      have hlogN0_div : C_pre / ((q₀ ^ k₀ : ℕ) : ℝ) * (Real.log ((N₀fn Y + 2 * H₀ : ℕ) : ℝ) / Real.log (Y : ℝ)) ≤
          (C_pre / ((q₀ ^ k₀ : ℕ) : ℝ) * 2 * Real.sqrt 2) * (Real.log (Y : ℝ)) ^ (-(1 / 2 : ℝ)) := by
        have hC_nn : 0 ≤ C_pre / ((q₀ ^ k₀ : ℕ) : ℝ) := by dsimp [C_pre]; positivity
        calc C_pre / ((q₀ ^ k₀ : ℕ) : ℝ) * (Real.log ((N₀fn Y + 2 * H₀ : ℕ) : ℝ) / Real.log (Y : ℝ))
            ≤ C_pre / ((q₀ ^ k₀ : ℕ) : ℝ) * (2 * Real.sqrt 2 * (Real.log (Y : ℝ)) ^ (1 / 2 : ℝ) / Real.log (Y : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_N0_bd hlog_pos.le) hC_nn
          _ = C_pre / ((q₀ ^ k₀ : ℕ) : ℝ) * (2 * Real.sqrt 2 * ((Real.log (Y : ℝ)) ^ (1 / 2 : ℝ) / Real.log (Y : ℝ))) := by ring
          _ = (C_pre / ((q₀ ^ k₀ : ℕ) : ℝ) * 2 * Real.sqrt 2) * (Real.log (Y : ℝ)) ^ (-(1 / 2 : ℝ)) := by
              rw [hrpow_12]; ring
      calc _ = (24 * |t| * (H₀ : ℝ) ^ 2 / (N₀fn Y : ℝ)) +
              (2 * (H₀ : ℝ) * ((q₀ ^ k₀ : ℕ) : ℝ) + C_pre * C_const) / Real.log (Y : ℝ) +
              C_pre / ((q₀ ^ k₀ : ℕ) : ℝ) * (Real.log ((N₀fn Y + 2 * H₀ : ℕ) : ℝ) / Real.log (Y : ℝ)) +
              (C_pre * C_exp) * ((Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) / Real.log (Y : ℝ)) := by
            dsimp [C_const]; field_simp [hlog_pos.ne']; ring
        _ ≤ (24 * |t| * (H₀ : ℝ) ^ 2 / Real.log (Y : ℝ)) +
              (2 * (H₀ : ℝ) * ((q₀ ^ k₀ : ℕ) : ℝ) + C_pre * C_const) / Real.log (Y : ℝ) +
              (C_pre / ((q₀ ^ k₀ : ℕ) : ℝ) * 2 * Real.sqrt 2) * (Real.log (Y : ℝ)) ^ (-(1 / 2 : ℝ)) +
              (C_pre * C_exp) * (Real.log (Y : ℝ)) ^ (-(3 / 4 : ℝ)) := by
            rw [hrpow_14]; gcongr
        _ ≤ α := hsmall
    have hfin_err := (div_le_iff₀ hlog_pos).mp hdiv_le
    simpa [C_pre, C_exp] using hfin_err
  have hev_L0_lb : ∀ᶠ Y : ℕ in atTop, α * Real.log (Y : ℝ) ≤
      ‖∑ s ∈ Icc (9 * R) (10 * R), (binomCoeff R s : ℂ) * ∑' n : ℕ,
        if n = 0 then (0 : ℂ) else
          if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-(1 + (s : ℝ) / Real.log (Y : ℝ)))) else 0‖ := by
    let L₀ : ℝ → ℂ := fun s => ∑' n : ℕ, if n = 0 then (0 : ℂ) else
      if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-s)) else 0
    have hsum_ratio : Tendsto (fun Y : ℕ =>
        ∑ s ∈ Icc (9 * R) (10 * R), (binomCoeff R s : ℂ) *
          (L₀ (1 + (s : ℝ) / Real.log (Y : ℝ)) / L₀ (1 + 1 / Real.log (Y : ℝ))))
        atTop (𝓝 (∑ s ∈ Icc (9 * R) (10 * R), (binomCoeff R s : ℂ) * (1 / (s : ℂ)))) := by
      refine tendsto_finsetSum _ fun s hs => ?_
      have hs1 : 1 ≤ s := by have := (mem_Icc.mp hs).1; omega
      exact tendsto_const_nhds.mul (L0_ratio_tendsto hs1 hh_norm hh_dist)
    have hlim_real : ∑ s ∈ Icc (9 * R) (10 * R), (binomCoeff R s : ℂ) * (1 / (s : ℂ)) =
        (((∑ s ∈ Icc (9 * R) (10 * R), binomCoeff R s / (s : ℝ) : ℝ) : ℂ)) := by
      push_cast
      refine sum_congr rfl fun s _ => by ring
    rw [hlim_real] at hsum_ratio
    have hlim_norm_ge : (1 / 10 : ℝ) ≤ ‖((∑ s ∈ Icc (9 * R) (10 * R), binomCoeff R s / (s : ℝ) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hge := (binomCoeff_div_sum_eq hR1).2
      rw [← (binomCoeff_div_sum_eq hR1).1] at hge
      exact hge.trans (le_abs_self _)
    have hnorm_tend := hsum_ratio.norm
    have hev_half : ∀ᶠ Y : ℕ in atTop,
        (1 / 20 : ℝ) ≤ ‖∑ s ∈ Icc (9 * R) (10 * R), (binomCoeff R s : ℂ) *
          (L₀ (1 + (s : ℝ) / Real.log (Y : ℝ)) / L₀ (1 + 1 / Real.log (Y : ℝ)))‖ :=
      hnorm_tend.eventually (eventually_ge_nhds (by linarith))
    filter_upwards [hev_half, hev_100] with Y hhalf hY100
    have hL0_nat := L0_norm_bounds hQ1 hq0Q hY100 hh_norm (hh_dist Y)
    have hlogY_gt1 : 1 < Real.log (Y : ℝ) := by
      have h1 : Real.exp 1 < (Y : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (100 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY100
        linarith
      exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < Y))).mpr h1
    have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
    have hL1_ne : L₀ (1 + 1 / Real.log (Y : ℝ)) ≠ 0 := by
      intro h0
      have := hL0_nat.1
      change Real.exp (-(3 * Q + 47)) * Real.log (Y : ℝ) ≤ ‖L₀ (1 + 1 / Real.log (Y : ℝ))‖ at this
      rw [h0, norm_zero] at this
      have hpos : 0 < Real.exp (-(3 * Q + 47)) * Real.log (Y : ℝ) := by positivity
      linarith
    have heq_fac : ∑ s ∈ Icc (9 * R) (10 * R), (binomCoeff R s : ℂ) * L₀ (1 + (s : ℝ) / Real.log (Y : ℝ)) =
        (∑ s ∈ Icc (9 * R) (10 * R), (binomCoeff R s : ℂ) *
          (L₀ (1 + (s : ℝ) / Real.log (Y : ℝ)) / L₀ (1 + 1 / Real.log (Y : ℝ)))) * L₀ (1 + 1 / Real.log (Y : ℝ)) := by
      rw [sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_assoc, div_mul_cancel₀ _ hL1_ne]
    calc α * Real.log (Y : ℝ)
        = (1 / 20 : ℝ) * (Real.exp (-(3 * Q + 47)) * Real.log (Y : ℝ)) := by dsimp [α]; ring
      _ ≤ ‖∑ s ∈ Icc (9 * R) (10 * R), (binomCoeff R s : ℂ) *
            (L₀ (1 + (s : ℝ) / Real.log (Y : ℝ)) / L₀ (1 + 1 / Real.log (Y : ℝ)))‖ *
            ‖L₀ (1 + 1 / Real.log (Y : ℝ))‖ := by
          exact mul_le_mul hhalf hL0_nat.1 (by positivity) (by positivity)
      _ = ‖∑ s ∈ Icc (9 * R) (10 * R), (binomCoeff R s : ℂ) * L₀ (1 + (s : ℝ) / Real.log (Y : ℝ))‖ := by
          rw [← norm_mul, ← heq_fac]
  have hev_all := hev_100.and (hev_Xr100.and (hev_N0_hi.and (hev_err.and hev_L0_lb)))
  obtain ⟨Y, ⟨_, hL2_Y⟩, hY100, hXr100, hN0_hi, hY_err, hL0_lb⟩ := (hfreq_Y.and_eventually hev_all).exists
  have hN0_lo : q₀ ^ k₀ + 2 * H₀ + 2 ≤ N₀fn Y := by dsimp [N₀fn]; omega
  have hL2_Y_hom : ∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, gHom j‖ ^ 2 ≤ 2 * B * Real.log (Y : ℝ) := by
    have heq : ∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, gHom j‖ ^ 2 =
        ∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, gfun j‖ ^ 2 := by
      refine sum_congr rfl fun n _ => ?_
      have hsum_j : ∑ j ∈ Icc 1 n, gHom j = ∑ j ∈ Icc 1 n, gfun j := by
        refine sum_congr rfl fun j hj => ?_
        have hj1 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
        simp [gHom, mkCMulHom, hj1]
      rw [hsum_j]
    rw [heq]; exact hL2_Y
  have hg_tr := good_class_l2_transfer_fin χ₀ hk₀2 hH₀4 hR1 hY100 hN0_lo hN0_hi hXr100 hQ1 hq0Q hB1
    hgHom_norm htilde_norm htilde_cop hh_norm hh_q0 hh_dist hg_fac hL2_Y_hom hR_tail hY_err hL0_lb
  exact hk₀_prop k₀ le_rfl χ₀ hprim tildeχ htilde_norm htilde_cop hg_tr

end
end E67H2

theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R2.H2 :=
  E67H2.main_R2_H2
