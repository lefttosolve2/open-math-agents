import OMAReductions.R_arxiv_2606_03627_R1
import Mathlib

-- Credit: @YevhenDiachenko0, original H3 proof (PR #204832).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afdd6628780f76d77ed2537ad6fed3ab9c8b7a49/proofs/arxiv-2606.03627.R1.H3.lean (via LTS Wiki)
-- LocalSymmetry replaces two analytic bounds by normalized Cauchy-Schwarz.
noncomputable section
open scoped BigOperators
namespace OMA.P_Arxiv260603627R1H3
open OMA.S_arxiv_2606_03627

lemma norm_character {p : ℕ} (t : ZMod p) : ‖character t‖ = 1 := by
  unfold character
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t.val : ℂ) / (p : ℂ) =
      ((2 * Real.pi * t.val / p : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma card_sq_eq_le_two {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (Finset.univ.filter (fun z : ZMod p => z ^ 2 = c)).card ≤ 2 := by
  by_cases h : ∃ z0 : ZMod p, z0 ^ 2 = c
  · obtain ⟨z0, hz0⟩ := h
    calc (Finset.univ.filter (fun z : ZMod p => z ^ 2 = c)).card
        ≤ ({z0, -z0} : Finset (ZMod p)).card := by
          apply Finset.card_le_card
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          have : z ^ 2 = z0 ^ 2 := by rw [hz, hz0]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h1 | h1 <;> simp [h1]
      _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  · simp only [not_exists] at h
    have : (Finset.univ.filter (fun z : ZMod p => z ^ 2 = c)) = ∅ := by
      ext z
      simp [h z]
    rw [this]
    simp

lemma card_sphere_le {p : ℕ} [NeZero p] [Fact p.Prime] (j : ZMod p) :
    ((sphere j).card : ℝ) ≤ 2 * (p : ℝ) ^ 3 := by
  have h := Finset.card_le_mul_card_image (sphere j) 2
    (f := fun y : VectorSpace p => (y 0, y 1, y 2)) ?_
  · have h2 : ((sphere j).image (fun y : VectorSpace p => (y 0, y 1, y 2))).card ≤ p ^ 3 := by
      calc _ ≤ (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).card := Finset.card_le_univ _
        _ = p ^ 3 := by simp [Finset.card_univ, ZMod.card]; ring
    have : (sphere j).card ≤ 2 * p ^ 3 := h.trans (Nat.mul_le_mul_left 2 h2)
    exact_mod_cast this
  · intro w _
    calc ((sphere j).filter (fun y : VectorSpace p => (y 0, y 1, y 2) = w)).card
        ≤ (Finset.univ.filter
            (fun z : ZMod p => z ^ 2 = j - (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2))).card := by
          apply Finset.card_le_card_of_injOn (fun y => y 3)
          · intro y hy
            simp only [Finset.coe_filter, sphere, Finset.mem_filter, Finset.mem_univ, true_and,
              Set.mem_setOf_eq] at hy ⊢
            obtain ⟨hy1, hy2⟩ := hy
            rw [Fin.sum_univ_four] at hy1
            rw [← hy2]
            linear_combination hy1
          · intro y hy y' hy' h
            simp only [Finset.coe_filter, sphere, Finset.mem_filter, Finset.mem_univ, true_and,
              Set.mem_setOf_eq] at hy hy'
            have e := hy.2.trans hy'.2.symm
            simp only [Prod.mk.injEq] at e
            funext i
            fin_cases i
            · exact e.1
            · exact e.2.1
            · exact e.2.2
            · exact h
      _ ≤ 2 := card_sq_eq_le_two _

lemma mem_sphere_one {p : ℕ} [NeZero p] [Fact p.Prime] :
    (![0, 0, 0, 1] : VectorSpace p) ∈ sphere (1 : ZMod p) := by
  simp [sphere, Fin.sum_univ_four]

lemma one_le_card_sphere {p : ℕ} [NeZero p] [Fact p.Prime] :
    (1 : ℝ) ≤ ((sphere (1 : ZMod p)).card : ℝ) := by
  have : 0 < (sphere (1 : ZMod p)).card := Finset.card_pos.mpr ⟨_, mem_sphere_one⟩
  exact_mod_cast this

lemma knapp {p : ℕ} [NeZero p] [Fact p.Prime] (N : ℕ) (hN : N ≤ p ^ 3) :
    ∃ E : Finset (VectorSpace p), E.card = N ∧ ∃ f : VectorSpace p → ℂ,
      ∑ x ∈ E, ‖extension (1 : ZMod p) f x‖ ^ 2 =
        N * ((p : ℝ) / (sphere (1 : ZMod p)).card) ^ 2 ∧
      ∑ y ∈ sphere (1 : ZMod p), ‖f y‖ ^ 2 = p := by
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  let V : Finset (VectorSpace p) := Finset.univ.filter (fun x => x 0 + a * x 1 + b * x 2 = 0)
  have hV : p ^ 3 ≤ V.card := by
    let g : ZMod p × ZMod p × ZMod p → VectorSpace p :=
      fun u => ![-(a * u.1) - b * u.2.1, u.1, u.2.1, u.2.2]
    have hg : Function.Injective g := by
      intro u u' h
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      simp [g] at h1 h2 h3
      exact Prod.ext h1 (Prod.ext h2 h3)
    calc p ^ 3 = (Finset.univ.image g).card := by
          rw [Finset.card_image_of_injective _ hg]
          simp [Finset.card_univ, ZMod.card]
          ring
      _ ≤ V.card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
          obtain ⟨u, rfl⟩ := hx
          simp [V, g]
          ring
  obtain ⟨E, hEV, hEcard⟩ := Finset.exists_subset_card_eq (hN.trans hV)
  let T : Finset (VectorSpace p) := Finset.univ.image (fun t : ZMod p => ![t, t * a, t * b, 1])
  have hTinj : Function.Injective (fun t : ZMod p => (![t, t * a, t * b, 1] : VectorSpace p)) := by
    intro t t' h
    simpa using congrFun h 0
  have hTcard : T.card = p := by
    rw [Finset.card_image_of_injective _ hTinj]
    simp [ZMod.card]
  have hTS : T ⊆ sphere 1 := by
    intro y hy
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨t, rfl⟩ := hy
    simp only [sphere, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_four]
    simp
    linear_combination t ^ 2 * hab
  let f : VectorSpace p → ℂ := fun y => if y ∈ T then 1 else 0
  refine ⟨E, hEcard, f, ?_, ?_⟩
  · have hext : ∀ x ∈ E, ‖extension 1 f x‖ = (p : ℝ) / (sphere (1 : ZMod p)).card := by
      intro x hx
      have hxV := hEV hx
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hxV
      unfold extension
      have hsum : ∑ y ∈ sphere (1 : ZMod p), f y * character (∑ i, x i * y i) =
          (p : ℂ) * character (x 3) := by
        rw [← Finset.sum_subset hTS (by intro y _ hy; simp [f, hy])]
        rw [Finset.sum_image (fun t _ t' _ h => hTinj h)]
        have : ∀ t : ZMod p, f ![t, t * a, t * b, 1] *
            character (∑ i, x i * (![t, t * a, t * b, 1] : VectorSpace p) i) = character (x 3) := by
          intro t
          have hmem : (![t, t * a, t * b, 1] : VectorSpace p) ∈ T :=
            Finset.mem_image_of_mem _ (Finset.mem_univ t)
          simp only [f, hmem, if_true, one_mul]
          congr 1
          rw [Fin.sum_univ_four]
          simp
          linear_combination t * hxV
        simp only [this, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [hsum, norm_div, norm_mul, norm_character]
      simp
    rw [Finset.sum_congr rfl (fun x hx => by rw [hext x hx]), Finset.sum_const, hEcard,
      nsmul_eq_mul]
  · have : ∀ y ∈ sphere (1 : ZMod p), ‖f y‖ ^ 2 = if y ∈ T then 1 else 0 := by
      intro y _
      by_cases hy : y ∈ T <;> simp [f, hy]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS]
    simp [hTcard]

lemma restriction_of_card {p : ℕ} [NeZero p] (j : ZMod p) (E : Finset (VectorSpace p))
    (f : VectorSpace p → ℂ) (B : ℝ) (hB : 0 ≤ B) (hE : (E.card : ℝ) ≤ B ^ 2) :
    Real.sqrt (∑ x ∈ E, ‖extension j f x‖ ^ 2) ≤
      B * Real.sqrt ((∑ y ∈ sphere j, ‖f y‖ ^ 2) / (sphere j).card) := by
  classical
  by_cases empty : sphere j = ∅
  · simp [extension, empty]
  have hs : 0 < ((sphere j).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  let Q := ∑ y ∈ sphere j, ‖f y‖ ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have point (x : VectorSpace p) : ‖extension j f x‖ ^ 2 ≤ Q / (sphere j).card := by
    unfold extension
    rw [norm_div, Complex.norm_natCast, div_pow, sq ((sphere j).card : ℝ), ← div_div]
    apply div_le_div_of_nonneg_right _ hs.le
    apply (div_le_iff₀ hs).mpr
    have tri := norm_sum_le (sphere j) (fun y => f y * character (∑ i, x i * y i))
    simp only [norm_mul, norm_character, mul_one] at tri
    apply (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans
    simpa [Q] using (Finset.sum_mul_sq_le_sq_mul_sq (sphere j) (fun y => ‖f y‖) (fun _ => (1 : ℝ)))
  rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (sq_nonneg B)]
  apply Real.sqrt_le_sqrt
  exact (Finset.sum_le_sum (fun x _ => point x)).trans (by
    simpa [Q, nsmul_eq_mul] using mul_le_mul_of_nonneg_right hE (div_nonneg hQ hs.le))

lemma valid_four {p : ℕ} [NeZero p] [Fact p.Prime] (theta : ℝ) (ht : theta ≤ 4) :
    (4 : ℝ) ∈ {l : ℝ | 0 ≤ l ∧ ∀ E : Finset (VectorSpace p),
      0 < E.card → (E.card : ℝ) ≤ (p : ℝ) ^ theta →
      ∀ f : VectorSpace p → ℂ,
        Real.sqrt (∑ x ∈ E, ‖extension (1 : ZMod p) f x‖ ^ 2) ≤
          (p : ℝ) ^ l * Real.sqrt ((∑ y ∈ sphere (1 : ZMod p), ‖f y‖ ^ 2) /
            ((sphere (1 : ZMod p)).card : ℝ))} := by
  refine ⟨by norm_num, fun E _ hE f => ?_⟩
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  apply restriction_of_card _ _ _ _ (by positivity)
  rw [sq, ← Real.rpow_add (by linarith : (0 : ℝ) < p)]
  exact hE.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))


theorem h3 : OMA.R_arxiv_2606_03627_R1.H3 := by
  intro e he
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → (4 : ℝ) ≤ (p : ℝ) ^ e := by
    have h := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually_ge_atTop 4)
    exact ⟨N, fun p hp => hN p hp⟩
  refine ⟨p₀, fun p hp => ?_⟩
  have := Fact.mk hp
  intro hgt hge theta ht0 ht4
  have hP3 : (3 : ℝ) ≤ p := by exact_mod_cast hgt
  have hP0 : (0 : ℝ) < p := by linarith
  have hP1 : (1 : ℝ) < p := by linarith
  have hPe : (4 : ℝ) ≤ (p : ℝ) ^ e := hp₀ p hge
  have hloc : flatExponent theta - e / 2 ≤ localizedExponent (1 : ZMod p) theta := by
    unfold localizedExponent
    apply le_csInf ⟨4, valid_four theta ht4⟩
    rintro l ⟨hl0, hl⟩
    by_contra hlt
    rw [not_le] at hlt
    have hs1 := one_le_card_sphere (p := p)
    have hs2 := card_sphere_le (p := p) (1 : ZMod p)
    set s : ℝ := ((sphere (1 : ZMod p)).card : ℝ) with hs
    set X : ℝ := (p : ℝ) ^ l with hX
    have hX0 : 0 < X := Real.rpow_pos_of_pos hP0 l
    -- the consequence of the estimate on a Knapp configuration of N points
    have key : ∀ N : ℕ, 0 < N → N ≤ p ^ 3 → (N : ℝ) ≤ (p : ℝ) ^ theta →
        (N : ℝ) ≤ 2 * X ^ 2 * (p : ℝ) ^ 2 := by
      intro N hN0 hN3 hNt
      obtain ⟨E, hEc, f, hsumE, hsumf⟩ := knapp N hN3
      have h := hl E (by rw [hEc]; exact hN0) (by rw [hEc]; exact hNt) f
      rw [hsumE, hsumf] at h
      have hA : 0 ≤ (N : ℝ) * ((p : ℝ) / s) ^ 2 := by positivity
      have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h
      rw [Real.mul_self_sqrt hA] at h2
      have h3 : X * Real.sqrt ((p : ℝ) / s) * (X * Real.sqrt ((p : ℝ) / s)) =
          X ^ 2 * ((p : ℝ) / s) := by
        rw [show X * Real.sqrt ((p : ℝ) / s) * (X * Real.sqrt ((p : ℝ) / s)) =
          X ^ 2 * (Real.sqrt ((p : ℝ) / s) * Real.sqrt ((p : ℝ) / s)) by ring,
          Real.mul_self_sqrt (by positivity)]
      rw [h3] at h2
      have hs0 : 0 < s := by linarith
      have h4 : (N : ℝ) * p ≤ X ^ 2 * s := by
        have h5 : (N : ℝ) * ((p : ℝ) / s) ^ 2 * (s ^ 2 / p) ≤ X ^ 2 * ((p : ℝ) / s) * (s ^ 2 / p) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        have e1 : (N : ℝ) * ((p : ℝ) / s) ^ 2 * (s ^ 2 / p) = N * p := by
          field_simp
        have e2 : X ^ 2 * ((p : ℝ) / s) * (s ^ 2 / p) = X ^ 2 * s := by
          field_simp
        linarith
      have h6 : (N : ℝ) * p ≤ X ^ 2 * (2 * (p : ℝ) ^ 3) :=
        h4.trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
      have h7 : (N : ℝ) * p ≤ (2 * X ^ 2 * (p : ℝ) ^ 2) * p := by nlinarith
      exact le_of_mul_le_mul_right h7 hP0
    have hpow : X ^ 2 * (p : ℝ) ^ 2 * (p : ℝ) ^ e = (p : ℝ) ^ (2 * l + 2 + e) := by
      rw [show 2 * l + 2 + e = l + l + (2 : ℝ) + e by ring, Real.rpow_add hP0,
        Real.rpow_add hP0, Real.rpow_add hP0, Real.rpow_two, hX]
      ring
    have hXP : 0 < X ^ 2 * (p : ℝ) ^ 2 := by positivity
    by_cases h3 : theta ≤ 3
    · -- flatExponent theta = (theta - 2) / 2 and theta > 2
      have hflat : flatExponent theta ≤ max ((theta - 2) / 2) 0 := min_le_left _ _
      have ht2 : 2 < theta := by
        by_contra h2
        rw [not_lt] at h2
        have : max ((theta - 2) / 2) 0 = 0 := max_eq_right (by linarith)
        linarith
      have hmax : max ((theta - 2) / 2) 0 = (theta - 2) / 2 := max_eq_left (by linarith)
      rw [hmax] at hflat
      have hlt2 : 2 * l + 2 + e < theta := by linarith
      have hrp : (p : ℝ) ^ (2 * l + 2 + e) < (p : ℝ) ^ theta :=
        Real.rpow_lt_rpow_of_exponent_lt hP1 hlt2
      have hPt2 : (p : ℝ) ^ (2 : ℝ) ≤ (p : ℝ) ^ theta :=
        Real.rpow_le_rpow_of_exponent_le hP1.le ht2.le
      rw [Real.rpow_two] at hPt2
      have hPt3 : (p : ℝ) ^ theta ≤ (p : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hP1.le h3
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hPt3
      set N := ⌊(p : ℝ) ^ theta⌋₊ with hN
      have hN0 : 0 < N := Nat.floor_pos.mpr (by nlinarith)
      have hN3 : N ≤ p ^ 3 := Nat.floor_le_of_le (by exact_mod_cast hPt3)
      have hNt : (N : ℝ) ≤ (p : ℝ) ^ theta := Nat.floor_le (by positivity)
      have hNl : (p : ℝ) ^ theta < N + 1 := Nat.lt_floor_add_one _
      have hk := key N hN0 hN3 hNt
      have h9 : (9 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      nlinarith
    · rw [not_le] at h3
      have hflat : flatExponent theta = 1 / 2 := by
        unfold flatExponent
        rw [max_eq_left (by linarith)]
        exact min_eq_right (by linarith)
      have hlt2 : 2 * l + 2 + e < 3 := by linarith
      have hrp : (p : ℝ) ^ (2 * l + 2 + e) < (p : ℝ) ^ (3 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hP1 hlt2
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hrp
      have hPt3 : (p : ℝ) ^ (3 : ℝ) ≤ (p : ℝ) ^ theta :=
        Real.rpow_le_rpow_of_exponent_le hP1.le h3.le
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hPt3
      have hk := key (p ^ 3) (by positivity) le_rfl (by push_cast; exact hPt3)
      push_cast at hk
      nlinarith
  have hworst : localizedExponent (1 : ZMod p) theta ≤ worstExponent p theta := by
    unfold worstExponent
    apply le_csSup
    · refine (Set.finite_range (fun j : ZMod p => localizedExponent j theta)).bddAbove.mono ?_
      rintro l ⟨j, -, rfl⟩
      exact ⟨j, rfl⟩
    · exact ⟨1, one_ne_zero, rfl⟩
  linarith

end OMA.P_Arxiv260603627R1H3

theorem OMA.solution : OMA.R_arxiv_2606_03627_R1.H3 :=
  OMA.P_Arxiv260603627R1H3.h3
