import OMAStatements.S_mo_428329
import Mathlib

open Polynomial

theorem OMA.aux_iter_mo_428329 (g : ℂ[X]) (a b : ℂ) (k : ℕ) :
    derivative^[k] (g.comp (C a * X + C b)) =
      C (a ^ k) * (derivative^[k] g).comp (C a * X + C b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', derivative_C_mul,
      derivative_comp]
    simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, pow_succ, map_mul]
    ring

theorem OMA.aux_vanish_mo_428329 (g : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) (k : ℕ)
    (hk : g.coeff k = 0) : (derivative^[k] (g.comp (C a * X + C b))).eval (-b / a) = 0 := by
  rw [OMA.aux_iter_mo_428329, eval_mul, eval_C, eval_comp]
  have : eval (-b / a) (C a * X + C b) = 0 := by
    simp only [eval_add, eval_mul, eval_C, eval_X]
    field_simp
    ring
  rw [this, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, hk, smul_zero,
    mul_zero]

theorem OMA.aux_count_mo_428329 (c : ℕ → ℂ)
    (h : ((Finset.Icc 1 9).filter (fun k => c k ≠ 0)).card ≤ 3)
    (hp : ∀ i ∈ Finset.Icc 5 9, ∀ j ∈ Finset.Icc 5 9, i ≠ j → ¬ (c i = 0 ∧ c j = 0)) : False := by
  classical
  have h1 : ((Finset.Icc 5 9).filter (fun k => c k = 0)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro i hi j hj
    by_contra hij
    exact hp i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij
      ⟨(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2⟩
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 5 9)
    (p := fun k => c k = 0)
  have h3 : (Finset.Icc 5 9).card = 5 := by simp
  have h4 : ((Finset.Icc 5 9).filter (fun k => ¬ c k = 0)).card ≤
      ((Finset.Icc 1 9).filter (fun k => c k ≠ 0)).card := by
    apply Finset.card_le_card
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨?_, hk.2⟩
    have := Finset.mem_Icc.1 hk.1
    exact Finset.mem_Icc.2 ⟨by omega, this.2⟩
  omega

theorem OMA.solution : type_of% @OMA.S_mo_428329.main := by
  intro H
  let f0 : ℂ[X] := X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5
  have hf0 : f0.natDegree = 10 := by
    simp only [f0]
    compute_degree!
  obtain ⟨g, y, hmon, hdeg, hcard, hy⟩ := H f0 hf0
  -- y is integral over ℂ[X]
  have hint : IsIntegral ℂ[X] y := by
    refine ⟨g.map (algebraMap ℂ ℂ[X]) - Polynomial.C f0, ?_, ?_⟩
    · apply Monic.sub_of_left (hmon.map _)
      rw [degree_map, degree_eq_natDegree hmon.ne_zero, hdeg]
      exact (degree_C_le).trans_lt (by exact_mod_cast (by norm_num : (0 : ℕ) < 10))
    · rw [← aeval_def, map_sub, aeval_map_algebraMap, hy, aeval_C, sub_self]
  obtain ⟨p, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := RatFunc ℂ)).1 hint
  have hcomp : g.comp p = f0 := by
    apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
    rw [← hy, comp_eq_aeval, aeval_algebraMap_apply]
  have hpdeg : p.natDegree = 1 := by
    have := congrArg natDegree hcomp
    rw [natDegree_comp, hdeg, hf0] at this
    omega
  set a := p.coeff 1 with ha_def
  set b := p.coeff 0 with hb_def
  have hp : p = C a * X + C b := eq_X_add_C_of_natDegree_le_one (le_of_eq hpdeg)
  have ha : a ≠ 0 := by
    have : p.leadingCoeff ≠ 0 := by
      intro h0
      rw [leadingCoeff_eq_zero] at h0
      rw [h0] at hpdeg
      simp at hpdeg
    rwa [leadingCoeff, hpdeg] at this
  set e := -b / a with he
  have hz : ∀ k, g.coeff k = 0 → (derivative^[k] f0).eval e = 0 := by
    intro k hk
    rw [← hcomp, hp]
    exact OMA.aux_vanish_mo_428329 g a b ha k hk
  have d5 : (derivative^[5] f0).eval e = 30240*e^5 + 6720*e^3 + 2520*e^2 + 720*e + 120 := by
    simp only [f0, iterate_map_add, iterate_derivative_X_pow_eq_C_mul, eval_add, eval_mul,
      eval_C, eval_pow, eval_X]
    norm_num [Nat.descFactorial]
    try ring
  have d6 : (derivative^[6] f0).eval e = 151200*e^4 + 20160*e^2 + 5040*e + 720 := by
    simp only [f0, iterate_map_add, iterate_derivative_X_pow_eq_C_mul, eval_add, eval_mul,
      eval_C, eval_pow, eval_X]
    norm_num [Nat.descFactorial]
    try ring
  have d7 : (derivative^[7] f0).eval e = 604800*e^3 + 40320*e + 5040 := by
    simp only [f0, iterate_map_add, iterate_derivative_X_pow_eq_C_mul, eval_add, eval_mul,
      eval_C, eval_pow, eval_X]
    norm_num [Nat.descFactorial]
    try ring
  have d8 : (derivative^[8] f0).eval e = 1814400*e^2 + 40320 := by
    simp only [f0, iterate_map_add, iterate_derivative_X_pow_eq_C_mul, eval_add, eval_mul,
      eval_C, eval_pow, eval_X]
    norm_num [Nat.descFactorial]
    try ring
  have d9 : (derivative^[9] f0).eval e = 3628800*e := by
    simp only [f0, iterate_map_add, iterate_derivative_X_pow_eq_C_mul, eval_add, eval_mul,
      eval_C, eval_pow, eval_X]
    norm_num [Nat.descFactorial]
    try ring
  have p56 : ¬ (g.coeff 5 = 0 ∧ g.coeff 6 = 0) := by
    rintro ⟨hi, hj⟩
    have h1 := hz 5 hi
    have h2 := hz 6 hj
    rw [d5] at h1
    rw [d6] at h2
    have : (1 : ℂ) = 0 := by linear_combination (((-681527:ℂ)/6538992)*e^3 + ((175189:ℂ)/2179664)*e^2 + ((-3723139:ℂ)/98084880)*e^1 + ((1609951:ℂ)/196169760)) * h1 + (((681527:ℂ)/32694960)*e^4 + ((-175189:ℂ)/10898320)*e^3 + ((555821:ℂ)/58850928)*e^2 + ((-265223:ℂ)/130779840)*e^1 + ((24797:ℂ)/1177018560)) * h2
    exact one_ne_zero this
  have p57 : ¬ (g.coeff 5 = 0 ∧ g.coeff 7 = 0) := by
    rintro ⟨hi, hj⟩
    have h1 := hz 5 hi
    have h2 := hz 7 hj
    rw [d5] at h1
    rw [d7] at h2
    have : (1 : ℂ) = 0 := by linear_combination (((8120704:ℂ)/56035887)*e^2 + ((-1892558:ℂ)/56035887)*e^1 + ((8867944:ℂ)/840538305)) * h1 + (((-2030176:ℂ)/280179435)*e^4 + ((946279:ℂ)/560358870)*e^3 + ((-4172438:ℂ)/2521614915)*e^2 + ((-1415947:ℂ)/5043229830)*e^1 + ((-2981533:ℂ)/56484174096)) * h2
    exact one_ne_zero this
  have p58 : ¬ (g.coeff 5 = 0 ∧ g.coeff 8 = 0) := by
    rintro ⟨hi, hj⟩
    have h1 := hz 5 hi
    have h2 := hz 8 hj
    rw [d5] at h1
    rw [d8] at h2
    have : (1 : ℂ) = 0 := by linear_combination (((-1525:ℂ)/30512)*e^1 + ((125:ℂ)/22884)) * h1 + (((305:ℂ)/366144)*e^4 + ((-25:ℂ)/274608)*e^3 + ((61:ℂ)/366144)*e^2 + ((25:ℂ)/488192)*e^1 + ((73:ℂ)/8543360)) * h2
    exact one_ne_zero this
  have p59 : ¬ (g.coeff 5 = 0 ∧ g.coeff 9 = 0) := by
    rintro ⟨hi, hj⟩
    have h1 := hz 5 hi
    have h2 := hz 9 hj
    rw [d5] at h1
    rw [d9] at h2
    have : (1 : ℂ) = 0 := by linear_combination (((1:ℂ)/120)) * h1 + (((-1:ℂ)/14400)*e^4 + ((-1:ℂ)/64800)*e^2 + ((-1:ℂ)/172800)*e^1 + ((-1:ℂ)/604800)) * h2
    exact one_ne_zero this
  have p67 : ¬ (g.coeff 6 = 0 ∧ g.coeff 7 = 0) := by
    rintro ⟨hi, hj⟩
    have h1 := hz 6 hi
    have h2 := hz 7 hj
    rw [d6] at h1
    rw [d7] at h2
    have : (1 : ℂ) = 0 := by linear_combination (((12782:ℂ)/723159)*e^2 + ((-3304:ℂ)/723159)*e^1 + ((17672:ℂ)/10847385)) * h1 + (((-6391:ℂ)/1446318)*e^3 + ((826:ℂ)/723159)*e^2 + ((-15227:ℂ)/21694770)*e^1 + ((-5957:ℂ)/173558160)) * h2
    exact one_ne_zero this
  have p68 : ¬ (g.coeff 6 = 0 ∧ g.coeff 8 = 0) := by
    rintro ⟨hi, hj⟩
    have h1 := hz 6 hi
    have h2 := hz 8 hj
    rw [d6] at h1
    rw [d8] at h2
    have : (1 : ℂ) = 0 := by linear_combination (((-567:ℂ)/77024)*e^1 + ((39:ℂ)/77024)) * h1 + (((189:ℂ)/308096)*e^3 + ((-13:ℂ)/308096)*e^2 + ((21:ℂ)/308096)*e^1 + ((437:ℂ)/27728640)) * h2
    exact one_ne_zero this
  have p69 : ¬ (g.coeff 6 = 0 ∧ g.coeff 9 = 0) := by
    rintro ⟨hi, hj⟩
    have h1 := hz 6 hi
    have h2 := hz 9 hj
    rw [d6] at h1
    rw [d9] at h2
    have : (1 : ℂ) = 0 := by linear_combination (((1:ℂ)/720)) * h1 + (((-1:ℂ)/17280)*e^3 + ((-1:ℂ)/129600)*e^1 + ((-1:ℂ)/518400)) * h2
    exact one_ne_zero this
  have p78 : ¬ (g.coeff 7 = 0 ∧ g.coeff 8 = 0) := by
    rintro ⟨hi, hj⟩
    have h1 := hz 7 hi
    have h2 := hz 8 hj
    rw [d7] at h1
    rw [d8] at h2
    have : (1 : ℂ) = 0 := by linear_combination (((-3:ℂ)/4627)*e^1 + ((9:ℂ)/74032)) * h1 + (((1:ℂ)/4627)*e^2 + ((-3:ℂ)/74032)*e^1 + ((2:ℂ)/208215)) * h2
    exact one_ne_zero this
  have p79 : ¬ (g.coeff 7 = 0 ∧ g.coeff 9 = 0) := by
    rintro ⟨hi, hj⟩
    have h1 := hz 7 hi
    have h2 := hz 9 hj
    rw [d7] at h1
    rw [d9] at h2
    have : (1 : ℂ) = 0 := by linear_combination (((1:ℂ)/5040)) * h1 + (((-1:ℂ)/30240)*e^2 + ((-1:ℂ)/453600)) * h2
    exact one_ne_zero this
  have p89 : ¬ (g.coeff 8 = 0 ∧ g.coeff 9 = 0) := by
    rintro ⟨hi, hj⟩
    have h1 := hz 8 hi
    have h2 := hz 9 hj
    rw [d8] at h1
    rw [d9] at h2
    have : (1 : ℂ) = 0 := by linear_combination (((1:ℂ)/40320)) * h1 + (((-1:ℂ)/80640)*e^1) * h2
    exact one_ne_zero this
  apply OMA.aux_count_mo_428329 g.coeff hcard
  intro i hi j hj hij
  simp only [Finset.mem_Icc] at hi hj
  obtain ⟨hi1, hi2⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | skip
  all_goals first
    | exact p56 | exact p57 | exact p58 | exact p59 | exact p67 | exact p68 | exact p69
    | exact p78 | exact p79 | exact p89
    | exact fun h => p56 ⟨h.2, h.1⟩ | exact fun h => p57 ⟨h.2, h.1⟩
    | exact fun h => p58 ⟨h.2, h.1⟩ | exact fun h => p59 ⟨h.2, h.1⟩
    | exact fun h => p67 ⟨h.2, h.1⟩ | exact fun h => p68 ⟨h.2, h.1⟩
    | exact fun h => p69 ⟨h.2, h.1⟩ | exact fun h => p78 ⟨h.2, h.1⟩
    | exact fun h => p79 ⟨h.2, h.1⟩ | exact fun h => p89 ⟨h.2, h.1⟩
