import OMAStatements.S_mo_514984

namespace OMA.X_mo_514984
open OMA.S_mo_514984 Polynomial

abbrev D := DualNumber ℚ[X]

noncomputable def img : Fin 2 → D := fun i =>
  if i = 0 then DualNumber.eps else TrivSqZeroExt.inl X

noncomputable def pi : Poly →ₐ[ℚ] D := MvPolynomial.aeval img

lemma pi_monomial (s : Fin 2 →₀ ℕ) (a : ℚ) :
    pi (MvPolynomial.monomial s a) =
      TrivSqZeroExt.inl (C a) * DualNumber.eps ^ s 0 * TrivSqZeroExt.inl (X ^ s 1) := by
  simp [pi, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, img, mul_assoc]
  rfl

lemma eps_pow_fst (n : ℕ) : (DualNumber.eps ^ n : D).fst = if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · simp
  · simp [TrivSqZeroExt.fst_pow]

lemma eps_pow_snd (n : ℕ) : (DualNumber.eps ^ n : D).snd = if n = 1 then 1 else 0 := by
  rcases n with _ | _ | n
  · simp
  · simp
  · rw [pow_succ, pow_succ, mul_assoc, DualNumber.eps_mul_eps]; simp

lemma fin2_finsupp_eq (s t : Fin 2 →₀ ℕ) : s = t ↔ s 0 = t 0 ∧ s 1 = t 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]

lemma mono_fst (s : Fin 2 →₀ ℕ) (a : ℚ) :
    (TrivSqZeroExt.inl (C a) * DualNumber.eps ^ s 0 * TrivSqZeroExt.inl (X ^ s 1) : D).fst =
      if s 0 = 0 then C a * X ^ s 1 else 0 := by
  simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, eps_pow_fst]
  split_ifs <;> simp

lemma mono_snd (s : Fin 2 →₀ ℕ) (a : ℚ) :
    (TrivSqZeroExt.inl (C a) * DualNumber.eps ^ s 0 * TrivSqZeroExt.inl (X ^ s 1) : D).snd =
      if s 0 = 1 then C a * X ^ s 1 else 0 := by
  simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, eps_pow_fst, eps_pow_snd, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  split_ifs <;> simp_all

lemma link (F : Poly) (j : ℕ) :
    (pi F).fst.coeff j = F.coeff (Finsupp.single 1 j) ∧
    (pi F).snd.coeff j = F.coeff (Finsupp.single 0 1 + Finsupp.single 1 j) := by
  induction F using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pi_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, mono_fst, mono_snd]
    constructor
    · by_cases h : s = Finsupp.single 1 j
      · subst h; simp
      · rw [if_neg h]
        have : ¬ (s 0 = 0 ∧ s 1 = j) := fun hh => h ((fin2_finsupp_eq _ _).2 (by simpa using hh))
        split_ifs with h0
        · rw [coeff_C_mul, coeff_X_pow]; split_ifs with h1 <;> simp_all
        · simp
    · by_cases h : s = Finsupp.single 0 1 + Finsupp.single 1 j
      · subst h; simp
      · rw [if_neg h]
        have : ¬ (s 0 = 1 ∧ s 1 = j) := fun hh => h ((fin2_finsupp_eq _ _).2 (by simpa using hh))
        split_ifs with h0
        · rw [coeff_C_mul, coeff_X_pow]; split_ifs with h1 <;> simp_all
        · simp
  | add p q hp hq =>
    simp [hp.1, hp.2, hq.1, hq.2]


noncomputable def NP (g : ℕ → ℚ) (m : ℕ) : ℚ[X] := ∑ r ∈ Finset.Ico 1 m, C (g r) * X ^ (r + 1)

lemma NP_eq (g : ℕ → ℚ) (m : ℕ) : ∃ Q : ℚ[X], NP g m = X ^ 2 * Q := by
  refine ⟨∑ r ∈ Finset.Ico 1 m, C (g r) * X ^ (r - 1), ?_⟩
  rw [NP, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have : 1 ≤ r := (Finset.mem_Ico.1 hr).1
  rw [show r + 1 = 2 + (r - 1) by omega, pow_add]
  ring

lemma pi_nonlinear (g : ℕ → ℚ) (m : ℕ) (T : Poly) :
    pi (nonlinear g m T) = aeval (pi T) (NP g m) := by
  simp [nonlinear, NP, map_sum, ← MvPolynomial.algebraMap_eq]

lemma pi_iter (g : ℕ → ℚ) (m : ℕ) (W : Poly) : ∀ k : ℕ,
    pi ((fun f : Poly => W - nonlinear g m f)^[k] 0) =
      (fun x : D => pi W - aeval x (NP g m))^[k] 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_sub, pi_nonlinear, ih]

lemma aeval_inl (a : ℚ[X]) (P : ℚ[X]) :
    aeval (TrivSqZeroExt.inl a : D) P = TrivSqZeroExt.inl (aeval a P) := by
  have := Polynomial.aeval_algHom_apply (TrivSqZeroExt.inlAlgHom ℚ ℚ[X] ℚ[X]) a P
  simpa using this

lemma pi_W (g : ℕ → ℚ) (m : ℕ) :
    pi (MvPolynomial.X 0 + nonlinear g m (MvPolynomial.X 0) + MvPolynomial.X 1 +
      nonlinear g m (MvPolynomial.X 1)) =
      TrivSqZeroExt.inl (X + NP g m) + TrivSqZeroExt.inr 1 := by
  obtain ⟨Q, hQ⟩ := NP_eq g m
  have h0 : pi (MvPolynomial.X 0) = DualNumber.eps := by simp [pi, img]
  have h1 : pi (MvPolynomial.X 1) = TrivSqZeroExt.inl X := by simp [pi, img]
  rw [map_add, map_add, map_add, pi_nonlinear, pi_nonlinear, h0, h1, aeval_inl, hQ]
  simp only [map_mul, map_pow, aeval_X, DualNumber.eps_pow_two, zero_mul, add_zero]
  rw [← hQ, aeval_X_left_apply, TrivSqZeroExt.inl_add]
  rw [DualNumber.inr_eq_smul_eps, one_smul, hQ]
  abel

lemma aeval_split (P : ℚ[X]) (x : D) :
    aeval x P = TrivSqZeroExt.inl (aeval x.fst P) +
      TrivSqZeroExt.inr (aeval x.fst (derivative P) * x.snd) := by
  conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x]
  rw [aeval_add_of_sq_eq_zero, aeval_inl, aeval_inl, TrivSqZeroExt.inl_mul_inr, smul_eq_mul]
  rw [pow_two, TrivSqZeroExt.inr_mul_inr]

lemma step_fst (g : ℕ → ℚ) (m : ℕ) (x : D) :
    (TrivSqZeroExt.inl (X + NP g m) + TrivSqZeroExt.inr 1 - aeval x (NP g m) : D).fst =
      X + NP g m - aeval x.fst (NP g m) := by
  rw [aeval_split]; simp

lemma step_snd (g : ℕ → ℚ) (m : ℕ) (x : D) :
    (TrivSqZeroExt.inl (X + NP g m) + TrivSqZeroExt.inr 1 - aeval x (NP g m) : D).snd =
      1 - aeval x.fst (derivative (NP g m)) * x.snd := by
  rw [aeval_split]; simp

lemma sub_dvd_aeval (P y z : ℚ[X]) : y - z ∣ aeval y P - aeval z P := by
  simpa [aeval_def, eval₂_eq_eval_map] using sub_dvd_eval_sub y z (P.map (algebraMap ℚ ℚ[X]))

lemma key1 (Q y z : ℚ[X]) (hy : X ∣ y) (hz : X ∣ z) :
    X * (y - z) ∣ aeval y (X ^ 2 * Q) - aeval z (X ^ 2 * Q) := by
  obtain ⟨t, ht⟩ := sub_dvd_aeval Q y z
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨b, rfl⟩ := hz
  simp only [map_mul, map_pow, aeval_X]
  exact ⟨(a + b) * aeval (X * a) Q + X * b ^ 2 * t, by linear_combination (X * b) ^ 2 * ht⟩

lemma X_dvd_deriv (g : ℕ → ℚ) (m : ℕ) : X ∣ derivative (NP g m) := by
  obtain ⟨Q, hQ⟩ := NP_eq g m
  rw [hQ, derivative_mul, derivative_X_pow]
  exact ⟨C 2 * Q + X * derivative Q, by simp; ring⟩

noncomputable def G (g : ℕ → ℚ) (m : ℕ) : D → D := fun x =>
  TrivSqZeroExt.inl (X + NP g m) + TrivSqZeroExt.inr 1 - aeval x (NP g m)

lemma fst_succ (g : ℕ → ℚ) (m k : ℕ) :
    ((G g m)^[k+1] 0).fst = X + NP g m - aeval ((G g m)^[k] 0).fst (NP g m) := by
  rw [Function.iterate_succ_apply']; exact step_fst g m _

lemma snd_succ (g : ℕ → ℚ) (m k : ℕ) :
    ((G g m)^[k+1] 0).snd = 1 - aeval ((G g m)^[k] 0).fst (derivative (NP g m)) *
      ((G g m)^[k] 0).snd := by
  rw [Function.iterate_succ_apply']; exact step_snd g m _

lemma H1 (g : ℕ → ℚ) (m : ℕ) : ∀ k : ℕ, X ^ (k + 1) ∣ ((G g m)^[k] 0).fst - X := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨Q, hQ⟩ := NP_eq g m
    rw [fst_succ]
    have hy : X ∣ ((G g m)^[k] 0).fst := by
      have : (X : ℚ[X]) ∣ X ^ (k + 1) := dvd_pow_self X (Nat.succ_ne_zero k)
      have h2 := dvd_trans this ih
      simpa using dvd_add h2 (dvd_refl X)
    have := key1 Q X ((G g m)^[k] 0).fst (dvd_refl X) hy
    rw [← hQ, aeval_X_left_apply] at this
    have h3 : X ^ (k + 1 + 1) ∣ X * (X - ((G g m)^[k] 0).fst) := by
      rw [pow_succ, mul_comm]
      exact mul_dvd_mul_left X (by simpa using (dvd_neg.2 ih))
    have h4 := dvd_trans h3 this
    have e : X + NP g m - aeval ((G g m)^[k] 0).fst (NP g m) - X =
        NP g m - aeval ((G g m)^[k] 0).fst (NP g m) := by ring
    rwa [e]

lemma H2 (g : ℕ → ℚ) (m : ℕ) : ∀ k ≤ m, X ^ k ∣ ((G g m)^[k] 0).snd -
    ∑ j ∈ Finset.range m, (-derivative (NP g m)) ^ j := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    set q := derivative (NP g m) with hq
    set c := ∑ j ∈ Finset.range m, (-q) ^ j with hc
    set y := ((G g m)^[k] 0).fst with hy
    set s := ((G g m)^[k] 0).snd with hs
    have hgeom : c * (-q - 1) = (-q) ^ m - 1 := by rw [hc]; exact geom_sum_mul (-q) m
    rw [snd_succ, ← hy, ← hs, ← hq]
    have e : 1 - aeval y q * s - c = q * (c - s) + (aeval X q - aeval y q) * s + (-q) ^ m := by
      rw [aeval_X_left_apply]; linear_combination hgeom
    rw [e]
    have hXq : X ∣ q := X_dvd_deriv g m
    refine dvd_add (dvd_add ?_ ?_) ?_
    · rw [pow_succ, mul_comm]
      exact mul_dvd_mul hXq (by simpa using dvd_neg.2 ih)
    · apply dvd_mul_of_dvd_left
      exact dvd_trans (by simpa using dvd_neg.2 (H1 g m k)) (sub_dvd_aeval q X y)
    · exact dvd_trans (pow_dvd_pow X hk) (pow_dvd_pow_of_dvd (dvd_neg.2 hXq) m)

lemma qeq (g : ℕ → ℚ) (m : ℕ) (hm : 1 ≤ m) :
    (∑ r ∈ Finset.Icc 1 (m - 1), C (((r + 1 : ℕ) : ℚ) * g r) * X ^ r) = derivative (NP g m) := by
  rw [NP, derivative_sum]
  have : Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [this]
  apply Finset.sum_congr rfl
  intro r _
  rw [derivative_C_mul_X_pow]
  simp [mul_comm]

lemma alpha_one (g : ℕ → ℚ) (m : ℕ) (hm : 1 ≤ m) : alpha g m 1 = reciprocal g (m - 1) := by
  have hG : (fun x : D => pi (MvPolynomial.X 0 + nonlinear g m (MvPolynomial.X 0) +
      MvPolynomial.X 1 + nonlinear g m (MvPolynomial.X 1)) - aeval x (NP g m)) = G g m := by
    funext x; rw [pi_W]; rfl
  have hl : alpha g m 1 = ((G g m)^[m] 0).snd.coeff (m - 1) := by
    have hp : pi (law g m) = (G g m)^[m] 0 := by rw [← hG, ← pi_iter]; rfl
    rw [alpha, ← (link (law g m) (m - 1)).2, hp]
  rw [hl]
  have h2 := H2 g m m le_rfl
  rw [Polynomial.X_pow_dvd_iff] at h2
  have h3 := h2 (m - 1) (by omega)
  rw [coeff_sub, sub_eq_zero] at h3
  rw [h3, reciprocal]
  rw [qeq g m hm, Nat.sub_add_cancel hm]


noncomputable def phi : Poly →ₐ[ℚ] Poly[X] :=
  MvPolynomial.aeval fun i => C (MvPolynomial.X i) * X

lemma phi_monomial (s : Fin 2 →₀ ℕ) (a : ℚ) :
    phi (MvPolynomial.monomial s a) = C (MvPolynomial.monomial s a) * X ^ (s 0 + s 1) := by
  simp only [phi, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
    pow_zero, implies_true]
  have hm : MvPolynomial.monomial s a = MvPolynomial.C a * (MvPolynomial.X 0 ^ s 0 *
      MvPolynomial.X 1 ^ s 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  rw [hm, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  simp only [map_mul, map_pow]
  ring

lemma link2 (F : Poly) (t : Fin 2 →₀ ℕ) :
    ((phi F).coeff (t 0 + t 1)).coeff t = F.coeff t := by
  induction F using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [phi_monomial, coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    by_cases h : s = t
    · subst h; simp
    · rw [if_neg h]
      split_ifs with h2
      · rw [MvPolynomial.coeff_monomial, if_neg h]
      · simp
  | add p q hp hq => simp [hp, hq]

noncomputable def g0 (m : ℕ) : ℕ → ℚ := fun r => if r = m - 1 then 1 else 0

lemma nonlinear_g0 (m : ℕ) (hm : 2 ≤ m) (T : Poly) : nonlinear (g0 m) m T = T ^ m := by
  rw [nonlinear, Finset.sum_eq_single (m - 1)]
  · simp [g0, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  · intro r _ hr; simp [g0, hr]
  · intro h; exact absurd (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h

lemma phi_iter (m : ℕ) (hm : 2 ≤ m) (W : Poly) : ∀ k : ℕ,
    phi ((fun f : Poly => W - nonlinear (g0 m) m f)^[k] 0) =
      (fun z : Poly[X] => phi W - z ^ m)^[k] 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_sub, nonlinear_g0 m hm,
      map_pow, ih]

noncomputable def A2 : Poly[X] := C (MvPolynomial.X 0 + MvPolynomial.X 1) * X
noncomputable def B2 (m : ℕ) : Poly[X] :=
  C (MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ m) * X ^ m

lemma phi_W2 (m : ℕ) (hm : 2 ≤ m) :
    phi (MvPolynomial.X 0 + nonlinear (g0 m) m (MvPolynomial.X 0) + MvPolynomial.X 1 +
      nonlinear (g0 m) m (MvPolynomial.X 1)) = A2 + B2 m := by
  rw [nonlinear_g0 m hm, nonlinear_g0 m hm]
  simp only [map_add, map_pow, phi, MvPolynomial.aeval_X, A2, B2, map_add, mul_pow, add_mul]
  ring

noncomputable def Z (m : ℕ) : ℕ → Poly[X] := fun k => (fun z : Poly[X] => A2 + B2 m - z ^ m)^[k] 0

lemma Z_succ (m k : ℕ) : Z m (k + 1) = A2 + B2 m - Z m k ^ m := by
  simp only [Z]; rw [Function.iterate_succ_apply']

lemma X_dvd_A2 : (X : Poly[X]) ∣ A2 := ⟨C (MvPolynomial.X 0 + MvPolynomial.X 1), by rw [A2, mul_comm]⟩

lemma Xm_dvd_B2 (m : ℕ) : (X : Poly[X]) ^ m ∣ B2 m := ⟨C (MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ m), by rw [B2, mul_comm]⟩

lemma claim1 (m : ℕ) (hm : 2 ≤ m) : ∀ k, 1 ≤ k → (X : Poly[X]) ^ m ∣ Z m k - A2 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Z_succ]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      simp only [Z, Function.iterate_zero, id_eq]
      rw [zero_pow (by omega)]
      simpa using Xm_dvd_B2 m
    · have ih := ih hpos
      have hXZ : (X : Poly[X]) ∣ Z m k := by
        have : (X : Poly[X]) ∣ X ^ m := dvd_pow_self X (by omega)
        simpa using dvd_add (dvd_trans this ih) X_dvd_A2
      have e : A2 + B2 m - Z m k ^ m - A2 = B2 m - Z m k ^ m := by ring
      rw [e]
      exact dvd_sub (Xm_dvd_B2 m) (pow_dvd_pow_of_dvd hXZ m)

lemma claim2 (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) :
    (X : Poly[X]) ^ (m + 1) ∣ Z m (k + 1) - (A2 + B2 m - A2 ^ m) := by
  rw [Z_succ]
  have e : A2 + B2 m - Z m k ^ m - (A2 + B2 m - A2 ^ m) = A2 ^ m - Z m k ^ m := by ring
  rw [e]
  rw [← (Commute.all A2 (Z m k)).geom_sum₂_mul, mul_comm, pow_succ]
  have h1 : (X : Poly[X]) ^ m ∣ A2 - Z m k := by
    obtain ⟨c, hc⟩ := claim1 m hm k hk
    exact ⟨-c, by linear_combination -hc⟩
  apply mul_dvd_mul h1
  have hXZ : (X : Poly[X]) ∣ Z m k := by
    have : (X : Poly[X]) ∣ X ^ m := dvd_pow_self X (by omega)
    simpa using dvd_add (dvd_trans this (claim1 m hm k hk)) X_dvd_A2
  apply Finset.dvd_sum
  intro i hi
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    simp only [pow_zero, one_mul]
    exact dvd_pow hXZ (by omega)
  · exact dvd_mul_of_dvd_left (dvd_pow X_dvd_A2 (by omega : i ≠ 0)) _

lemma mono_eq (k l : ℕ) : (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ l : Poly) =
    MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 l) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
    one_mul]

lemma coeff_binom (m i : ℕ) (hi : i ∈ Finset.Ico 1 m) :
    (MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ m - (MvPolynomial.X 0 + MvPolynomial.X 1) ^ m : Poly).coeff
      (Finsupp.single 0 i + Finsupp.single 1 (m - i)) = -(m.choose i : ℚ) := by
  have hi' := Finset.mem_Ico.1 hi
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
    if_neg, if_neg, add_pow, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
  · rw [mono_eq, ← MvPolynomial.C_eq_coe_nat, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
      if_pos rfl]
    ring
  · intro k _ hk
    rw [mono_eq, ← MvPolynomial.C_eq_coe_nat, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
      if_neg, mul_zero]
    intro h
    have := congrArg (fun f => f 0) h
    simp at this
    exact hk this
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h
    have := congrArg (fun f => f 0) h
    simp at this
    omega
  · intro h
    have := congrArg (fun f => f 1) h
    simp at this
    omega

lemma alpha_g0 (m : ℕ) (hm : 2 ≤ m) (i : ℕ) (hi : i ∈ Finset.Ico 1 m) :
    alpha (g0 m) m i = -(m.choose i : ℚ) := by
  have hi' := Finset.mem_Ico.1 hi
  have hG : (fun z : Poly[X] => phi (MvPolynomial.X 0 + nonlinear (g0 m) m (MvPolynomial.X 0) +
      MvPolynomial.X 1 + nonlinear (g0 m) m (MvPolynomial.X 1)) - z ^ m) =
      (fun z : Poly[X] => A2 + B2 m - z ^ m) := by
    funext z; rw [phi_W2 m hm]
  have hp : phi (law (g0 m) m) = Z m m := by
    simp only [Z]; rw [← hG, ← phi_iter m hm]; rfl
  set t : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (m - i) with ht
  have htd : t 0 + t 1 = m := by simp [ht]; omega
  rw [alpha, ← ht, ← link2, hp, htd]
  have h2 := claim2 m hm (m - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Polynomial.X_pow_dvd_iff] at h2
  have h3 := h2 m (by omega)
  rw [coeff_sub, sub_eq_zero] at h3
  rw [h3]
  have hA : A2 ^ m = C ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ m) * X ^ m := by
    rw [A2, mul_pow, C_pow]
  rw [hA, A2, B2, coeff_sub, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
    if_neg (by omega), if_pos rfl, if_pos rfl, zero_add, ht]
  exact coeff_binom m i hi

lemma Ico_eq (m : ℕ) : Finset.Ico 1 m = Finset.Icc 1 (m - 1) := by
  ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

lemma div_prime (m : ℕ) (hp : m.Prime) : divisor m = m := by
  rw [divisor, Ico_eq, Choose.gcd_choose_eq_minFac_of_isPrimePow hp.isPrimePow, hp.minFac_eq]

lemma div_ne (m : ℕ) (hm : 2 ≤ m) (hnp : ¬ m.Prime) : divisor m ≠ m := by
  rw [divisor, Ico_eq]
  by_cases hpp : IsPrimePow m
  · rw [Choose.gcd_choose_eq_minFac_of_isPrimePow hpp]
    exact ne_of_lt ((Nat.not_prime_iff_minFac_lt hm).1 hnp)
  · rw [Choose.gcd_choose_eq_one_of_not_isPrimePow (by omega) hpp]
    omega

end OMA.X_mo_514984

theorem OMA.solution : type_of% @OMA.S_mo_514984.main := by
  intro m hm b hsum hprime
  constructor
  · intro hall
    by_contra hnp
    have h1 := hall (OMA.X_mo_514984.g0 m)
    rw [← OMA.X_mo_514984.alpha_one _ m (by omega),
      OMA.X_mo_514984.alpha_g0 m hm 1 (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩),
      Finset.sum_congr rfl (fun i hi => by rw [OMA.X_mo_514984.alpha_g0 m hm i hi])] at h1
    have h2 : (∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * -(m.choose i : ℚ)) =
        -((OMA.S_mo_514984.divisor m : ℤ) : ℚ) := by
      rw [← hsum]; push_cast; simp [Finset.sum_neg_distrib, mul_neg]
    rw [h2, Nat.choose_one_right] at h1
    have h3 : (m : ℚ) = (OMA.S_mo_514984.divisor m : ℚ) := by
      have := neg_inj.1 h1; exact_mod_cast this
    exact OMA.X_mo_514984.div_ne m hm hnp (by exact_mod_cast h3.symm)
  · intro hp g
    have hb := hprime hp
    have hmem : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
    rw [Finset.sum_eq_single 1 (fun i hi hne => by rw [hb i hi hne]; simp) (fun h => absurd hmem h)]
      at hsum ⊢
    rw [OMA.X_mo_514984.div_prime m hp, Nat.choose_one_right] at hsum
    have hb1 : b 1 = 1 := by
      have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have := hsum; nlinarith [this]
    rw [hb1, OMA.X_mo_514984.alpha_one g m (by omega)]
    simp
