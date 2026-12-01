import OMAStatements.S_mo_227342
import Mathlib

open OMA.S_mo_227342

open scoped BigOperators
open Filter Topology

/- Proof (Hensel lifting). Let D be the partial derivative in the variable i at the unit root a,
D nonzero. Pick K >= 1 with p^(-K) < |D|^2. For t >= K and any choice of digits w_j < p^(t-K)
(j different from i) put Y_j = a_j + p^K w_j (and Y_i = a_i). The one-variable polynomial
F(X) = f(Y with X in slot i) satisfies |F(a_i)| <= p^(-K) < |F'(a_i)|^2 = |D|^2, so Hensel gives
a root z near a_i. Reducing (Y with z in slot i) mod p^t gives a unit solution mod p^t, and
distinct digit vectors give distinct solutions. Hence N_t >= p^((t-K)(n-1)), and the density
is at least p^(-K(n-1)) for all t >= K, so any limit is positive. -/

lemma hv_chain {S : Type} [CommRing S] {n : ℕ} (f : MvPolynomial (Fin n) ℤ) (i : Fin n)
    (y : Fin n → S) :
    Polynomial.derivative (MvPolynomial.eval₂ (Polynomial.C.comp (Int.castRingHom S))
      (fun j => if j = i then Polynomial.X else Polynomial.C (y j)) f) =
    MvPolynomial.eval₂ (Polynomial.C.comp (Int.castRingHom S))
      (fun j => if j = i then Polynomial.X else Polynomial.C (y j)) (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C]
    simp
  | add f g hf hg => simp only [MvPolynomial.eval₂_add, Polynomial.derivative_add, hf, hg, map_add]
  | mul_X f j hf =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.derivative_mul, hf,
      Derivation.leibniz, MvPolynomial.eval₂_add, smul_eq_mul, smul_eq_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_mul, MvPolynomial.pderiv_X, MvPolynomial.eval₂_X]
    by_cases h : j = i
    · subst h; simp; ring
    · simp [h, Pi.single_apply, Ne.symm h, mul_comm]

lemma hv_eval {S : Type} [CommRing S] {n : ℕ} (f : MvPolynomial (Fin n) ℤ) (i : Fin n)
    (y : Fin n → S) (z : S) :
    (MvPolynomial.eval₂ (Polynomial.C.comp (Int.castRingHom S))
      (fun j => if j = i then Polynomial.X else Polynomial.C (y j)) f).eval z =
    MvPolynomial.eval₂ (Int.castRingHom S) (Function.update y i z) f := by
  rw [← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h, Function.update_of_ne h]

lemma hv_cong {R : Type} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin n) ℤ) (I : Ideal R)
    (Y Z : Fin n → R) (h : ∀ j, Y j - Z j ∈ I) :
    f.eval₂ (Int.castRingHom R) Y - f.eval₂ (Int.castRingHom R) Z ∈ I := by
  rw [← Ideal.Quotient.eq, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  funext j
  exact Ideal.Quotient.eq.mpr (h j)

lemma hv_unit {p : ℕ} [Fact p.Prime] (u v : ℤ_[p]) (hu : ‖u‖ = 1) (hv : ‖v‖ < 1) :
    IsUnit (u + v) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_add_eq_max_of_ne (by rw [hu]; exact hv.ne'), hu]
  exact max_eq_left hv.le

lemma hv_count {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (f : MvPolynomial (Fin n) ℤ)
    (a : Fin n → ℤ_[p]ˣ) (hf : f.eval₂ (Int.castRingHom _) (fun j => (a j : ℤ_[p])) = 0)
    (i : Fin n) (K : ℕ) (hK : 1 ≤ K)
    (hD2 : (p : ℝ) ^ (-(K : ℤ)) <
      ‖(f.pderiv i).eval₂ (Int.castRingHom _) (fun j => (a j : ℤ_[p]))‖ ^ 2)
    (hD1 : (p : ℝ) ^ (-(K : ℤ)) <
      ‖(f.pderiv i).eval₂ (Int.castRingHom _) (fun j => (a j : ℤ_[p]))‖)
    (t : ℕ) (ht : K ≤ t) : (p ^ (t - K)) ^ (n - 1) ≤ solCount p n t f := by
  classical
  haveI : NeZero (p ^ t) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  set D := (f.pderiv i).eval₂ (Int.castRingHom _) (fun j => (a j : ℤ_[p])) with hDdef
  have hDle : ‖D‖ ≤ 1 := PadicInt.norm_le_one D
  have hpK1 : (p : ℝ) ^ (-(K : ℤ)) < 1 := lt_of_lt_of_le hD1 hDle
  let Y : ({j // j ≠ i} → Fin (p ^ (t - K))) → Fin n → ℤ_[p] := fun w j =>
    (a j : ℤ_[p]) + (p : ℤ_[p]) ^ K * (if h : j = i then 0 else (((w ⟨j, h⟩ : ℕ)) : ℤ_[p]))
  have hYi : ∀ w, Y w i = a i := fun w => by simp [Y]
  have hYa : ∀ w j, Y w j - a j ∈ Ideal.span {(p : ℤ_[p]) ^ K} := fun w j => by
    simp only [Y, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let F : ({j // j ≠ i} → Fin (p ^ (t - K))) → Polynomial ℤ_[p] := fun w =>
    MvPolynomial.eval₂ (Polynomial.C.comp (Int.castRingHom ℤ_[p]))
      (fun j => if j = i then Polynomial.X else Polynomial.C (Y w j)) f
  have hFa : ∀ w, (F w).eval (a i : ℤ_[p]) = f.eval₂ (Int.castRingHom _) (Y w) := by
    intro w
    simp only [F]
    rw [hv_eval, ← hYi w, Function.update_eq_self]
  have hF'a : ∀ w, (Polynomial.derivative (F w)).eval (a i : ℤ_[p]) =
      (f.pderiv i).eval₂ (Int.castRingHom _) (Y w) := by
    intro w
    simp only [F]
    rw [hv_chain, hv_eval, ← hYi w, Function.update_eq_self]
  have hval : ∀ w, ‖f.eval₂ (Int.castRingHom _) (Y w)‖ ≤ (p : ℝ) ^ (-(K : ℤ)) := by
    intro w
    have := hv_cong f _ (Y w) (fun j => (a j : ℤ_[p])) (hYa w)
    rw [hf, sub_zero] at this
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ K).mpr this
  have hder : ∀ w, ‖(f.pderiv i).eval₂ (Int.castRingHom _) (Y w)‖ = ‖D‖ := by
    intro w
    have h1 := hv_cong (f.pderiv i) _ (Y w) (fun j => (a j : ℤ_[p])) (hYa w)
    have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow _ K).mpr h1
    have h3 : (f.pderiv i).eval₂ (Int.castRingHom _) (Y w) =
        D + ((f.pderiv i).eval₂ (Int.castRingHom _) (Y w) - D) := by ring
    rw [h3, PadicInt.norm_add_eq_max_of_ne (by rw [hDdef]; linarith)]
    exact max_eq_left (by rw [hDdef]; linarith)
  have hH : ∀ w, ∃ z : ℤ_[p], (F w).eval z = 0 ∧ ‖z - a i‖ < ‖D‖ := by
    intro w
    have hn : ‖(F w).aeval (a i : ℤ_[p])‖ < ‖(Polynomial.derivative (F w)).aeval (a i : ℤ_[p])‖ ^ 2 := by
      show ‖(F w).eval (a i : ℤ_[p])‖ < ‖(Polynomial.derivative (F w)).eval (a i : ℤ_[p])‖ ^ 2
      rw [hFa, hF'a, hder]
      exact lt_of_le_of_lt (hval w) hD2
    obtain ⟨z, hz1, hz2, -, -⟩ := hensels_lemma hn
    have hz1' : (F w).eval z = 0 := hz1
    have hz2' : ‖z - a i‖ < ‖(Polynomial.derivative (F w)).eval (a i : ℤ_[p])‖ := hz2
    rw [hF'a, hder] at hz2'
    exact ⟨z, hz1', hz2'⟩
  choose z hz using hH
  let Yt : ({j // j ≠ i} → Fin (p ^ (t - K))) → Fin n → ℤ_[p] := fun w =>
    Function.update (Y w) i (z w)
  have hsol : ∀ w, f.eval₂ (Int.castRingHom _) (Yt w) = 0 := by
    intro w
    simp only [Yt]
    rw [← hv_eval]
    exact (hz w).1
  have hunit : ∀ w j, IsUnit (Yt w j) := by
    intro w j
    by_cases h : j = i
    · subst h
      simp only [Yt, Function.update_self]
      have : z w = (a j : ℤ_[p]) + (z w - a j) := by ring
      rw [this]
      exact hv_unit _ _ (PadicInt.isUnit_iff.mp (a j).isUnit) (lt_of_lt_of_le (hz w).2 hDle)
    · simp only [Yt, Function.update_of_ne h, Y]
      refine hv_unit _ _ (PadicInt.isUnit_iff.mp (a j).isUnit) ?_
      rw [norm_mul, PadicInt.norm_p_pow]
      calc (p : ℝ) ^ (-(K : ℤ)) * ‖(if h : j = i then (0 : ℤ_[p]) else ((w ⟨j, h⟩ : ℕ) : ℤ_[p]))‖
          ≤ (p : ℝ) ^ (-(K : ℤ)) * 1 := by gcongr; exact PadicInt.norm_le_one _
        _ < 1 := by rw [mul_one]; exact hpK1
  let φ := PadicInt.toZModPow (p := p) t
  let Φ : ({j // j ≠ i} → Fin (p ^ (t - K))) → {x : Fin n → (ZMod (p ^ t))ˣ //
      f.eval₂ (Int.castRingHom _) (fun j => (x j : ZMod (p ^ t))) = 0} := fun w =>
    ⟨fun j => ((hunit w j).map φ).unit, by
      simp only [IsUnit.unit_spec]
      have := MvPolynomial.eval₂_comp_left φ (Int.castRingHom ℤ_[p]) (Yt w) f
      rw [hsol, map_zero] at this
      rw [show (Int.castRingHom (ZMod (p ^ t))) = φ.comp (Int.castRingHom ℤ_[p]) from
        RingHom.ext_int _ _]
      exact this.symm⟩
  have hΦ : Function.Injective Φ := by
    intro w w' h
    funext ⟨j, hj⟩
    have h1 := congrArg (fun x => ((x.1 j : (ZMod (p ^ t))ˣ) : ZMod (p ^ t))) h
    simp only [Φ, IsUnit.unit_spec, Yt, Function.update_of_ne hj, Y, dif_neg hj, map_add,
      map_mul, map_pow, map_natCast, add_right_inj] at h1
    have h2 : (((p ^ K * (w ⟨j, hj⟩ : ℕ) : ℕ)) : ZMod (p ^ t)) = ((p ^ K * (w' ⟨j, hj⟩ : ℕ) : ℕ)) := by
      push_cast; exact h1
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    have hw := (w ⟨j, hj⟩).isLt
    have hw' := (w' ⟨j, hj⟩).isLt
    have hpt : p ^ t = p ^ K * p ^ (t - K) := by rw [← pow_add, Nat.add_sub_cancel' ht]
    have hb : p ^ K * (w ⟨j, hj⟩ : ℕ) < p ^ t := by
      rw [hpt]; exact Nat.mul_lt_mul_of_pos_left hw (pow_pos hp.out.pos _)
    have hb' : p ^ K * (w' ⟨j, hj⟩ : ℕ) < p ^ t := by
      rw [hpt]; exact Nat.mul_lt_mul_of_pos_left hw' (pow_pos hp.out.pos _)
    rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at h2
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) h2)
  have hcard : Fintype.card ({j // j ≠ i} → Fin (p ^ (t - K))) = (p ^ (t - K)) ^ (n - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq]
  rw [← hcard]
  unfold solCount
  exact Fintype.card_le_of_injective Φ hΦ

theorem OMA.solution : type_of% @OMA.S_mo_227342.main := by
  intro p n hp f a hf ⟨i, hi⟩ μ hμ
  set D := (f.pderiv i).eval₂ (Int.castRingHom _) (fun j => (a j : ℤ_[p])) with hDdef
  have hDpos : 0 < ‖D‖ := norm_pos_iff.mpr hi
  have hDle : ‖D‖ ≤ 1 := PadicInt.norm_le_one D
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨K0, hK0⟩ : ∃ K : ℕ, ((p : ℝ)⁻¹) ^ K < ‖D‖ ^ 2 :=
    exists_pow_lt_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have hpK : (p : ℝ) ^ (-((K0 + 1 : ℕ) : ℤ)) < ‖D‖ ^ 2 := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    calc ((p : ℝ)⁻¹) ^ (K0 + 1) ≤ ((p : ℝ)⁻¹) ^ K0 :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le) (by omega)
      _ < _ := hK0
  have hpK' : (p : ℝ) ^ (-((K0 + 1 : ℕ) : ℤ)) < ‖D‖ := by nlinarith
  have hn : 0 < n := Fin.pos i
  have hdens : ∀ t, K0 + 1 ≤ t → 1 / (p : ℝ) ^ ((K0 + 1) * (n - 1)) ≤ density p n t f := by
    intro t ht
    have hN := hv_count f a hf i (K0 + 1) (by omega) hpK hpK' t ht
    have hN' : (((p ^ (t - (K0 + 1))) ^ (n - 1) : ℕ) : ℝ) ≤ (solCount p n t f : ℝ) := by
      exact_mod_cast hN
    unfold density
    have htotpos : (0 : ℝ) < (Nat.totient (p ^ t) : ℝ) ^ n :=
      pow_pos (by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.out.pos _)) n
    have htot : (Nat.totient (p ^ t) : ℝ) ^ n ≤ ((p : ℝ) ^ t) ^ n := by
      apply pow_le_pow_left₀ (by positivity)
      have := Nat.totient_le (p ^ t)
      exact_mod_cast this
    rw [div_le_div_iff₀ (by positivity) htotpos, one_mul]
    have hid : ((p : ℝ) ^ t) ^ n =
        (p : ℝ) ^ t * ((((p ^ (t - (K0 + 1))) ^ (n - 1) : ℕ) : ℝ) * (p : ℝ) ^ ((K0 + 1) * (n - 1))) := by
      push_cast
      simp only [← pow_mul, ← pow_add]
      congr 1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, ← add_mul, Nat.sub_add_cancel ht]
      ring
    calc (Nat.totient (p ^ t) : ℝ) ^ n ≤ ((p : ℝ) ^ t) ^ n := htot
      _ = _ := hid
      _ ≤ (p : ℝ) ^ t * (solCount p n t f : ℝ) * (p : ℝ) ^ ((K0 + 1) * (n - 1)) := by
          rw [mul_assoc]
          gcongr
  have hlim : 1 / (p : ℝ) ^ ((K0 + 1) * (n - 1)) ≤ μ :=
    ge_of_tendsto hμ (eventually_atTop.mpr ⟨K0 + 1, hdens⟩)
  exact lt_of_lt_of_le (by positivity) hlim
