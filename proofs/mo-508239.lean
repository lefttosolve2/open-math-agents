import OMAStatements.S_mo_508239
import Mathlib
-- Credit: @pankajarm
open Polynomial

namespace OMA.P508239

open OMA.S_mo_508239

noncomputable def geo (a : ℤ) (N : ℕ) : ℤ[X] :=
  ∑ r ∈ Finset.range (N + 1), Polynomial.C ((-a) ^ r) * Polynomial.X ^ r

noncomputable def rr (n : ℕ) {e f : ℕ} (a : Fin e → ℤ) (b : Fin f → ℤ) : ℤ :=
  (chernPoly b * segreSeries a n).coeff n

lemma coeff_eq_of_dvd {P Q : ℤ[X]} {k j : ℕ} (h : X ^ (k + 1) ∣ P - Q) (hj : j ≤ k) :
    P.coeff j = Q.coeff j := by
  obtain ⟨R, hR⟩ := h
  have : (P - Q).coeff j = 0 := by
    rw [hR, coeff_X_pow_mul']
    rw [if_neg (by omega)]
  rwa [coeff_sub, sub_eq_zero] at this

lemma prod_dvd_sub {ι : Type*} (s : Finset ι) (F G : ι → ℤ[X]) (k : ℕ)
    (h : ∀ j, X ^ k ∣ F j - G j) : X ^ k ∣ (∏ j ∈ s, F j) - ∏ j ∈ s, G j := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_prod, map_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact h j

lemma mul_dvd_sub (R P Q : ℤ[X]) (k : ℕ) (h : X ^ k ∣ P - Q) : X ^ k ∣ R * P - R * Q := by
  rw [← mul_sub]; exact dvd_mul_of_dvd_right h R

lemma geo_mul (a : ℤ) (N : ℕ) :
    (1 + C a * X) * geo a N = 1 - C ((-a) ^ (N + 1)) * X ^ (N + 1) := by
  induction N with
  | zero => simp [geo]
  | succ N ih =>
    rw [geo, Finset.sum_range_succ, mul_add, ← geo, ih]
    simp only [map_pow, map_neg]
    ring

lemma geo_trunc (a : ℤ) (k m : ℕ) : X ^ (k + 1) ∣ geo a (k + m) - geo a k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : geo a (k + (m + 1)) = geo a (k + m) + C ((-a) ^ (k + m + 1)) * X ^ (k + m + 1) := by
      rw [show k + (m + 1) = k + m + 1 by omega, geo, Finset.sum_range_succ, ← geo]
    rw [e, show geo a (k + m) + C ((-a) ^ (k + m + 1)) * X ^ (k + m + 1) - geo a k
      = (geo a (k + m) - geo a k) + X ^ (k + m + 1) * C ((-a) ^ (k + m + 1)) by ring]
    exact dvd_add ih (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

lemma segre_eq {e : ℕ} (a : Fin e → ℤ) (N : ℕ) : segreSeries a N = ∏ j, geo (a j) N := rfl

lemma segre_trunc {e : ℕ} (a : Fin e → ℤ) (k N : ℕ) (h : k ≤ N) :
    X ^ (k + 1) ∣ segreSeries a N - segreSeries a k := by
  rw [segre_eq, segre_eq]
  apply prod_dvd_sub
  intro j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  exact geo_trunc _ _ _

lemma segreClass_eq {e : ℕ} (a : Fin e → ℤ) (j N : ℕ) (h : j ≤ N) :
    segreClass a j = (segreSeries a N).coeff j :=
  (coeff_eq_of_dvd (segre_trunc a j N h) le_rfl).symm

lemma sum_eq_rr (n : ℕ) {e f : ℕ} (a : Fin e → ℤ) (b : Fin f → ℤ) :
    ∑ p ∈ Finset.range (n + 1), (chernPoly b).coeff p * segreClass a (n - p) = rr n a b := by
  rw [rr, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [segreClass_eq a (n - p) n (by omega)]

lemma whitney {e : ℕ} (a : Fin e → ℤ) (m : ℕ) : rr m a a = if m = 0 then 1 else 0 := by
  have h : X ^ (m + 1) ∣ chernPoly a * segreSeries a m - 1 := by
    rw [chernPoly, segre_eq, ← Finset.prod_mul_distrib]
    have := prod_dvd_sub Finset.univ (fun j => (1 + C (a j) * X) * geo (a j) m) (fun _ => 1)
      (m + 1) (fun j => by
        rw [geo_mul]
        exact ⟨-C ((-a j) ^ (m + 1)), by ring⟩)
    simpa using this
  rw [rr, coeff_eq_of_dvd h le_rfl, coeff_one]

lemma rr_zero {e f : ℕ} (a : Fin e → ℤ) (b : Fin f → ℤ) : rr 0 a b = 1 := by
  rw [rr, coeff_zero_eq_eval_zero]
  simp [chernPoly, segreSeries, eval_prod]

lemma rr_e0 (n : ℕ) {f : ℕ} (a : Fin 0 → ℤ) (b : Fin f → ℤ) (h : f < n) : rr n a b = 0 := by
  have hs : segreSeries a n = 1 := by simp [segreSeries]
  rw [rr, hs, mul_one]
  apply coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
  refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ => 1) (fun i _ => ?_)) ?_
  · compute_degree!
  · simpa using h

lemma rr_succ (n : ℕ) {e f : ℕ} (a : Fin (e + 1) → ℤ) (b : Fin (f + 1) → ℤ) :
    rr (n + 1) a b = rr (n + 1) (fun j => a (Fin.castSucc j)) (fun i => b (Fin.castSucc i)) +
      (b (Fin.last f) - a (Fin.last e)) * rr n a (fun i => b (Fin.castSucc i)) := by
  have hc : chernPoly b = chernPoly (fun i => b (Fin.castSucc i)) * (1 + C (b (Fin.last f)) * X) := by
    rw [chernPoly, Fin.prod_univ_castSucc]; rfl
  have hs : ∀ N, segreSeries a N = segreSeries (fun j => a (Fin.castSucc j)) N * geo (a (Fin.last e)) N := by
    intro N; rw [segre_eq, Fin.prod_univ_castSucc]; rfl
  set cb := chernPoly (fun i => b (Fin.castSucc i))
  have key : chernPoly b * segreSeries a (n + 1) =
      cb * (segreSeries (fun j => a (Fin.castSucc j)) (n + 1) *
        ((1 + C (a (Fin.last e)) * X) * geo (a (Fin.last e)) (n + 1))) +
      C (b (Fin.last f) - a (Fin.last e)) * (X * (cb * segreSeries a (n + 1))) := by
    rw [hc, hs, C_sub]; ring
  rw [rr, key, coeff_add, coeff_C_mul, coeff_X_mul]
  congr 1
  · rw [rr]
    apply coeff_eq_of_dvd (k := n + 1) _ le_rfl
    apply mul_dvd_sub
    rw [geo_mul]
    exact ⟨-(segreSeries (fun j => a (Fin.castSucc j)) (n + 1) * C ((-a (Fin.last e)) ^ (n + 1 + 1))),
      by ring⟩
  · rw [rr]
    congr 1
    apply coeff_eq_of_dvd (k := n) _ le_rfl
    apply mul_dvd_sub
    exact segre_trunc a n (n + 1) (by omega)

theorem twist_rr : ∀ (n e f : ℕ), f = n + e - 1 → ∀ (a : Fin e → ℤ) (b : Fin f → ℤ) (c : ℤ),
    rr n (fun j => a j + c) (fun i => b i + c) = rr n a b := by
  intro n
  induction n with
  | zero => intros; simp [rr_zero]
  | succ n ih =>
    intro e
    induction e with
    | zero =>
      intro f hf a b c
      rw [rr_e0 _ _ _ (by omega), rr_e0 _ _ _ (by omega)]
    | succ e ihe =>
      intro f hf a b c
      cases f with
      | zero => omega
      | succ f =>
        rw [rr_succ, rr_succ]
        have h1 := ihe f (by omega) (fun j => a (Fin.castSucc j)) (fun i => b (Fin.castSucc i)) c
        have h2 := ih (e + 1) f (by omega) a (fun i => b (Fin.castSucc i)) c
        beta_reduce
        rw [h1, h2]; ring

theorem pos_rr : ∀ (n e f : ℕ), f = n + e - 1 → ∀ (a : Fin e → ℤ) (b : Fin f → ℤ),
    (∀ i j, a j < b i) → 0 ≤ rr n a b ∧ (n = 0 ∨ 1 ≤ e → 0 < rr n a b) := by
  intro n
  induction n with
  | zero => intros; simp [rr_zero]
  | succ n ih =>
    intro e
    induction e with
    | zero =>
      intro f hf a b _
      rw [rr_e0 _ _ _ (by omega)]
      simp
    | succ e ihe =>
      intro f hf a b hab
      cases f with
      | zero => omega
      | succ f =>
        rw [rr_succ]
        have h1 := ihe f (by omega) (fun j => a (Fin.castSucc j)) (fun i => b (Fin.castSucc i))
          (fun i j => hab _ _)
        have h2 := ih (e + 1) f (by omega) a (fun i => b (Fin.castSucc i)) (fun i j => hab _ _)
        have h3 := hab (Fin.last f) (Fin.last e)
        have h4 : 0 < rr n a (fun i => b (Fin.castSucc i)) := h2.2 (Or.inr (by omega))
        have h5 : 0 < (b (Fin.last f) - a (Fin.last e)) * rr n a (fun i => b (Fin.castSucc i)) :=
          mul_pos (by omega) h4
        constructor
        · linarith [h1.1]
        · intro _; linarith [h1.1]

lemma porteous_eq (n : ℕ) {e : ℕ} (a : Fin e → ℤ) (b : Fin (n + e - 1) → ℤ) :
    porteousCorank1 n a b = rr n a b := sum_eq_rr n a b

lemma kid_eq (n e : ℕ) (he : 1 ≤ e) (a : Fin e → ℤ) (b : Fin (n + e - 1) → ℤ) :
    kernelIncidenceDeg n a b = porteousCorank1 n a b := by
  have hr : Finset.range (n + e) = Finset.range ((n + 1) + (e - 1)) := by congr 1; omega
  rw [kernelIncidenceDeg, porteousCorank1, hr, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range (e - 1), (chernPoly b).coeff (n + 1 + x) *
      (if n + e - 1 - (n + 1 + x) < e - 1 then 0 else
        segreClass a (n + e - 1 - (n + 1 + x) - (e - 1))) = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [Finset.mem_range] at hx
    rw [if_pos (by omega), mul_zero]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.mem_range] at hp
  rw [if_neg (by omega), show n + e - 1 - p - (e - 1) = n - p by omega]

lemma rho_three : porteousCorank1 2 (fun _ : Fin 2 => (0 : ℤ)) (fun _ : Fin 3 => 1) = 3 := by
  have hc : chernPoly (fun _ : Fin 3 => (1 : ℤ)) = 1 + 3 * X + 3 * X ^ 2 + X ^ 3 := by
    simp [chernPoly]; ring
  have hs : ∀ m, segreClass (fun _ : Fin 2 => (0 : ℤ)) m = if m = 0 then 1 else 0 := by
    intro m
    have : segreSeries (fun _ : Fin 2 => (0 : ℤ)) m = 1 := by
      simp [segreSeries, Finset.sum_range_succ']
    rw [segreClass, this, coeff_one]
  simp [porteousCorank1, hs, Finset.sum_range_succ, hc, coeff_X, coeff_one, coeff_X_pow]

end OMA.P508239

open OMA.P508239 in
theorem OMA.solution : type_of% @OMA.S_mo_508239.main := by
  refine ⟨fun e a m => ?_, fun n e he a b => kid_eq n e he a b, ?_, ?_, ?_⟩
  · rw [sum_eq_rr]; exact whitney a m
  · intro n e _ _ a b c
    rw [porteous_eq, porteous_eq]
    exact twist_rr n e _ rfl a b c
  · intro n e _ he a b hab
    rw [porteous_eq]
    exact (pos_rr n e _ rfl a b hab).2 (Or.inr he)
  · refine ⟨rho_three, fun K _ => ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro ⟨x, y, z⟩
      simp only [OMA.S_mo_508239.rankLeOne32, OMA.S_mo_508239.transMat32]
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;> simp [hx, hy, hz]
    · rintro ⟨x, y, z⟩
      simp only [OMA.S_mo_508239.rankLeOne32, OMA.S_mo_508239.excessMat32]
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;> simp [hx, hy, hz]
    · rintro ⟨v1, v2⟩
      simp [OMA.S_mo_508239.inKernel32, OMA.S_mo_508239.excessMat32, Fin.forall_fin_succ]
    · intro x y hxy ⟨v1, v2⟩
      simp [OMA.S_mo_508239.inKernel32, OMA.S_mo_508239.excessMat32, Fin.forall_fin_succ]
      by_cases hx : x = 0 <;> by_cases hv : v1 = 0 <;> simp_all
