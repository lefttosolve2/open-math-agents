import OMAStatements.S_mo_114483
import Mathlib

-- Problem: mo-114483
-- Upstream: https://mathoverflow.net/questions/114483
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_114483
open OMA.S_mo_114483

def nab (g : ℤ → ℤ) : ℤ → ℤ := fun t => g t - g (t - 1)

def sumBox : List ℕ → (ℤ → ℤ) → ℤ → ℤ
  | [], g, t => g t
  | d :: ds, g, t => ∑ j ∈ Finset.range d, sumBox ds g (t - (j : ℤ))

theorem L0 : ∀ (ds : List ℕ) (g : ℤ → ℤ) (t : ℤ),
    sumBox ds g t - sumBox ds g (t - 1) = sumBox ds (nab g) t := by
  intro ds
  induction ds with
  | nil => intro g t; rfl
  | cons d ds ih =>
    intro g t
    simp only [sumBox]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← ih]
    have : t - 1 - (j : ℤ) = t - j - 1 := by ring
    rw [this]

theorem tele (H : ℤ → ℤ) (t : ℤ) : ∀ d : ℕ,
    ∑ j ∈ Finset.range d, (H (t - (j : ℤ)) - H (t - (j : ℤ) - 1)) = H t - H (t - (d : ℤ)) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have : t - ((d + 1 : ℕ) : ℤ) = t - (d : ℤ) - 1 := by push_cast; ring
    rw [this]; ring

theorem L1 : ∀ (ds : List ℕ) (f : ℤ → ℤ) (t : ℤ),
    iterDiff ds f t = sumBox ds (nab^[ds.length] f) t := by
  intro ds
  induction ds with
  | nil => intro f t; rfl
  | cons d ds ih =>
    intro f t
    simp only [iterDiff, sumBox, List.length_cons, Function.iterate_succ_apply']
    rw [ih, ih, ← tele (sumBox ds (nab^[ds.length] f)) t d]
    apply Finset.sum_congr rfl
    intro j _
    rw [← L0]

theorem nab_smul : ∀ (j : ℕ) (c : ℤ) (g : ℤ → ℤ),
    nab^[j] (fun t => c * g t) = fun t => c * nab^[j] g t := by
  intro j
  induction j with
  | zero => intro c g; rfl
  | succ j ih =>
    intro c g
    have e : nab (fun t => c * g t) = fun t => c * nab g t := by
      funext t; simp only [nab]; ring
    rw [Function.iterate_succ_apply, e, ih]
    rfl

theorem fp_top : ∀ (n : ℕ) (s : ℤ), fallingProd (s + 1) (n + 1) = (s + 1) * fallingProd s n := by
  intro n
  induction n with
  | zero => intro s; simp [fallingProd]
  | succ n ih =>
    intro s
    show (s + 1 - ((n + 1 : ℕ) : ℤ)) * fallingProd (s + 1) (n + 1) =
      (s + 1) * ((s - (n : ℤ)) * fallingProd s n)
    rw [ih]; push_cast; ring

theorem nab_p (n : ℕ) : nab (projBinom (n + 1)) = fun t => ((n + 1 : ℕ) : ℤ) * projBinom n t := by
  funext t
  show fallingProd (t + ((n + 1 : ℕ) : ℤ)) (n + 1) - fallingProd (t - 1 + ((n + 1 : ℕ) : ℤ)) (n + 1)
    = ((n + 1 : ℕ) : ℤ) * fallingProd (t + (n : ℤ)) n
  have e1 : t + ((n + 1 : ℕ) : ℤ) = (t + n) + 1 := by push_cast; ring
  have e2 : t - 1 + ((n + 1 : ℕ) : ℤ) = t + n := by push_cast; ring
  rw [e1, e2, fp_top]
  have e3 : fallingProd (t + (n : ℤ)) (n + 1) = (t + n - n) * fallingProd (t + n) n := rfl
  rw [e3]; push_cast; ring

theorem nab_iter : ∀ (j n : ℕ) (t : ℤ),
    (natFact n : ℤ) * nab^[j] (projBinom (n + j)) t = (natFact (n + j) : ℤ) * projBinom n t := by
  intro j
  induction j with
  | zero => intro n t; rfl
  | succ j ih =>
    intro n t
    have h := ih n t
    have e : nab^[j + 1] (projBinom (n + (j + 1))) =
        fun t => ((n + j + 1 : ℕ) : ℤ) * nab^[j] (projBinom (n + j)) t := by
      rw [Function.iterate_succ_apply]
      show nab^[j] (nab (projBinom (n + j + 1))) = _
      rw [nab_p, nab_smul]
    rw [e]
    have e2 : natFact (n + (j + 1)) = (n + j + 1) * natFact (n + j) := rfl
    rw [e2]
    push_cast
    linear_combination ((n : ℤ) + j + 1) * h

theorem gauss (c P S m t : ℤ) : ∀ d : ℕ,
    ∑ j ∈ Finset.range d, c * P * (2 * (t - (j : ℤ)) + 2 - S + m) =
      c * ((d : ℤ) * P) * (2 * t + 2 - ((d : ℤ) + S) + (m + 1)) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sumBox_lin : ∀ (ds : List ℕ) (c t : ℤ),
    2 * sumBox ds (fun t => c * (t + 1)) t =
      c * (listProd ds : ℤ) * (2 * t + 2 - (listSum ds : ℤ) + (ds.length : ℤ)) := by
  intro ds
  induction ds with
  | nil => intro c t; simp [sumBox, listProd, listSum]; ring
  | cons d ds ih =>
    intro c t
    simp only [sumBox, listProd, listSum, List.length_cons]
    rw [Finset.mul_sum]
    simp only [ih]
    rw [gauss]; push_cast; ring

theorem p1 (N : ℕ) (ds : List ℕ) (hN : 2 ≤ N) (hl : ds.length = N - 1) (t : ℤ) :
    2 * iterDiff ds (projBinom N) t =
      (natFact N : Int) *
        (2 * (listProd ds : Int) * t -
          (listProd ds : Int) * ((listSum ds : Int) - (N : Int) - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = 1 + m := ⟨N - 1, by omega⟩
  have hl' : ds.length = m := by omega
  have e : nab^[m] (projBinom (1 + m)) = fun t => (natFact (1 + m) : ℤ) * (t + 1) := by
    funext t
    have h := nab_iter m 1 t
    have n1 : (natFact 1 : ℤ) = 1 := rfl
    have pb : projBinom 1 t = t + 1 := by simp [projBinom, fallingProd]
    rw [n1, pb, one_mul] at h
    exact h
  rw [L1, hl', e, sumBox_lin, hl']
  push_cast; ring

theorem sq_sub (x : ℤ) : ∃ k : ℤ, x ^ 2 - x = 2 * k := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' x
  · exact ⟨2 * m ^ 2 - m, by ring⟩
  · exact ⟨2 * m ^ 2 + m, by ring⟩

theorem cube_sub (x : ℤ) : ∃ k : ℤ, x ^ 3 - x = 6 * k := by
  obtain ⟨m, r, rfl, hr⟩ : ∃ m r : ℤ, x = 6 * m + r ∧
      (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) := ⟨x / 6, x % 6, by omega, by omega⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨36 * m ^ 3 + 18 * m ^ 2 * 0 + 3 * m * 0 ^ 2 - m + 0, by ring⟩
  · exact ⟨36 * m ^ 3 + 18 * m ^ 2 * 1 + 3 * m * 1 ^ 2 - m + 0, by ring⟩
  · exact ⟨36 * m ^ 3 + 18 * m ^ 2 * 2 + 3 * m * 2 ^ 2 - m + 1, by ring⟩
  · exact ⟨36 * m ^ 3 + 18 * m ^ 2 * 3 + 3 * m * 3 ^ 2 - m + 4, by ring⟩
  · exact ⟨36 * m ^ 3 + 18 * m ^ 2 * 4 + 3 * m * 4 ^ 2 - m + 10, by ring⟩
  · exact ⟨36 * m ^ 3 + 18 * m ^ 2 * 5 + 3 * m * 5 ^ 2 - m + 20, by ring⟩

theorem deg_eq (d1 d2 d3 a1 a2 : ℕ) (q : ℤ)
    (h : (a1 : ℤ) ^ 2 + (a2 : ℤ) ^ 2 - (d1 : ℤ) ^ 2 - (d2 : ℤ) ^ 2 - (d3 : ℤ) ^ 2 = 2 * q) :
    hbDeg d1 d2 d3 a1 a2 = q := by
  unfold hbDeg
  rw [h]
  exact Int.mul_ediv_cancel_left _ (by norm_num)

theorem gen_eq (d1 d2 d3 a1 a2 : ℕ) (r : ℤ)
    (h : ((a1 : ℤ) ^ 3 + (a2 : ℤ) ^ 3 - (d1 : ℤ) ^ 3 - (d2 : ℤ) ^ 3 - (d3 : ℤ) ^ 3)
       - 6 * ((a1 : ℤ) ^ 2 + (a2 : ℤ) ^ 2 - (d1 : ℤ) ^ 2 - (d2 : ℤ) ^ 2 - (d3 : ℤ) ^ 2) = 6 * r) :
    hbGenus d1 d2 d3 a1 a2 = 1 + r := by
  unfold hbGenus
  rw [h]
  rw [Int.mul_ediv_cancel_left _ (by norm_num)]

theorem p2 (d1 d2 d3 a1 a2 : ℕ) (h : a1 + a2 = d1 + d2 + d3) (t : ℤ) :
    hbHilb6 d1 d2 d3 a1 a2 t =
      6 * hbDeg d1 d2 d3 a1 a2 * t + 6 * (1 - hbGenus d1 d2 d3 a1 a2) := by
  obtain ⟨ka1, hka1⟩ := sq_sub (a1 : ℤ)
  obtain ⟨ka2, hka2⟩ := sq_sub (a2 : ℤ)
  obtain ⟨kd1, hkd1⟩ := sq_sub (d1 : ℤ)
  obtain ⟨kd2, hkd2⟩ := sq_sub (d2 : ℤ)
  obtain ⟨kd3, hkd3⟩ := sq_sub (d3 : ℤ)
  obtain ⟨ca1, hca1⟩ := cube_sub (a1 : ℤ)
  obtain ⟨ca2, hca2⟩ := cube_sub (a2 : ℤ)
  obtain ⟨cd1, hcd1⟩ := cube_sub (d1 : ℤ)
  obtain ⟨cd2, hcd2⟩ := cube_sub (d2 : ℤ)
  obtain ⟨cd3, hcd3⟩ := cube_sub (d3 : ℤ)
  have ha : (a1 : ℤ) + a2 = d1 + d2 + d3 := by exact_mod_cast h
  rw [deg_eq d1 d2 d3 a1 a2 (ka1 + ka2 - kd1 - kd2 - kd3)
      (by linear_combination hka1 + hka2 - hkd1 - hkd2 - hkd3 + ha),
    gen_eq d1 d2 d3 a1 a2 (ca1 + ca2 - cd1 - cd2 - cd3 -
      ((a1 : ℤ) ^ 2 + (a2 : ℤ) ^ 2 - (d1 : ℤ) ^ 2 - (d2 : ℤ) ^ 2 - (d3 : ℤ) ^ 2))
      (by linear_combination hca1 + hca2 - hcd1 - hcd2 - hcd3 + ha)]
  simp only [hbHilb6, projBinom, fallingProd]
  push_cast
  linear_combination (3 * t) * (hka1 + hka2 - hkd1 - hkd2 - hkd3)
    - (hca1 + hca2 - hcd1 - hcd2 - hcd3) + (3 * t - 3 * (t + 2) ^ 2) * ha

theorem homog_minor {R : Type} [CommRing R] (F1 F2 F3 F4 : (Fin 4 → R) → R)
    (α β γ δ d : ℕ) (h1 : IsHomogDeg α F1) (h2 : IsHomogDeg β F2) (h3 : IsHomogDeg γ F3)
    (h4 : IsHomogDeg δ F4) (e1 : α + β = d) (e2 : γ + δ = d) :
    IsHomogDeg d (fun p => F1 p * F2 p - F3 p * F4 p) := by
  intro c p
  show F1 _ * F2 _ - F3 _ * F4 _ = _
  rw [h1 c p, h2 c p, h3 c p, h4 c p, ← e1]
  have e3 : c ^ (α + β) = c ^ γ * c ^ δ := by rw [← pow_add, e1, e2]
  rw [pow_add] at e3 ⊢
  linear_combination (F3 p * F4 p) * e3

theorem homog_minor_neg {R : Type} [CommRing R] (F1 F2 F3 F4 : (Fin 4 → R) → R)
    (α β γ δ d : ℕ) (h1 : IsHomogDeg α F1) (h2 : IsHomogDeg β F2) (h3 : IsHomogDeg γ F3)
    (h4 : IsHomogDeg δ F4) (e1 : α + β = d) (e2 : γ + δ = d) :
    IsHomogDeg d (fun p => -(F1 p * F2 p - F3 p * F4 p)) := by
  intro c p
  have := homog_minor F1 F2 F3 F4 α β γ δ d h1 h2 h3 h4 e1 e2 c p
  simp only at this ⊢
  rw [this]; ring

def wp (R : Type) [CommRing R] : Fin 4 → R := fun i => if i.val = 1 ∨ i.val = 3 then 1 else 0

end OMA.Aux_mo_114483

open OMA.S_mo_114483 OMA.Aux_mo_114483 in
theorem OMA.solution : type_of% @OMA.S_mo_114483.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N ds hN hl
    refine ⟨fun t => p1 N ds hN hl t, ?_⟩
    have h0 := p1 N ds hN hl 0
    linear_combination (-1 : ℤ) * h0
  · intro d1 d2 d3 a1 a2 h t
    exact p2 d1 d2 d3 a1 a2 h t
  · intro R _ h10
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro d1 d2 d3 a1 a2 M ⟨i1, i2, i3, i4, i5, i6, hs, h00, h10', h20, h01, h11, h21⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact homog_minor _ _ _ _ _ _ _ _ _ h10' h21 h20 h11 (by omega) (by omega)
      · exact homog_minor_neg _ _ _ _ _ _ _ _ _ h00 h21 h20 h01 (by omega) (by omega)
      · exact homog_minor _ _ _ _ _ _ _ _ _ h00 h11 h10' h01 (by omega) (by omega)
      · intro p; simp only [hbMinor1, hbMinor2, hbMinor3]; ring
      · intro p; simp only [hbMinor1, hbMinor2, hbMinor3]; ring
    · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨wp R, ?_⟩, by decide, by decide⟩
      · intro c p; simp [twistedCubicMat]
      · intro c p; simp [twistedCubicMat]
      · intro c p; simp [twistedCubicMat]
      · intro c p; simp [twistedCubicMat]
      · intro c p; simp [twistedCubicMat]
      · intro c p; simp [twistedCubicMat]
      · simp [hbMinor1, twistedCubicMat, wp, h10]
    · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨wp R, ?_⟩, by decide, by decide⟩
      · intro c p; simp [quarticMat66, mul_pow]
      · intro c p; simp [quarticMat66, mul_pow]
      · intro c p; simp [quarticMat66, mul_pow]
      · intro c p; simp [quarticMat66, mul_pow]
      · intro c p; simp [quarticMat66, mul_pow]
      · intro c p; simp [quarticMat66, mul_pow]
      · simp [hbMinor1, quarticMat66, wp, h10]
    · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨wp R, ?_⟩, by decide, by decide⟩
      · intro c p; simp [quarticMat57]
      · intro c p; simp [quarticMat57]
      · intro c p; simp [quarticMat57]
      · intro c p; simp [quarticMat57, mul_pow]
      · intro c p; simp [quarticMat57, mul_pow]
      · intro c p; simp [quarticMat57, mul_pow]
      · simp [hbMinor1, quarticMat57, wp, h10]
  · rintro ⟨f, hf⟩
    have h1 := hf 4 4 4 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := hf 4 4 4 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have e1 : hbGenus 4 4 4 6 6 = 17 := by decide
    have e2 : hbGenus 4 4 4 5 7 = 21 := by decide
    rw [e1] at h1; rw [e2] at h2; omega
  · intro d hd
    obtain ⟨k, hk⟩ := sq_sub (d : ℤ)
    have hc1 : ((2 * d - 1 : ℕ) : ℤ) = 2 * (d : ℤ) - 1 := by omega
    have hc2 : ((2 * d - 2 : ℕ) : ℤ) = 2 * (d : ℤ) - 2 := by omega
    rw [deg_eq d d d (d + 1) (2 * d - 1) ((d : ℤ) ^ 2 - d + 1) (by rw [hc1]; push_cast; ring),
      deg_eq d d d (d + 2) (2 * d - 2) ((d : ℤ) ^ 2 - 2 * d + 4) (by rw [hc2]; push_cast; ring),
      gen_eq d d d (d + 1) (2 * d - 1) ((d : ℤ) ^ 3 - 7 * k - 2)
        (by rw [hc1]; push_cast; linear_combination (-21 : ℤ) * hk),
      gen_eq d d d (d + 2) (2 * d - 2) ((d : ℤ) ^ 3 - 5 * (d : ℤ) ^ 2 + 10 * d - 8)
        (by rw [hc2]; push_cast; ring)]
    refine ⟨by ring, ?_⟩
    linear_combination (7 : ℤ) * hk
