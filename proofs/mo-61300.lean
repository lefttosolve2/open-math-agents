import OMAStatements.S_mo_61300
import Mathlib
open OMA.S_mo_61300

theorem OMA.S_mo_61300.sumNatEq : ∀ {n : ℕ} (f : Fin n → ℕ), sumNat f = ∑ i, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [Fin.sum_univ_succ, ← OMA.S_mo_61300.sumNatEq (fun i => f i.succ)]
    rfl

theorem OMA.S_mo_61300.sumFinEq {R : Type} [AddCommMonoid R] :
    ∀ {n : ℕ} (f : Fin n → R), sumFin f = ∑ i, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [Fin.sum_univ_succ, ← OMA.S_mo_61300.sumFinEq (fun i => f i.succ)]
    rfl

theorem OMA.S_mo_61300.sumNat3 (a : Fin 3 → ℕ) :
    sumNat a = a ⟨0, by decide⟩ + (a ⟨1, by decide⟩ + (a ⟨2, by decide⟩ + 0)) := rfl

theorem OMA.S_mo_61300.trip (a : Fin 3 → ℕ) :
    a = tripleNat (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) (a ⟨2, by decide⟩) := by
  funext i
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · rfl
  · rfl
  · rfl
  · omega

theorem OMA.S_mo_61300.FQ {R : Type} [CommRing R] (m : ℕ) (ξ : (Fin 3 → Nat) → R)
    (B0 B1 B2 : ℕ) : frobFermatQuintic m ξ (tripleNat B0 B1 B2) =
    if 1 ≤ B0 ∧ 1 ≤ B1 ∧ 1 ≤ B2 ∧ B0 + B1 + B2 = 2 * m + 5 then
      (if B0 % 2 = 1 ∧ B1 % 2 = 0 ∧ B2 % 2 = 0 then
        (ξ (tripleNat ((B0 + 5) / 2) (B1 / 2) (B2 / 2))) ^ 2 else 0) +
      (if B0 % 2 = 0 ∧ B1 % 2 = 1 ∧ B2 % 2 = 0 then
        (ξ (tripleNat (B0 / 2) ((B1 + 5) / 2) (B2 / 2))) ^ 2 else 0) +
      (if B0 % 2 = 0 ∧ B1 % 2 = 0 ∧ B2 % 2 = 1 then
        (ξ (tripleNat (B0 / 2) (B1 / 2) ((B2 + 5) / 2))) ^ 2 else 0)
    else 0 := rfl

theorem OMA.S_mo_61300.FC {R : Type} [CommRing R] (a3 b3 c3 d1 : R) (ξ : (Fin 3 → Nat) → R)
    (B0 B1 B2 : ℕ) : frobPlaneCubic a3 b3 c3 d1 ξ (tripleNat B0 B1 B2) =
    if 1 ≤ B0 ∧ 1 ≤ B1 ∧ 1 ≤ B2 ∧ B0 + B1 + B2 = 3 then
      (if B0 % 2 = 1 ∧ B1 % 2 = 0 ∧ B2 % 2 = 0 then
        a3 * (ξ (tripleNat ((B0 + 3) / 2) (B1 / 2) (B2 / 2))) ^ 2 else 0) +
      (if B0 % 2 = 0 ∧ B1 % 2 = 1 ∧ B2 % 2 = 0 then
        b3 * (ξ (tripleNat (B0 / 2) ((B1 + 3) / 2) (B2 / 2))) ^ 2 else 0) +
      (if B0 % 2 = 0 ∧ B1 % 2 = 0 ∧ B2 % 2 = 1 then
        c3 * (ξ (tripleNat (B0 / 2) (B1 / 2) ((B2 + 3) / 2))) ^ 2 else 0) +
      (if B0 % 2 = 1 ∧ B1 % 2 = 1 ∧ B2 % 2 = 1 then
        d1 * (ξ (tripleNat ((B0 + 1) / 2) ((B1 + 1) / 2) ((B2 + 1) / 2))) ^ 2 else 0)
    else 0 := rfl

def OMA.S_mo_61300.xi0 (R : Type) [CommRing R] : (Fin 3 → Nat) → R := fun a =>
  if a ⟨0, by decide⟩ = 2 ∧ a ⟨1, by decide⟩ = 2 ∧ a ⟨2, by decide⟩ = 2 then 1 else 0

theorem OMA.S_mo_61300.X0 (R : Type) [CommRing R] (X Y Z : ℕ) :
    OMA.S_mo_61300.xi0 R (tripleNat X Y Z) = if X = 2 ∧ Y = 2 ∧ Z = 2 then 1 else 0 := rfl

theorem OMA.S_mo_61300.tripEq (X Y Z : ℕ) (a : Fin 3 → ℕ) (h0 : X = a ⟨0, by decide⟩)
    (h1 : Y = a ⟨1, by decide⟩) (h2 : Z = a ⟨2, by decide⟩) : tripleNat X Y Z = a := by
  conv_rhs => rw [OMA.S_mo_61300.trip a]
  rw [h0, h1, h2]

theorem OMA.S_mo_61300.Q1 {R : Type} [CommRing R] (m : ℕ) (ξ : (Fin 3 → Nat) → R)
    (a : Fin 3 → ℕ) (ha : IsNegBasis 2 (m + 5) a)
    (h3 : 3 ≤ a ⟨0, by decide⟩ ∨ 3 ≤ a ⟨1, by decide⟩ ∨ 3 ≤ a ⟨2, by decide⟩) :
    ∃ b, frobFermatQuintic m ξ b = ξ a ^ 2 := by
  obtain ⟨hpos, hsum⟩ := ha
  rw [OMA.S_mo_61300.sumNat3] at hsum
  have p0 := hpos ⟨0, by decide⟩
  have p1 := hpos ⟨1, by decide⟩
  have p2 := hpos ⟨2, by decide⟩
  rcases h3 with h | h | h
  · refine ⟨tripleNat (2 * a ⟨0, by decide⟩ - 5) (2 * a ⟨1, by decide⟩) (2 * a ⟨2, by decide⟩), ?_⟩
    rw [OMA.S_mo_61300.FQ, if_pos (by omega), if_pos (by omega), if_neg (by omega),
      if_neg (by omega), add_zero, add_zero,
      OMA.S_mo_61300.tripEq _ _ _ a (by omega) (by omega) (by omega)]
  · refine ⟨tripleNat (2 * a ⟨0, by decide⟩) (2 * a ⟨1, by decide⟩ - 5) (2 * a ⟨2, by decide⟩), ?_⟩
    rw [OMA.S_mo_61300.FQ, if_pos (by omega), if_neg (by omega), if_pos (by omega),
      if_neg (by omega), zero_add, add_zero,
      OMA.S_mo_61300.tripEq _ _ _ a (by omega) (by omega) (by omega)]
  · refine ⟨tripleNat (2 * a ⟨0, by decide⟩) (2 * a ⟨1, by decide⟩) (2 * a ⟨2, by decide⟩ - 5), ?_⟩
    rw [OMA.S_mo_61300.FQ, if_pos (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), zero_add, zero_add,
      OMA.S_mo_61300.tripEq _ _ _ a (by omega) (by omega) (by omega)]

theorem OMA.S_mo_61300.part1 (R : Type) [CommRing R] (d p e m Δ : Nat) (hp : 2 ≤ p)
    (hΔ : Δ < p ^ e) (hred : ∀ x : R, x ^ p = 0 → x = 0) (ξ : (Fin (d + 1) → Nat) → R)
    (htop : IsTopCechClass d m ξ) :
    IsTopCechClass d (p ^ e * m - Δ) (frobShiftTopCech d p e Δ ξ) ∧
      ((∀ b, frobShiftTopCech d p e Δ ξ b = 0) → ∀ a, ξ a = 0) := by
  have hq1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ (by omega)
  have hredq : ∀ (k : ℕ) (x : R), x ^ (p ^ k) = 0 → x = 0 := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      apply ih
      apply hred
      rw [← pow_mul, ← pow_succ]
      exact hx
  have FS : ∀ b, frobShiftTopCech d p e Δ ξ b =
      if (b ⟨0, Nat.zero_lt_succ d⟩ + Δ) % p ^ e = 0 ∧ (∀ i : Fin d, b i.succ % p ^ e = 0) then
        (ξ (fun i => if i.val = 0 then (b ⟨0, Nat.zero_lt_succ d⟩ + Δ) / p ^ e
          else b i / p ^ e)) ^ (p ^ e)
      else 0 := fun b => rfl
  constructor
  · intro b hb
    rw [FS]
    split_ifs with hc
    · obtain ⟨hc0, hci⟩ := hc
      have hz : ξ (fun i => if i.val = 0 then (b ⟨0, Nat.zero_lt_succ d⟩ + Δ) / p ^ e
          else b i / p ^ e) = 0 := by
        apply htop
        rintro ⟨hpos, hsum⟩
        apply hb
        have hx0 := hpos 0
        simp only [Fin.val_zero, if_true] at hx0
        have hdm0 := Nat.div_add_mod (b ⟨0, Nat.zero_lt_succ d⟩ + Δ) (p ^ e)
        rw [hc0, add_zero] at hdm0
        have hge : p ^ e ≤ p ^ e * ((b ⟨0, Nat.zero_lt_succ d⟩ + Δ) / p ^ e) :=
          Nat.le_mul_of_pos_right _ hx0
        have hsucc : ∀ j : Fin d, b j.succ = p ^ e * (b j.succ / p ^ e) := fun j =>
          (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hci j))).symm
        refine ⟨fun i => ?_, ?_⟩
        · refine Fin.cases ?_ (fun j => ?_) i
          · show 1 ≤ b ⟨0, Nat.zero_lt_succ d⟩
            omega
          · have hj := hpos j.succ
            simp only [Fin.val_succ, Nat.add_one_ne_zero, if_false] at hj
            rw [hsucc j]
            exact le_trans hq1 (Nat.le_mul_of_pos_right _ hj)
        · rw [OMA.S_mo_61300.sumNatEq, Fin.sum_univ_succ] at hsum ⊢
          simp only [Fin.val_zero, if_true, Fin.val_succ, Nat.add_one_ne_zero, if_false] at hsum
          have hS : ∑ j : Fin d, b j.succ = p ^ e * ∑ j : Fin d, b j.succ / p ^ e := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun j _ => hsucc j)
          have hm : p ^ e * m = p ^ e * ((b ⟨0, Nat.zero_lt_succ d⟩ + Δ) / p ^ e) +
              p ^ e * ∑ j : Fin d, b j.succ / p ^ e := by
            rw [← hsum, mul_add]
          show b ⟨0, Nat.zero_lt_succ d⟩ + ∑ j : Fin d, b j.succ = p ^ e * m - Δ
          omega
      rw [hz, zero_pow (by omega)]
    · rfl
  · intro hall a
    by_contra hne
    have hna : IsNegBasis d m a := by
      by_contra h
      exact hne (htop a h)
    obtain ⟨hpos, hsum⟩ := hna
    have ha0 := hpos 0
    have hge : p ^ e ≤ p ^ e * a 0 := Nat.le_mul_of_pos_right _ ha0
    have hb := hall (fun i => if i.val = 0 then p ^ e * a i - Δ else p ^ e * a i)
    rw [FS] at hb
    have e0 : (fun i : Fin (d + 1) => if i.val = 0 then p ^ e * a i - Δ else p ^ e * a i)
        ⟨0, Nat.zero_lt_succ d⟩ + Δ = p ^ e * a 0 := by
      show p ^ e * a 0 - Δ + Δ = p ^ e * a 0
      omega
    rw [e0, if_pos ⟨Nat.mul_mod_right _ _, fun i => by
      show (if (i.succ : Fin (d + 1)).val = 0 then p ^ e * a i.succ - Δ else p ^ e * a i.succ) %
        p ^ e = 0
      rw [if_neg (by simp)]
      exact Nat.mul_mod_right _ _⟩] at hb
    have hdec : (fun i : Fin (d + 1) => if i.val = 0 then p ^ e * a 0 / p ^ e else
        (fun i : Fin (d + 1) => if i.val = 0 then p ^ e * a i - Δ else p ^ e * a i) i / p ^ e) =
        a := by
      funext i
      by_cases hi : i.val = 0
      · have : i = 0 := Fin.ext hi
        subst this
        simp only [Fin.val_zero, if_true]
        exact Nat.mul_div_cancel_left _ (by omega)
      · simp only [hi, if_false]
        exact Nat.mul_div_cancel_left _ (by omega)
    rw [hdec] at hb
    exact hne (hredq e _ hb)

/-- (1) A Frobenius preimage of a negative basis monomial is again a negative basis monomial
(divide exponents by q = p^e, using Δ < q), and every basis monomial has an explicit image
ξ(a)^q, so reducedness gives injectivity. (2) In characteristic 2, 5 = 1 and reducedness gives
smoothness; a class of degree m + 5 ≥ 7 or a degree-6 class other than x⁻²y⁻²z⁻² has an exponent
≥ 3, and the matching parity monomial b = (2a₀ − 5, 2a₁, 2a₂) (or its permutations) isolates
ξ(a)², while x⁻²y⁻²z⁻² is never hit. (3) For cubics only b = (1,1,1) occurs and it sees only the
xyz coefficient. (4) Kernels propagate along the iterates, and Σ η·F ξ = Σ Tr η · φ ξ by swapping
sums, so testing against preimages of basis vectors shows φ(ξ_j) = 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_61300.main := by
  refine ⟨fun R _ d p e m Δ hp hΔ hred ξ htop =>
    OMA.S_mo_61300.part1 R d p e m Δ hp hΔ hred ξ htop, ?_, ?_, ?_⟩
  · intro R _ h2 h01 hred
    have top0 : IsTopCechClass 2 6 (OMA.S_mo_61300.xi0 R) := by
      intro a hna
      show (if a ⟨0, by decide⟩ = 2 ∧ a ⟨1, by decide⟩ = 2 ∧ a ⟨2, by decide⟩ = 2 then 1 else 0) = 0
      rw [if_neg]
      rintro ⟨e0, e1, e2⟩
      apply hna
      refine ⟨fun i => ?_, ?_⟩
      · rcases i with ⟨_ | _ | _ | n, hi⟩
        · show 1 ≤ a ⟨0, hi⟩
          omega
        · show 1 ≤ a ⟨1, hi⟩
          omega
        · show 1 ≤ a ⟨2, hi⟩
          omega
        · omega
      · rw [OMA.S_mo_61300.sumNat3]
        omega
    refine ⟨fun x y z hx hy hz => ⟨?_, ?_, ?_⟩, ⟨OMA.S_mo_61300.xi0 R, top0,
      ⟨tripleNat 2 2 2, by rw [OMA.S_mo_61300.X0, if_pos ⟨rfl, rfl, rfl⟩]; exact h01⟩,
      fun b => ?_, fun ξ htop => ⟨fun hall => ?_, fun hc => ?_⟩⟩, ?_⟩
    · have h4 : x ^ 4 = 0 := by linear_combination hx - 2 * x ^ 4 * h2
      exact hred _ (hred _ (by linear_combination h4))
    · have h4 : y ^ 4 = 0 := by linear_combination hy - 2 * y ^ 4 * h2
      exact hred _ (hred _ (by linear_combination h4))
    · have h4 : z ^ 4 = 0 := by linear_combination hz - 2 * z ^ 4 * h2
      exact hred _ (hred _ (by linear_combination h4))
    · rw [OMA.S_mo_61300.trip b, OMA.S_mo_61300.FQ]
      simp only [OMA.S_mo_61300.X0]
      split_ifs <;> first | omega | simp
    · refine ⟨ξ (tripleNat 2 2 2), fun a => ?_⟩
      by_cases hna : IsNegBasis 2 6 a
      · by_cases h222 : a ⟨0, by decide⟩ = 2 ∧ a ⟨1, by decide⟩ = 2 ∧ a ⟨2, by decide⟩ = 2
        · have ha : tripleNat 2 2 2 = a :=
            OMA.S_mo_61300.tripEq _ _ _ a h222.1.symm h222.2.1.symm h222.2.2.symm
          rw [← ha, OMA.S_mo_61300.X0, if_pos ⟨rfl, rfl, rfl⟩, mul_one]
        · have hx0 : OMA.S_mo_61300.xi0 R a = 0 := if_neg h222
          rw [hx0, mul_zero]
          have hn := hna
          obtain ⟨hpos, hsum⟩ := hn
          rw [OMA.S_mo_61300.sumNat3] at hsum
          have p0 := hpos ⟨0, by decide⟩
          have p1 := hpos ⟨1, by decide⟩
          have p2 := hpos ⟨2, by decide⟩
          obtain ⟨b, hb⟩ := OMA.S_mo_61300.Q1 1 ξ a hna (by omega)
          have := hall b
          rw [hb] at this
          exact hred _ this
      · rw [htop a hna, top0 a hna, mul_zero]
    · obtain ⟨c, hc⟩ := hc
      intro b
      rw [OMA.S_mo_61300.trip b, OMA.S_mo_61300.FQ]
      simp only [hc, OMA.S_mo_61300.X0]
      split_ifs <;> first | omega | simp
    · intro m hm ξ htop hall a
      by_cases hna : IsNegBasis 2 (m + 5) a
      · have hn := hna
        obtain ⟨hpos, hsum⟩ := hn
        rw [OMA.S_mo_61300.sumNat3] at hsum
        obtain ⟨b, hb⟩ := OMA.S_mo_61300.Q1 m ξ a hna (by omega)
        have := hall b
        rw [hb] at this
        exact hred _ this
      · exact htop a hna
  · intro R _ hred
    refine ⟨fun ξ _ b => ?_, fun ξ htop hall a => ?_⟩
    · rw [OMA.S_mo_61300.trip b, OMA.S_mo_61300.FC]
      split_ifs <;> first | omega | simp
    · by_cases hna : IsNegBasis 2 3 a
      · have hn := hna
        obtain ⟨hpos, hsum⟩ := hn
        rw [OMA.S_mo_61300.sumNat3] at hsum
        have p0 := hpos ⟨0, by decide⟩
        have p1 := hpos ⟨1, by decide⟩
        have p2 := hpos ⟨2, by decide⟩
        have ha : tripleNat 1 1 1 = a :=
          OMA.S_mo_61300.tripEq _ _ _ a (by omega) (by omega) (by omega)
        have hb := hall (tripleNat 1 1 1)
        rw [OMA.S_mo_61300.FC, if_pos (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega)] at hb
        have e : tripleNat ((1 + 1) / 2) ((1 + 1) / 2) ((1 + 1) / 2) = a := ha
        rw [e, zero_add, zero_add, zero_add, one_mul] at hb
        exact hred _ hb
      · exact htop a hna
  · refine ⟨?_, ?_⟩
    · intro V z F hF e1 e2 hle x hx
      induction e2, hle using Nat.le_induction with
      | base => exact hx
      | succ n _ ih =>
        show F n (iterMap V F n x) = z (n + 1)
        rw [ih, hF]
    · intro R _ n m M φ
      have ident : ∀ (η : Fin m → R) (ξ : Fin n → R),
          sumFin (fun i => η i * semilinearFrob M φ ξ i) =
          sumFin (fun j => cartierTrace M η j * φ (ξ j)) := by
        intro η ξ
        simp only [OMA.S_mo_61300.sumFinEq, semilinearFrob, cartierTrace, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
      have inj : (∀ x : R, φ x = 0 → x = 0) →
          (∀ w : Fin n → R, ∃ η : Fin m → R, cartierTrace M η = w) →
          ∀ ξ : Fin n → R, (∀ i, semilinearFrob M φ ξ i = 0) → ∀ j, ξ j = 0 := by
        intro hφ hs ξ hF j
        obtain ⟨η, hη⟩ := hs (Pi.single j 1)
        have key := ident η ξ
        rw [hη] at key
        simp [OMA.S_mo_61300.sumFinEq, hF, Pi.single_apply] at key
        first | exact hφ _ key | exact hφ _ key.symm
      exact ⟨ident, inj, fun _ hφ ⟨ξ, ⟨j, hj⟩, hF⟩ hs => hj (inj hφ hs ξ hF j)⟩
