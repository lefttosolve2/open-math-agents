import OMAStatements.S_mo_325127
import Mathlib

/-!
Near-quadratic constructions need only avoid isosceles triples with nonzero
determinant. Averaging a translated Behrend set in the linear encoding of
the square removes collinear midpoint triples at subpolynomial cost.
-/

namespace OMA.R_mo_325127_R1

open Finset OMA.S_mo_325127
open scoped BigOperators

private abbrev Point := ℤ × ℤ

private def InGrid (N : ℕ) (p : Point) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N

private def determinant (p q r : Point) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private def encode (N : ℕ) (p : Point) : ℤ := (p.1 - 1) * N + (p.2 - 1)

private theorem encode_bounds {N : ℕ} {p : Point} (hp : InGrid N p) :
    0 ≤ encode N p ∧ encode N p < (N ^ 2 : ℕ) := by
  rcases hp with ⟨hx₀, hx₁, hy₀, hy₁⟩
  have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_right hx₁ 1) (Nat.cast_nonneg N : 0 ≤ (N : ℤ))
  unfold encode
  push_cast
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx₀) (Nat.cast_nonneg N)) (sub_nonneg.mpr hy₀)
  · linarith

private theorem encode_inj {N : ℕ} {p q : Point} (hp : InGrid N p) (hq : InGrid N q)
    (he : encode N p = encode N q) : p = q := by
  have hstep {a b : ℤ} (h : a < b) : (N : ℤ) ≤ (b - a) * N := by
    calc
      (N : ℤ) = 1 * N := (one_mul _).symm
      _ ≤ (b - a) * N := mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg N)
  unfold encode at he
  have hlinear : (p.1 - q.1) * (N : ℤ) = q.2 - p.2 := by linarith
  have h₁ : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · have hh := hstep h
      nlinarith [hp.2.2.2, hq.2.2.1]
    · exact h
    · have hh := hstep h
      nlinarith [hp.2.2.1, hq.2.2.2]
  apply Prod.ext h₁
  rw [h₁, sub_self, zero_mul] at hlinear
  omega

private theorem midpoint_coordinates {p q r : Point} (hneq : q ≠ r)
    (he : d2 p q = d2 p r) (hz : determinant p q r = 0) :
    q.1 + r.1 = p.1 + p.1 ∧ q.2 + r.2 = p.2 + p.2 := by
  have hidentity : d2 q r * ((q.1 + r.1 - 2 * p.1) ^ 2 + (q.2 + r.2 - 2 * p.2) ^ 2) =
      (d2 p q - d2 p r) ^ 2 + 4 * determinant p q r ^ 2 := by
    unfold d2 determinant
    ring
  rw [he, hz] at hidentity
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hidentity
  rcases mul_eq_zero.mp hidentity with hzero | hzero
  · exfalso
    apply hneq
    unfold d2 at hzero
    exact Prod.ext (by nlinarith [sq_nonneg (q.2 - r.2)]) (by nlinarith [sq_nonneg (q.1 - r.1)])
  · constructor
    · nlinarith [sq_nonneg (q.2 + r.2 - 2 * p.2)]
    · nlinarith [sq_nonneg (q.1 + r.1 - 2 * p.1)]

private theorem translated_slice {N : ℕ} (hN : 1 ≤ N) {S : Finset Point}
    (hS : ∀ p ∈ S, InGrid N p) {A : Finset ℕ} (hA : A ⊆ range (N ^ 2)) :
    ∃ T ⊆ S, S.card * A.card ≤ 3 * N ^ 2 * T.card ∧
      ∃ t : ℤ, ∀ p ∈ T, ∃ a ∈ A, encode N p - t = (a : ℤ) := by
  classical
  let I := Icc (-(N ^ 2 : ℕ) : ℤ) ((N ^ 2 : ℕ) : ℤ)
  let P (p : Point) (t : ℤ) := ∃ a ∈ A, encode N p - t = (a : ℤ)
  let slice (t : ℤ) := S.filter fun p => P p t
  have hI : I.Nonempty := ⟨0, mem_Icc.mpr ⟨by simp, by positivity⟩⟩
  obtain ⟨t, _, ht⟩ := exists_max_image I (fun t => (slice t).card) hI
  have hrow (p : Point) (hp : p ∈ S) : A.card ≤ (I.filter (P p)).card := by
    let f (a : ℕ) := encode N p - (a : ℤ)
    have hinj : Function.Injective f := by
      intro a b h
      unfold f at h
      omega
    rw [← card_image_of_injective A hinj]
    apply card_le_card
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have henc := encode_bounds (hS p hp)
    have ha' : (a : ℤ) < (N ^ 2 : ℕ) := by exact_mod_cast mem_range.mp (hA ha)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold f; omega, by unfold f; omega⟩,
      a, ha, by unfold f; omega⟩
  have hcount : S.card * A.card ≤ ∑ u ∈ I, (slice u).card := by
    calc
      S.card * A.card = ∑ _p ∈ S, A.card := by simp
      _ ≤ ∑ p ∈ S, (I.filter (P p)).card := sum_le_sum hrow
      _ = ∑ u ∈ I, (slice u).card := by
        simp_rw [show ∀ p, (I.filter (P p)).card = ∑ u ∈ I, if P p u then 1 else 0 from
          fun p => (sum_boole (P p) I).symm]
        unfold slice
        simp_rw [show ∀ u, (S.filter (fun p => P p u)).card = ∑ p ∈ S, if P p u then 1 else 0 from
          fun u => (sum_boole (fun p => P p u) S).symm]
        exact sum_comm
  have hIc : I.card ≤ 3 * N ^ 2 := by
    change (Icc (-(N ^ 2 : ℕ) : ℤ) ((N ^ 2 : ℕ) : ℤ)).card ≤ _
    have hpos : 1 ≤ N ^ 2 := by nlinarith
    rw [Int.card_Icc]
    omega
  refine ⟨slice t, filter_subset _ _, hcount.trans ?_, t, fun p hp => (mem_filter.mp hp).2⟩
  calc
    (∑ u ∈ I, (slice u).card) ≤ ∑ _u ∈ I, (slice t).card := sum_le_sum ht
    _ = I.card * (slice t).card := by simp
    _ ≤ (3 * N ^ 2) * (slice t).card := Nat.mul_le_mul_right _ hIc

private theorem slice_isoscelesFree {N : ℕ} {S T : Finset Point} {A : Finset ℕ} {t : ℤ}
    (hS : ∀ p ∈ S, InGrid N p) (hsub : T ⊆ S)
    (hproper : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, determinant p q r ≠ 0 → d2 p q ≠ d2 p r)
    (hA : ThreeAPFree (A : Set ℕ))
    (ht : ∀ p ∈ T, ∃ a ∈ A, encode N p - t = (a : ℤ)) : IsoscelesFree T := by
  intro p hp q hq r hr hpq _ hqr he
  have hz : determinant p q r = 0 := by
    by_contra hne
    exact hproper p (hsub hp) q (hsub hq) r (hsub hr) hne he
  obtain ⟨hx, hy⟩ := midpoint_coordinates hqr he hz
  obtain ⟨a, ha, hea⟩ := ht q hq
  obtain ⟨b, hb, heb⟩ := ht p hp
  obtain ⟨c, hc, hec⟩ := ht r hr
  have hmid : encode N q + encode N r = encode N p + encode N p := by
    unfold encode
    linear_combination (N : ℤ) * hx + hy
  have hab : a = b := hA ha hb hc (by omega)
  apply hpq
  apply encode_inj (hS p (hsub hp)) (hS q (hsub hq))
  omega

/-- Near-quadratic grid sets that forbid equal legs only when the determinant is nonzero. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ S : Finset Point,
    (∀ p ∈ S, InGrid N p) ∧
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, determinant p q r ≠ 0 → d2 p q ≠ d2 p r) ∧
    (N : ℝ) ^ (2 - ε) ≤ S.card

/-- Progression-free subsets of an interval with arbitrarily small exponent loss. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∃ A ⊆ range M, ThreeAPFree (A : Set ℕ) ∧ (M : ℝ) ≤ (M : ℝ) ^ δ * A.card

theorem behrend_density : H2 := by
  intro δ hδ
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (Real.exp ((4 / δ) ^ 2))
  refine ⟨M₀, fun M hM => ?_⟩
  have hlarge : Real.exp ((4 / δ) ^ 2) ≤ M := hM₀.le.trans (by exact_mod_cast hM)
  have hpos : 0 < (M : ℝ) := (Real.exp_pos _).trans_le hlarge
  have hlog : (4 / δ) ^ 2 ≤ Real.log M := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlarge
  have hroot : 4 / δ ≤ Real.sqrt (Real.log M) := Real.le_sqrt_of_sq_le hlog
  have hroot' : 4 ≤ δ * Real.sqrt (Real.log M) := by
    have := (div_le_iff₀ hδ).mp hroot
    linarith
  have hlog' : 4 * Real.sqrt (Real.log M) ≤ Real.log M * δ := by
    have ht := mul_le_mul_of_nonneg_right hroot' (Real.sqrt_nonneg (Real.log M))
    have hs := Real.sq_sqrt ((sq_nonneg (4 / δ)).trans hlog)
    nlinarith
  obtain ⟨A, hA, hcard, hfree⟩ := rothNumberNat_spec M
  refine ⟨A, hA, hfree, ?_⟩
  have hbound := Behrend.roth_lower_bound (N := M)
  rw [← hcard] at hbound
  have hpow : 1 ≤ (M : ℝ) ^ δ * Real.exp (-4 * Real.sqrt (Real.log M)) := by
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    linarith
  calc
    (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
    _ ≤ (M : ℝ) * ((M : ℝ) ^ δ * Real.exp (-4 * Real.sqrt (Real.log M))) :=
      mul_le_mul_of_nonneg_left hpow hpos.le
    _ = (M : ℝ) ^ δ * ((M : ℝ) * Real.exp (-4 * Real.sqrt (Real.log M))) := by ring
    _ ≤ (M : ℝ) ^ δ * A.card := mul_le_mul_of_nonneg_left hbound (by positivity)

theorem main : H1 → H2 → type_of% @OMA.S_mo_325127.main := by
  intro hproper hbehrend ε hε
  obtain ⟨N₁, h₁⟩ := hproper (ε / 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := hbehrend (ε / 8) (by positivity)
  obtain ⟨N₃, h₃⟩ := exists_nat_gt ((3 : ℝ) ^ (4 / ε))
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun N hN => ?_⟩
  have hn : 1 ≤ N := (le_max_right N₃ 1).trans ((le_max_right _ _).trans hN)
  have hnreal : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hn₂ : N₂ ≤ N ^ 2 := by
    have hN₂ := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hN)
    exact hN₂.trans (by nlinarith)
  have hN₃ : (3 : ℝ) ^ (4 / ε) ≤ N := h₃.le.trans (by
    exact_mod_cast (le_max_left N₃ 1).trans ((le_max_right _ _).trans hN))
  obtain ⟨S, hS, hfree, hsize⟩ := h₁ N ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hN))
  obtain ⟨A, hA, hAP, hdensity⟩ := h₂ (N ^ 2) hn₂
  obtain ⟨T, hT, hretain, t, ht⟩ := translated_slice hn hS hA
  refine ⟨T, fun p hp => hS p (hT hp), slice_isoscelesFree hS hT hfree hAP ht, ?_⟩
  let e := (N : ℝ) ^ (ε / 4)
  have he₀ : 0 < e := Real.rpow_pos_of_pos hnreal _
  have he : 3 ≤ e := by
    have h := Real.rpow_le_rpow (by positivity) hN₃ (by positivity : 0 ≤ ε / 4)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), show (4 / ε) * (ε / 4) = 1 by field_simp, Real.rpow_one] at h
    exact h
  have hd : (N : ℝ) ^ 2 ≤ e * A.card := by
    push_cast at hdensity
    rw [← Real.rpow_natCast_mul hnreal.le (n := 2), Nat.cast_ofNat,
      show (2 : ℝ) * (ε / 8) = ε / 4 by ring] at hdensity
    exact hdensity
  have hr : (S.card : ℝ) * A.card ≤ 3 * (N : ℝ) ^ 2 * T.card := by exact_mod_cast hretain
  have hs : (S.card : ℝ) ≤ 3 * e * T.card := by
    have h := (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg S.card)).trans
      (show (S.card : ℝ) * (e * A.card) ≤ (3 * e * T.card) * (N : ℝ) ^ 2 by
        calc
          (S.card : ℝ) * (e * A.card) = e * ((S.card : ℝ) * A.card) := by ring
          _ ≤ e * (3 * (N : ℝ) ^ 2 * T.card) := mul_le_mul_of_nonneg_left hr he₀.le
          _ = (3 * e * T.card) * (N : ℝ) ^ 2 := by ring)
    exact le_of_mul_le_mul_right h (by positivity)
  have hcommon : (N : ℝ) ^ (2 - ε) * (e * e) = (N : ℝ) ^ (2 - ε / 2) := by
    unfold e
    rw [← Real.rpow_add hnreal, ← Real.rpow_add hnreal]
    congr 1
    ring
  refine le_of_mul_le_mul_right ?_ (mul_pos he₀ he₀)
  rw [hcommon]
  refine hsize.trans (hs.trans ?_)
  calc
    3 * e * T.card ≤ (e * e) * T.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he he₀.le) (Nat.cast_nonneg T.card)
    _ = T.card * (e * e) := mul_comm _ _

theorem noncollinear_iff : H1 ↔ (type_of% @OMA.S_mo_325127.main) := by
  refine ⟨fun h => main h behrend_density, ?_⟩
  intro h ε hε
  obtain ⟨N₀, hN₀⟩ := h ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨S, hS, hfree, hsize⟩ := hN₀ N hN
  refine ⟨S, hS, fun p hp q hq r hr hd => ?_, hsize⟩
  have pdq : p ≠ q := by rintro rfl; exact hd (by simp [determinant])
  have pdr : p ≠ r := by rintro rfl; exact hd (by simp [determinant])
  have qdr : q ≠ r := by rintro rfl; apply hd; unfold determinant; ring
  exact hfree p hp q hq r hr pdq pdr qdr

end OMA.R_mo_325127_R1
