import OMAStatements.S_oeis_a329515
import Mathlib

/-!
# Proof of OEIS A329515: Coordination sequences of odd honeycomb cylinders

We establish the generating function identities for the honeycomb cylinder
coordination sequences with translations `(1, 0)` and `(n + 1, n)` (`n > 0`).

1. We characterize `reached r (x, y) = true` as the hexagon
   `lo r ≤ x ≤ hi r`, `lo r ≤ y ≤ hi r`, `lo r ≤ x + y ≤ hi r`
   where `lo r = -((r + 1) / 2)` and `hi r = r / 2`.
2. By convexity of this hexagon along any positive translation `(u, v)`, every
   orbit in `ball u v r` has a unique maximal representative in `endpoints r`,
   giving `(ball u v r).card = (endpoints r).card - (A u v r).card` where
   `A u v r` is the set of points `p ∈ endpoints r` with `p + (u, v) ∈ endpoints r`.
3. For `(1, 0)`, the projection `Prod.snd` identifies `ball 1 0 r` with
   `Finset.Icc (lo r) (hi r)` of size `r + 1`.
4. For `(n + 1, n)`, decomposing `endpoints (r + 1) \ endpoints r` and
   `A (n + 1) n (r + 1) \ A (n + 1) n r` into three disjoint boundary segments
   yields the exact values of `sphere (n + 1) n r`, matching `numerator (2 * n + 1)`.
-/

namespace OMA.P_oeis_a329515

open OMA.S_oeis_a329515

private def lo (r : Nat) : ℤ := -(((r + 1) / 2 : Nat) : ℤ)
private def hi (r : Nat) : ℤ := ((r / 2 : Nat) : ℤ)

private lemma lo_le_zero (r : Nat) : lo r ≤ 0 := by
  unfold lo; omega

private lemma zero_le_hi (r : Nat) : 0 ≤ hi r := by
  unfold hi; omega

private lemma hi_sub_lo (r : Nat) : hi r - lo r = (r : ℤ) := by
  unfold lo hi; omega

private lemma lo_succ_even {r : Nat} (h : r % 2 = 0) : lo (r + 1) = lo r - 1 := by
  unfold lo; omega

private lemma hi_succ_even {r : Nat} (h : r % 2 = 0) : hi (r + 1) = hi r := by
  unfold hi; omega

private lemma lo_succ_odd {r : Nat} (h : r % 2 ≠ 0) : lo (r + 1) = lo r := by
  unfold lo; omega

private lemma hi_succ_odd {r : Nat} (h : r % 2 ≠ 0) : hi (r + 1) = hi r + 1 := by
  unfold hi; omega

private lemma reached_iff (r : Nat) (p : Point) :
    reached r p = true ↔
      lo r ≤ p.1 ∧ p.1 ≤ hi r ∧ lo r ≤ p.2 ∧ p.2 ≤ hi r ∧
      lo r ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ hi r := by
  induction r generalizing p with
  | zero =>
    simp [reached, lo, hi, Prod.ext_iff]
    omega
  | succ r ih =>
    rcases p with ⟨x, y⟩
    by_cases he : r % 2 = 0
    · have hlo : lo (r + 1) = lo r - 1 := lo_succ_even he
      have hhi : hi (r + 1) = hi r := hi_succ_even he
      have hsum : hi r + lo r = 0 := by unfold lo hi; omega
      simp only [reached, he, ↓reduceIte, Bool.or_eq_true, ih]
      constructor
      · rintro ((h | h) | h) <;> omega
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        by_cases hx : x = lo r - 1
        · left; right; omega
        · by_cases hy : y = lo r - 1
          · right; omega
          · by_cases hxy : x + y = lo r - 1
            · left; right; omega
            · left; left; omega
    · have hlo : lo (r + 1) = lo r := lo_succ_odd he
      have hhi : hi (r + 1) = hi r + 1 := hi_succ_odd he
      have hsum : hi r + lo r = -1 := by unfold lo hi; omega
      have hhi0 : 0 ≤ hi r := zero_le_hi r
      simp only [reached, he, ↓reduceIte, Bool.or_eq_true, ih]
      constructor
      · rintro ((h | h) | h) <;> omega
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        by_cases hx : x = hi r + 1
        · left; right; omega
        · by_cases hy : y = hi r + 1
          · right; omega
          · by_cases hxy : x + y = hi r + 1
            · left; right; omega
            · left; left; omega

private lemma mem_endpoints (r : Nat) (p : Point) :
    p ∈ endpoints r ↔
      lo r ≤ p.1 ∧ p.1 ≤ hi r ∧ lo r ≤ p.2 ∧ p.2 ≤ hi r ∧
      lo r ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ hi r := by
  simp only [endpoints, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, reached_iff]
  have h1 : -(r : ℤ) ≤ lo r := by unfold lo; omega
  have h2 : hi r ≤ (r : ℤ) := by unfold hi; omega
  omega

private lemma endpoints_subset_succ (r : Nat) : endpoints r ⊆ endpoints (r + 1) := by
  intro p hp
  rw [mem_endpoints] at hp ⊢
  have h1 : lo (r + 1) ≤ lo r := by unfold lo; omega
  have h2 : hi r ≤ hi (r + 1) := by unfold hi; omega
  omega

private lemma endpoints_mono {r s : Nat} (h : r ≤ s) : endpoints r ⊆ endpoints s := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (endpoints_subset_succ _)

private lemma ball_mono {u v r s : Nat} (h : r ≤ s) : ball u v r ⊆ ball u v s := by
  unfold ball
  classical exact Finset.image_subset_image (endpoints_mono h)

private lemma sphere_eq_sub {u v r : Nat} (hr : 2 ≤ r) :
    sphere u v r = (ball u v r).card - (ball u v (r - 2)).card := by
  classical
  unfold sphere
  have hlt : ¬ r < 2 := by omega
  simp only [hlt, ↓reduceIte]
  exact Finset.card_sdiff_of_subset (ball_mono (by omega : r - 2 ≤ r))

private lemma card_ball_one_zero (r : Nat) : (ball 1 0 r).card = r + 1 := by
  have himg : (endpoints r).image Prod.snd = Finset.Icc (lo r) (hi r) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_Icc, mem_endpoints]
    constructor
    · rintro ⟨p, hp, rfl⟩; omega
    · intro hy
      refine ⟨(0, y), ?_, rfl⟩
      have hlo := lo_le_zero r
      have hhi := zero_le_hi r
      omega
  have hcard : (ball 1 0 r).card = ((endpoints r).image Prod.snd).card := by
    unfold ball
    classical
    refine Finset.card_bij (fun q _ => Quotient.liftOn q Prod.snd (by
      rintro p1 p2 ⟨k, _, h2⟩
      simp only [Nat.cast_zero, mul_zero, add_zero] at h2
      exact h2)) ?_ ?_ ?_
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact Finset.mem_image_of_mem Prod.snd hp
    · intro q1 _ q2 _ heq
      refine Quotient.inductionOn₂ q1 q2 (fun p1 p2 h => ?_) heq
      apply Quotient.sound
      refine ⟨p1.1 - p2.1, ?_, ?_⟩
      · simp
      · simpa using h
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      exact ⟨Quotient.mk (orbit 1 0) p, Finset.mem_image_of_mem _ hp, rfl⟩
  rw [hcard, himg, Int.card_Icc]
  have h := hi_sub_lo r
  omega

private lemma sphere_one_zero (r : Nat) : sphere 1 0 r = if r = 0 then 1 else 2 := by
  rcases r with _ | _ | r
  · simp [sphere, card_ball_one_zero]
  · simp [sphere, card_ball_one_zero]
  · rw [sphere_eq_sub (by omega), card_ball_one_zero, card_ball_one_zero]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    omega

private lemma first_conjunct : (1 - PowerSeries.X) * growth 1 0 = 1 + PowerSeries.X := by
  ext k
  rw [sub_mul, one_mul, map_sub, map_add, growth, PowerSeries.coeff_mk]
  cases k with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul, sphere_one_zero]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    cases k with
    | zero =>
      simp [sphere_one_zero]
    | succ k =>
      simp [sphere_one_zero, PowerSeries.coeff_X]

/-! ### Convexity bijection for general `(u, v)` with `u + v > 0` -/

private noncomputable def shiftedSet (u v r : Nat) : Finset Point := by
  classical exact (endpoints r).filter (fun p => (p.1 + (u : ℤ), p.2 + (v : ℤ)) ∈ endpoints r)

private lemma exists_max_in_orbit {u v r : Nat} (huv : 0 < u + v) {p : Point}
    (hp : p ∈ endpoints r) :
    ∃ k : Nat, (p.1 + (k : ℤ) * u, p.2 + (k : ℤ) * v) ∈ endpoints r ∧
      (p.1 + ((k + 1 : Nat) : ℤ) * u, p.2 + ((k + 1 : Nat) : ℤ) * v) ∉ endpoints r := by
  have hbound : ∃ K : Nat, (p.1 + (K : ℤ) * u, p.2 + (K : ℤ) * v) ∉ endpoints r := by
    refine ⟨(hi r - (p.1 + p.2)).toNat + 1, ?_⟩
    rw [mem_endpoints]
    intro h
    have : (p.1 + p.2) + ((hi r - (p.1 + p.2)).toNat + 1 : ℤ) * (u + v : ℤ) ≤ hi r := by
      have h6 := h.2.2.2.2.2
      push_cast at h6 ⊢
      linarith
    have hpos : (1 : ℤ) ≤ (u + v : ℤ) := by omega
    have hmul : ((hi r - (p.1 + p.2)).toNat + 1 : ℤ) * 1 ≤
        ((hi r - (p.1 + p.2)).toNat + 1 : ℤ) * (u + v : ℤ) :=
      mul_le_mul_of_nonneg_left hpos (by omega)
    omega
  let K := Nat.find hbound
  have hK : (p.1 + (K : ℤ) * u, p.2 + (K : ℤ) * v) ∉ endpoints r := Nat.find_spec hbound
  have hKpos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0] at hK
    simp only [Nat.cast_zero, zero_mul, add_zero] at hK
    exact hK hp
  refine ⟨K - 1, ?_, ?_⟩
  · have hlt : K - 1 < K := by omega
    have hnot := Nat.find_min hbound hlt
    push Not at hnot
    exact hnot
  · have hsub : K - 1 + 1 = K := by omega
    rw [hsub]
    exact hK

private lemma card_ball_eq_sub {u v r : Nat} (huv : 0 < u + v) :
    (ball u v r).card = (endpoints r).card - (shiftedSet u v r).card := by
  classical
  let maxSet := (endpoints r).filter (fun p => (p.1 + (u : ℤ), p.2 + (v : ℤ)) ∉ endpoints r)
  have hcard_max : maxSet.card = (endpoints r).card - (shiftedSet u v r).card := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := endpoints r) (p := fun p => (p.1 + (u : ℤ), p.2 + (v : ℤ)) ∈ endpoints r)
    change (shiftedSet u v r).card + maxSet.card = (endpoints r).card at hsum
    omega
  rw [← hcard_max]
  symm
  refine Finset.card_bij (fun p _ => Quotient.mk (orbit u v) p) ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
  · intro p1 hp1 p2 hp2 heq
    have h1 := Finset.mem_filter.mp hp1
    have h2 := Finset.mem_filter.mp hp2
    have horb : (orbit u v).r p1 p2 := Quotient.exact heq
    rcases horb with ⟨k, hx, hy⟩
    have hm1 := (mem_endpoints r p1).mp h1.1
    have hm2 := (mem_endpoints r p2).mp h2.1
    by_cases hk0 : k = 0
    · subst hk0
      ext <;> simp_all
    · by_cases hkpos : 0 < k
      · exfalso
        apply h2.2
        rw [mem_endpoints]
        have hu : (u : ℤ) ≤ k * (u : ℤ) := le_mul_of_one_le_left (Nat.cast_nonneg u) (by omega)
        have hv : (v : ℤ) ≤ k * (v : ℤ) := le_mul_of_one_le_left (Nat.cast_nonneg v) (by omega)
        omega
      · exfalso
        apply h1.2
        rw [mem_endpoints]
        have hkneg : k ≤ -1 := by omega
        have hu : k * (u : ℤ) ≤ -(u : ℤ) := by nlinarith
        have hv : k * (v : ℤ) ≤ -(v : ℤ) := by nlinarith
        omega
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases exists_max_in_orbit huv hp with ⟨k, hmem, hnot⟩
    refine ⟨(p.1 + (k : ℤ) * u, p.2 + (k : ℤ) * v), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      have hstep : (p.1 + (k : ℤ) * u + (u : ℤ), p.2 + (k : ℤ) * v + (v : ℤ)) =
          (p.1 + ((k + 1 : Nat) : ℤ) * u, p.2 + ((k + 1 : Nat) : ℤ) * v) := by
        ext <;> push_cast <;> ring
      rw [hstep]
      exact hnot
    · apply Quotient.sound
      exact ⟨(k : ℤ), rfl, rfl⟩

/-! ### Three-segment boundary increments -/

private lemma card_union3 {α : Type*} [DecidableEq α] {s1 s2 s3 : Finset α}
    (h12 : Disjoint s1 s2) (h13 : Disjoint s1 s3) (h23 : Disjoint s2 s3) :
    (s1 ∪ s2 ∪ s3).card = s1.card + s2.card + s3.card := by
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.card_union_of_disjoint h12]

private lemma card_endpoints_succ (r : Nat) :
    (endpoints (r + 1)).card = (endpoints r).card + 3 * (r / 2) + if r % 2 = 0 then 2 else 4 := by
  classical
  have hsub : endpoints r ⊆ endpoints (r + 1) := endpoints_subset_succ r
  have hsdiff : (endpoints (r + 1)).card = (endpoints r).card + (endpoints (r + 1) \ endpoints r).card := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  rw [hsdiff]
  set m : Nat := r / 2
  by_cases he : r % 2 = 0
  · simp only [he, ↓reduceIte]
    have hlo : lo r = -(m : ℤ) := by unfold lo; omega
    have hhi : hi r = (m : ℤ) := by unfold hi; omega
    have hlo' : lo (r + 1) = -(m : ℤ) - 1 := by rw [lo_succ_even he, hlo]
    have hhi' : hi (r + 1) = (m : ℤ) := by rw [hi_succ_even he, hhi]
    let s1 : Finset Point := (Finset.Icc (0 : ℤ) (m : ℤ)).image (fun y => (-(m : ℤ) - 1, y))
    let s2 : Finset Point := (Finset.Icc (0 : ℤ) (m : ℤ)).image (fun x => (x, -(m : ℤ) - 1))
    let s3 : Finset Point := (Finset.Icc (-(m : ℤ)) (-1 : ℤ)).image (fun x => (x, -(m : ℤ) - 1 - x))
    have heq : endpoints (r + 1) \ endpoints r = s1 ∪ s2 ∪ s3 := by
      ext ⟨x, y⟩
      simp only [Finset.mem_sdiff, mem_endpoints, hlo, hhi, hlo', hhi',
        Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, s1, s2, s3]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, hnot⟩
        by_cases hx : x = -(m : ℤ) - 1
        · left; left; exact ⟨y, by omega, by omega⟩
        · by_cases hy : y = -(m : ℤ) - 1
          · left; right; exact ⟨x, by omega, by omega⟩
          · right; exact ⟨x, by omega, by omega⟩
      · rintro ((⟨y', hy', rfl, rfl⟩ | ⟨x', hx', rfl, rfl⟩) | ⟨x', hx', rfl, rfl⟩) <;> omega
    have h12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_Icc, s1, s2]
      rintro ⟨x, y⟩ ⟨y', hy', h1⟩ ⟨x', hx', h2⟩
      simp only [Prod.mk.injEq] at h1 h2; omega
    have h13 : Disjoint s1 s3 := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_Icc, s1, s3]
      rintro ⟨x, y⟩ ⟨y', hy', h1⟩ ⟨x', hx', h2⟩
      simp only [Prod.mk.injEq] at h1 h2; omega
    have h23 : Disjoint s2 s3 := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_Icc, s2, s3]
      rintro ⟨x, y⟩ ⟨x1, hx1, h1⟩ ⟨x2, hx2, h2⟩
      simp only [Prod.mk.injEq] at h1 h2; omega
    have hc1 : s1.card = m + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]; omega
    have hc2 : s2.card = m + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]; omega
    have hc3 : s3.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]; omega
    rw [heq, card_union3 h12 h13 h23, hc1, hc2, hc3]; omega
  · simp only [he, ↓reduceIte]
    have hlo : lo r = -(m : ℤ) - 1 := by unfold lo; omega
    have hhi : hi r = (m : ℤ) := by unfold hi; omega
    have hlo' : lo (r + 1) = -(m : ℤ) - 1 := by rw [lo_succ_odd he, hlo]
    have hhi' : hi (r + 1) = (m : ℤ) + 1 := by rw [hi_succ_odd he, hhi]
    let s1 : Finset Point := (Finset.Icc (-(m : ℤ) - 1) (0 : ℤ)).image (fun y => ((m : ℤ) + 1, y))
    let s2 : Finset Point := (Finset.Icc (-(m : ℤ) - 1) (0 : ℤ)).image (fun x => (x, (m : ℤ) + 1))
    let s3 : Finset Point := (Finset.Icc (1 : ℤ) (m : ℤ)).image (fun x => (x, (m : ℤ) + 1 - x))
    have heq : endpoints (r + 1) \ endpoints r = s1 ∪ s2 ∪ s3 := by
      ext ⟨x, y⟩
      simp only [Finset.mem_sdiff, mem_endpoints, hlo, hhi, hlo', hhi',
        Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, s1, s2, s3]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, hnot⟩
        by_cases hx : x = (m : ℤ) + 1
        · left; left; exact ⟨y, by omega, by omega⟩
        · by_cases hy : y = (m : ℤ) + 1
          · left; right; exact ⟨x, by omega, by omega⟩
          · right; exact ⟨x, by omega, by omega⟩
      · rintro ((⟨y', hy', rfl, rfl⟩ | ⟨x', hx', rfl, rfl⟩) | ⟨x', hx', rfl, rfl⟩) <;> omega
    have h12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_Icc, s1, s2]
      rintro ⟨x, y⟩ ⟨y', hy', h1⟩ ⟨x', hx', h2⟩
      simp only [Prod.mk.injEq] at h1 h2; omega
    have h13 : Disjoint s1 s3 := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_Icc, s1, s3]
      rintro ⟨x, y⟩ ⟨y', hy', h1⟩ ⟨x', hx', h2⟩
      simp only [Prod.mk.injEq] at h1 h2; omega
    have h23 : Disjoint s2 s3 := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_Icc, s2, s3]
      rintro ⟨x, y⟩ ⟨x1, hx1, h1⟩ ⟨x2, hx2, h2⟩
      simp only [Prod.mk.injEq] at h1 h2; omega
    have hc1 : s1.card = m + 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]; omega
    have hc2 : s2.card = m + 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]; omega
    have hc3 : s3.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]; omega
    rw [heq, card_union3 h12 h13 h23, hc1, hc2, hc3]; omega

private lemma mem_shiftedSet_odd {n r : Nat} (p : Point) :
    p ∈ shiftedSet (n + 1) n r ↔
      lo r ≤ p.1 ∧ p.1 ≤ hi r - (n : ℤ) - 1 ∧
      lo r ≤ p.2 ∧ p.2 ≤ hi r - (n : ℤ) ∧
      lo r ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ hi r - 2 * (n : ℤ) - 1 := by
  classical
  simp only [shiftedSet, Finset.mem_filter, mem_endpoints]
  push_cast
  omega

private lemma shiftedSet_odd_eq_empty {n r : Nat} (hr : r ≤ 2 * n) :
    shiftedSet (n + 1) n r = ∅ := by
  ext p
  simp only [mem_shiftedSet_odd, Finset.notMem_empty, iff_false]
  have h := hi_sub_lo r
  omega

private lemma shiftedSet_odd_subset_succ (n r : Nat) :
    shiftedSet (n + 1) n r ⊆ shiftedSet (n + 1) n (r + 1) := by
  intro p hp
  rw [mem_shiftedSet_odd] at hp ⊢
  have h1 : lo (r + 1) ≤ lo r := by unfold lo; omega
  have h2 : hi r ≤ hi (r + 1) := by unfold hi; omega
  omega

private lemma card_shiftedSet_odd_succ {n r : Nat} (hn : 0 < n) (hr : 2 * n ≤ r) :
    (shiftedSet (n + 1) n (r + 1)).card =
      (shiftedSet (n + 1) n r).card + 3 * (r / 2) - 2 * n + if r % 2 = 0 then 1 else 3 := by
  classical
  have hsub := shiftedSet_odd_subset_succ n r
  have hsdiff : (shiftedSet (n + 1) n (r + 1)).card =
      (shiftedSet (n + 1) n r).card + (shiftedSet (n + 1) n (r + 1) \ shiftedSet (n + 1) n r).card := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  rw [hsdiff]
  set m : Nat := r / 2
  have hmn : n ≤ m := by omega
  by_cases he : r % 2 = 0
  · simp only [he, ↓reduceIte]
    have hlo : lo r = -(m : ℤ) := by unfold lo; omega
    have hhi : hi r = (m : ℤ) := by unfold hi; omega
    have hlo' : lo (r + 1) = -(m : ℤ) - 1 := by rw [lo_succ_even he, hlo]
    have hhi' : hi (r + 1) = (m : ℤ) := by rw [hi_succ_even he, hhi]
    let s1 : Finset Point :=
      (Finset.Icc (0 : ℤ) ((m : ℤ) - n)).image (fun y => (-(m : ℤ) - 1, y))
    let s2 : Finset Point :=
      (Finset.Icc (0 : ℤ) ((m : ℤ) - n - 1)).image (fun x => (x, -(m : ℤ) - 1))
    let s3 : Finset Point :=
      (Finset.Icc (-(m : ℤ)) (-1 : ℤ)).image (fun x => (x, -(m : ℤ) - 1 - x))
    have heq : shiftedSet (n + 1) n (r + 1) \ shiftedSet (n + 1) n r = s1 ∪ s2 ∪ s3 := by
      ext ⟨x, y⟩
      simp only [Finset.mem_sdiff, mem_shiftedSet_odd, hlo, hhi, hlo', hhi',
        Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, s1, s2, s3]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, hnot⟩
        by_cases hx : x = -(m : ℤ) - 1
        · left; left; exact ⟨y, by omega, by omega⟩
        · by_cases hy : y = -(m : ℤ) - 1
          · left; right; exact ⟨x, by omega, by omega⟩
          · right; exact ⟨x, by omega, by omega⟩
      · rintro ((⟨y', hy', rfl, rfl⟩ | ⟨x', hx', rfl, rfl⟩) | ⟨x', hx', rfl, rfl⟩) <;> omega
    have h12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_Icc, s1, s2]
      rintro ⟨x, y⟩ ⟨y', hy', h1⟩ ⟨x', hx', h2⟩
      simp only [Prod.mk.injEq] at h1 h2; omega
    have h13 : Disjoint s1 s3 := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_Icc, s1, s3]
      rintro ⟨x, y⟩ ⟨y', hy', h1⟩ ⟨x', hx', h2⟩
      simp only [Prod.mk.injEq] at h1 h2; omega
    have h23 : Disjoint s2 s3 := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_Icc, s2, s3]
      rintro ⟨x, y⟩ ⟨x1, hx1, h1⟩ ⟨x2, hx2, h2⟩
      simp only [Prod.mk.injEq] at h1 h2; omega
    have hc1 : s1.card = m - n + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]; omega
    have hc2 : s2.card = m - n := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]; omega
    have hc3 : s3.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]; omega
    rw [heq, card_union3 h12 h13 h23, hc1, hc2, hc3]; omega
  · simp only [he, ↓reduceIte]
    have hlo : lo r = -(m : ℤ) - 1 := by unfold lo; omega
    have hhi : hi r = (m : ℤ) := by unfold hi; omega
    have hlo' : lo (r + 1) = -(m : ℤ) - 1 := by rw [lo_succ_odd he, hlo]
    have hhi' : hi (r + 1) = (m : ℤ) + 1 := by rw [hi_succ_odd he, hhi]
    let s1 : Finset Point :=
      (Finset.Icc (-(m : ℤ) - 1) (-(n : ℤ))).image (fun y => ((m : ℤ) - n, y))
    let s2 : Finset Point :=
      (Finset.Icc (-(m : ℤ) - 1) (-(n : ℤ) - 1)).image (fun x => (x, (m : ℤ) - n + 1))
    let s3 : Finset Point :=
      (Finset.Icc (-(n : ℤ)) ((m : ℤ) - n - 1)).image (fun x => (x, (m : ℤ) - 2 * n - x))
    have heq : shiftedSet (n + 1) n (r + 1) \ shiftedSet (n + 1) n r = s1 ∪ s2 ∪ s3 := by
      ext ⟨x, y⟩
      simp only [Finset.mem_sdiff, mem_shiftedSet_odd, hlo, hhi, hlo', hhi',
        Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, s1, s2, s3]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, hnot⟩
        by_cases hx : x = (m : ℤ) - n
        · left; left; exact ⟨y, by omega, by omega⟩
        · by_cases hy : y = (m : ℤ) - n + 1
          · left; right; exact ⟨x, by omega, by omega⟩
          · right; exact ⟨x, by omega, by omega⟩
      · rintro ((⟨y', hy', rfl, rfl⟩ | ⟨x', hx', rfl, rfl⟩) | ⟨x', hx', rfl, rfl⟩) <;> omega
    have h12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_Icc, s1, s2]
      rintro ⟨x, y⟩ ⟨y', hy', h1⟩ ⟨x', hx', h2⟩
      simp only [Prod.mk.injEq] at h1 h2; omega
    have h13 : Disjoint s1 s3 := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_Icc, s1, s3]
      rintro ⟨x, y⟩ ⟨y', hy', h1⟩ ⟨x', hx', h2⟩
      simp only [Prod.mk.injEq] at h1 h2; omega
    have h23 : Disjoint s2 s3 := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_Icc, s2, s3]
      rintro ⟨x, y⟩ ⟨x1, hx1, h1⟩ ⟨x2, hx2, h2⟩
      simp only [Prod.mk.injEq] at h1 h2; omega
    have hc1 : s1.card = m - n + 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]; omega
    have hc2 : s2.card = m - n + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]; omega
    have hc3 : s3.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]; omega
    rw [heq, card_union3 h12 h13 h23, hc1, hc2, hc3]; omega

private lemma card_ball_odd_le {n r : Nat} (hr : r ≤ 2 * n) :
    (ball (n + 1) n r).card = (endpoints r).card := by
  rw [card_ball_eq_sub (by omega), shiftedSet_odd_eq_empty hr]
  simp

private lemma card_ball_odd_succ {n r : Nat} (hn : 0 < n) (hr : 2 * n ≤ r) :
    (ball (n + 1) n (r + 1)).card = (ball (n + 1) n r).card + (2 * n + 1) := by
  have h1 := card_ball_eq_sub (u := n + 1) (v := n) (r := r) (by omega)
  have h2 := card_ball_eq_sub (u := n + 1) (v := n) (r := r + 1) (by omega)
  have h3 := card_endpoints_succ r
  have h4 := card_shiftedSet_odd_succ hn hr
  have hle : (shiftedSet (n + 1) n r).card ≤ (endpoints r).card := by
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hle' : (shiftedSet (n + 1) n (r + 1)).card ≤ (endpoints (r + 1)).card := by
    exact Finset.card_le_card (Finset.filter_subset _ _)
  by_cases he : r % 2 = 0 <;> simp only [he, ↓reduceIte] at h3 h4 <;> omega

private lemma card_endpoints_zero : (endpoints 0).card = 1 := by
  have heq : endpoints 0 = {(0, 0)} := by
    ext ⟨x, y⟩
    simp only [mem_endpoints, lo, hi, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [heq, Finset.card_singleton]

private lemma card_endpoints_sub_two {r : Nat} (hr : 2 ≤ r) :
    (endpoints r).card - (endpoints (r - 2)).card = 3 * r := by
  have h1 := card_endpoints_succ (r - 2)
  have h2 := card_endpoints_succ (r - 1)
  have hr1 : r - 2 + 1 = r - 1 := by omega
  have hr2 : r - 1 + 1 = r := by omega
  rw [hr1] at h1
  rw [hr2] at h2
  by_cases he : (r - 2) % 2 = 0
  · have ho : (r - 1) % 2 ≠ 0 := by omega
    simp only [he, ho, ↓reduceIte] at h1 h2
    omega
  · have ho : (r - 1) % 2 = 0 := by omega
    simp only [he, ho, ↓reduceIte] at h1 h2
    omega

private lemma sphere_odd_formula {n : Nat} (hn : 0 < n) (r : Nat) :
    sphere (n + 1) n r =
      if r = 0 then 1
      else if r = 1 then 3
      else if r ≤ 2 * n then 3 * r
      else if r = 2 * n + 1 then 5 * n + 2
      else 4 * n + 2 := by
  by_cases h0 : r = 0
  · subst h0
    simp only [sphere, show (0 : Nat) < 2 by omega, ↓reduceIte]
    rw [card_ball_odd_le (by omega), card_endpoints_zero]
  · by_cases h1 : r = 1
    · subst h1
      have hsucc := card_endpoints_succ 0
      simp only [sphere, show (1 : Nat) < 2 by omega, ↓reduceIte]
      rw [card_ball_odd_le (by omega), hsucc, card_endpoints_zero]
      simp
    · have hr2 : 2 ≤ r := by omega
      rw [sphere_eq_sub hr2]
      simp only [h0, h1, ↓reduceIte]
      by_cases hle : r ≤ 2 * n
      · simp only [hle, ↓reduceIte]
        rw [card_ball_odd_le hle, card_ball_odd_le (by omega), card_endpoints_sub_two hr2]
      · simp only [hle, ↓reduceIte]
        by_cases heq : r = 2 * n + 1
        · subst heq
          simp only [↓reduceIte]
          have hstep := card_ball_odd_succ hn (le_refl (2 * n))
          have hsub : 2 * n + 1 - 2 = 2 * n - 1 := by omega
          rw [hstep, hsub, card_ball_odd_le (le_refl (2 * n)), card_ball_odd_le (by omega)]
          have hend := card_endpoints_succ (2 * n - 1)
          have h2n : 2 * n - 1 + 1 = 2 * n := by omega
          rw [h2n] at hend
          have hodd : (2 * n - 1) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte] at hend
          omega
        · simp only [heq, ↓reduceIte]
          have hge : 2 * n ≤ r - 2 := by omega
          have hstep1 := card_ball_odd_succ hn hge
          have hstep2 := card_ball_odd_succ hn (by omega : 2 * n ≤ r - 1)
          have hr1 : r - 2 + 1 = r - 1 := by omega
          have hr2' : r - 1 + 1 = r := by omega
          rw [hr1] at hstep1
          rw [hr2'] at hstep2
          omega

private lemma second_conjunct (n : Nat) (hn : 0 < n) :
    (1 - PowerSeries.X) * growth (n + 1) n = numerator (2 * n + 1) := by
  ext k
  rw [sub_mul, one_mul, map_sub, growth, PowerSeries.coeff_mk]
  unfold numerator
  simp only [map_add, map_sum, PowerSeries.coeff_monomial, PowerSeries.coeff_one]
  have hsum : (∑ j ∈ Finset.Ico 2 (2 * n + 1), if k = j then (3 : ℤ) else 0) =
      if 2 ≤ k ∧ k < 2 * n + 1 then 3 else 0 := by
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_Ico]
  rw [hsum]
  have hw1 : (2 * n + 1) / 2 = n := by omega
  have hw2 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
  simp only [hw1, hw2]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, sphere_odd_formula hn 0]
    simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      sphere_odd_formula hn (k + 1), sphere_odd_formula hn k]
    by_cases h1 : k = 0
    · subst h1
      simp only [show (0 : Nat) + 1 ≠ 0 by omega, show (0 : Nat) + 1 = 1 by omega,
        show ¬ (2 ≤ (0 : Nat) + 1 ∧ (0 : Nat) + 1 < 2 * n + 1) by omega,
        show (0 : Nat) + 1 ≠ 2 * n + 1 by omega,
        show (0 : Nat) + 1 ≠ 2 * n + 1 + 1 by omega, ↓reduceIte]
      omega
    · by_cases h2 : k + 1 ≤ 2 * n
      · have hne1 : k + 1 ≠ 0 := by omega
        have hne2 : k + 1 ≠ 1 := by omega
        have hne3 : k + 1 ≠ 2 * n + 1 := by omega
        have hne4 : k + 1 ≠ 2 * n + 1 + 1 := by omega
        have hlt : 2 ≤ k + 1 ∧ k + 1 < 2 * n + 1 := by omega
        have hk : k ≤ 2 * n := by omega
        by_cases hk1 : k = 1
        · subst hk1
          simp only [hne1, hne2, hne3, hne4, hlt, h2, h1, and_self, ↓reduceIte]
          omega
        · simp only [hne1, hne2, hne3, hne4, hlt, h2, h1, hk1, hk, and_self, ↓reduceIte]
          push_cast; omega
      · by_cases h3 : k + 1 = 2 * n + 1
        · have hk : k = 2 * n := by omega
          subst hk
          have hne0 : 2 * n ≠ 0 := by omega
          have hne1 : 2 * n ≠ 1 := by omega
          have hne2 : 2 * n + 1 ≠ 0 := by omega
          have hne3 : 2 * n + 1 ≠ 1 := by omega
          have hne4 : ¬ (2 * n + 1 ≤ 2 * n) := by omega
          have hne5 : ¬ (2 ≤ 2 * n + 1 ∧ 2 * n + 1 < 2 * n + 1) := by omega
          have hne6 : 2 * n + 1 ≠ 2 * n + 1 + 1 := by omega
          simp only [hne0, hne1, hne2, hne3, hne4, hne5, hne6, le_refl, ↓reduceIte]
          push_cast; omega
        · by_cases h4 : k + 1 = 2 * n + 2
          · have hk : k = 2 * n + 1 := by omega
            subst hk
            simp only [show 2 * n + 1 + 1 ≠ 0 by omega,
              show 2 * n + 1 + 1 ≠ 1 by omega,
              show ¬ (2 * n + 1 + 1 ≤ 2 * n) by omega,
              show 2 * n + 1 + 1 ≠ 2 * n + 1 by omega,
              show 2 * n + 1 ≠ 0 by omega,
              show 2 * n + 1 ≠ 1 by omega,
              show ¬ (2 * n + 1 ≤ 2 * n) by omega,
              show ¬ (2 ≤ 2 * n + 1 + 1 ∧ 2 * n + 1 + 1 < 2 * n + 1) by omega,
              ↓reduceIte]
            push_cast; omega
          · simp only [show k + 1 ≠ 0 by omega,
              show k + 1 ≠ 1 by omega,
              show ¬ (k + 1 ≤ 2 * n) by omega,
              show k + 1 ≠ 2 * n + 1 by omega,
              show k + 1 ≠ 2 * n + 1 + 1 by omega,
              show k ≠ 0 by omega,
              show k ≠ 1 by omega,
              show ¬ (k ≤ 2 * n) by omega,
              show k ≠ 2 * n + 1 by omega,
              show ¬ (2 ≤ k + 1 ∧ k + 1 < 2 * n + 1) by omega,
              ↓reduceIte]
            omega

end OMA.P_oeis_a329515

theorem OMA.solution : type_of% @OMA.S_oeis_a329515.main := by
  exact ⟨OMA.P_oeis_a329515.first_conjunct, OMA.P_oeis_a329515.second_conjunct⟩
