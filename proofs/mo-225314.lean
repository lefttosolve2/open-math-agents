import OMAStatements.S_mo_225314
import Mathlib
open OMA.S_mo_225314

theorem OMA.S_mo_225314.orbit_aux {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (x1 y1 x2 y2 y3 y4 : K) (e3 : y3 ^ 2 = y1 ^ 2) (e4 : y4 ^ 2 = y2 ^ 2)
    (hy : y1 * y2 = y3 * y4) :
    (y3 = y1 ∧ y4 = y2) ∨ (y3 = -y1 ∧ y4 = -y2) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e3 with h3 | h3 <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e4 with h4 | h4
  · left; exact ⟨h3, h4⟩
  · have : 2 * (y1 * y2) = 0 := by rw [h3, h4] at hy; linear_combination hy
    rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2) with h | h
    · right; exact ⟨by rw [h3, h]; simp, h4⟩
    · left; exact ⟨h3, by rw [h4, h]; simp⟩
  · have : 2 * (y1 * y2) = 0 := by rw [h3, h4] at hy; linear_combination hy
    rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2) with h | h
    · left; exact ⟨by rw [h3, h]; simp, h4⟩
    · right; exact ⟨h3, by rw [h4, h]; simp⟩
  · right; exact ⟨h3, h4⟩

theorem OMA.S_mo_225314.pairs_card (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n * (n - 1) / 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have hb : ∀ b : Fin n, (∑ a : Fin n, if a < b then 1 else 0) = b.val := by
    intro b
    rw [← Finset.card_filter]
    have : Finset.univ.filter (fun a : Fin n => a < b) = Finset.Iio b := by
      ext a; simp
    rw [this, Fin.card_Iio]
  simp only [hb]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id]

/-- Symmetric functions of the two x-coordinates determine them up to order, square roots
determine y up to sign; the branch-line/node statements are explicit field algebra, the node
count is a pair count, and the numerical invariants are integer arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_225314.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ h2 g a
    refine ⟨fun p q hp hq => ?_, fun p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ => ?_⟩
    · obtain ⟨x1, y1⟩ := p
      obtain ⟨x2, y2⟩ := q
      simp only [OnCurve] at hp hq
      refine ⟨?_, ?_, ?_⟩
      · simp only [OnDoublePlane, quotientMap, branchSurfacePoly, branchLine, branchPoly] at hp hq ⊢
        rw [mul_pow, hp, hq, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        ring
      · simp only [quotientMap, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
      · simp [quotientMap, hypInv]
    · obtain ⟨x1, y1⟩ := p₁
      obtain ⟨x2, y2⟩ := q₁
      obtain ⟨x3, y3⟩ := p₂
      obtain ⟨x4, y4⟩ := q₂
      simp only [OnCurve] at hp₁ hq₁ hp₂ hq₂
      simp only [quotientMap, SameV4Orbit, hypInv, Prod.mk.injEq]
      constructor
      · rintro ⟨hs, hpr, hy⟩
        have hx : (x3 - x1) * (x3 - x2) = 0 := by linear_combination (-x3) * hs + hpr
        rcases mul_eq_zero.mp hx with h | h
        · have h3 : x3 = x1 := by linear_combination h
          have h4 : x4 = x2 := by linear_combination -hs - h
          have e3 : y3 ^ 2 = y1 ^ 2 := by rw [hp₂, hp₁, h3]
          have e4 : y4 ^ 2 = y2 ^ 2 := by rw [hq₂, hq₁, h4]
          rcases OMA.S_mo_225314.orbit_aux h2 x3 y1 x4 y2 y3 y4 e3 e4 hy with ⟨r3, r4⟩ | ⟨r3, r4⟩
          · left; exact ⟨⟨h3, r3⟩, h4, r4⟩
          · right; left; exact ⟨⟨h3, r3⟩, h4, r4⟩
        · have h3 : x3 = x2 := by linear_combination h
          have h4 : x4 = x1 := by linear_combination -hs - h
          have e3 : y3 ^ 2 = y2 ^ 2 := by rw [hp₂, hq₁, h3]
          have e4 : y4 ^ 2 = y1 ^ 2 := by rw [hq₂, hp₁, h4]
          rcases OMA.S_mo_225314.orbit_aux h2 x3 y2 x4 y1 y3 y4 e3 e4 (by linear_combination hy)
            with ⟨r3, r4⟩ | ⟨r3, r4⟩
          · right; right; left; exact ⟨⟨h3, r3⟩, h4, r4⟩
          · right; right; right; exact ⟨⟨h3, r3⟩, h4, r4⟩
      · rintro (⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ |
          ⟨⟨rfl, rfl⟩, rfl, rfl⟩) <;> refine ⟨by ring, by ring, by ring⟩
  · intro K _ h2 g a hinj
    have hne : ∀ i j, i ≠ j → a i - a j ≠ 0 := fun i j h => sub_ne_zero.mpr (hinj.ne h)
    refine ⟨fun i t => ⟨by simp only [OnDiscConic]; ring, by simp only [branchLine]; ring⟩,
      fun i j hij => ?_, ?_, fun t z => ?_, fun p hp => ?_, fun p q => ?_⟩
    · refine ⟨fun u v => ?_, ?_, fun k hki hkj => ?_, fun i' j' hij' => ?_⟩
      · simp only [branchLine, nodePoint, Prod.mk.injEq]
        constructor
        · rintro ⟨e1, e2⟩
          have hu : (a j - a i) * (u - (a i + a j)) = 0 := by linear_combination e1 - e2
          have hu' : u = a i + a j :=
            by linear_combination (mul_eq_zero.mp hu).resolve_left (hne j i (Ne.symm hij))
          refine ⟨hu', ?_⟩
          subst hu'
          linear_combination e1
        · rintro ⟨rfl, rfl⟩; constructor <;> ring
      · simp only [OnDiscConic, nodePoint]
        intro h
        have : (a i - a j) ^ 2 = 0 := by linear_combination h
        exact hne i j hij (pow_eq_zero_iff (by norm_num) |>.mp this)
      · simp only [branchLine, nodePoint]
        have : a i * a j - a k * (a i + a j) + a k ^ 2 = (a k - a i) * (a k - a j) := by ring
        rw [this]
        exact mul_ne_zero (hne k i hki) (hne k j hkj)
      · simp only [nodePoint, Prod.mk.injEq]
        constructor
        · rintro ⟨hs, hp⟩
          have : (a i - a i') * (a i - a j') = 0 := by linear_combination (a i) * hs - hp
          rcases mul_eq_zero.mp this with h | h
          · have e1 : a i = a i' := by linear_combination h
            have e2 : a j = a j' := by linear_combination hs - h
            left; exact ⟨hinj e1, hinj e2⟩
          · have e1 : a i = a j' := by linear_combination h
            have e2 : a j = a i' := by linear_combination hs - h
            right; exact ⟨hinj e1, hinj e2⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨rfl, rfl⟩
          · exact ⟨by ring, by ring⟩
    · rw [OMA.S_mo_225314.pairs_card]; rfl
    · constructor
      · simp only [OnDoublePlane, branchSurfacePoly, branchLine, branchPoly]
        have : ∏ i : Fin (2 * g + 2), (t ^ 2 - a i * (2 * t) + a i ^ 2) =
            (∏ i : Fin (2 * g + 2), (t - a i)) ^ 2 := by
          rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => by ring
        rw [this]
        exact sq_eq_sq_iff_eq_or_eq_neg
      · constructor
        · intro h
          have : 2 * branchPoly a t = 0 := by linear_combination h
          have h0 := (mul_eq_zero.mp this).resolve_left h2
          simp only [branchPoly] at h0
          obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
          exact ⟨i, by linear_combination hi⟩
        · rintro ⟨i, rfl⟩
          have : branchPoly a (a i) = 0 := by
            simp only [branchPoly]
            exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
          rw [this, neg_zero]
    · obtain ⟨x, y⟩ := p
      simp only [OnCurve] at hp
      simp only [quotientMap, hypInv, Prod.mk.injEq]
      refine ⟨⟨by ring, by ring, by rw [← hp]; ring⟩, ⟨by ring, by ring, by rw [← hp]; ring⟩⟩
    · obtain ⟨x1, y1⟩ := p
      obtain ⟨x2, y2⟩ := q
      simp only [hypInv, Prod.mk.injEq]
      have hz : ∀ y : K, -y = y ↔ y = 0 := by
        intro y; constructor
        · intro h; have : 2 * y = 0 := by linear_combination -h
          exact (mul_eq_zero.mp this).resolve_left h2
        · rintro rfl; simp
      simp only [true_and, hz]
      constructor
      · rintro (⟨h1, h2'⟩ | ⟨⟨e1, e2⟩, e3, e4⟩)
        · right; exact ⟨h1, h2'⟩
        · left; exact ⟨e1.symm, e2.symm⟩
      · rintro (⟨e1, e2⟩ | ⟨h1, h2'⟩)
        · right; subst e1 e2; exact ⟨⟨rfl, rfl⟩, rfl, by ring⟩
        · left; exact ⟨h1, h2'⟩
  · refine ⟨fun g hg => ?_, ?_, fun g hg => ?_⟩
    · have hN : nodeCount g = (g + 1) * (2 * g + 1) := by
        simp only [nodeCount, pairCount]
        rw [show (2 * g + 2) * (2 * g + 2 - 1) = 2 * ((g + 1) * (2 * g + 1)) by
          rw [show 2 * g + 2 - 1 = 2 * g + 1 by omega]; ring]
        omega
      have hP : (pairCount g : ℤ) * 2 = (g : ℤ) * ((g : ℤ) - 1) := by
        have hev : 2 ∣ g * (g - 1) := by
          obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          rw [mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
        have h' : pairCount g * 2 = g * (g - 1) := Nat.div_mul_cancel hev
        have h'' := congrArg (Nat.cast : ℕ → ℤ) h'
        push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at h''
        linear_combination h''
      refine ⟨hN, by simp only [contractedSelfInt, g21SelfInt]; ring, ?_, ?_, ?_⟩
      · simp only [topEulerChar, hN]; push_cast; ring
      · simp only [holEulerChar, geometricGenus, canonicalSquare, topEulerChar, hN]
        push_cast; linear_combination 6 * hP
      · simp only [canonicalSquare, topEulerChar, hN]; push_cast; nlinarith
    · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp only [canonicalSquare]
        have : (3 : ℤ) ≤ g := by exact_mod_cast hg
        nlinarith
      · simp only [geometricGenus, pairCount]
        have : 3 * 2 ≤ g * (g - 1) := Nat.mul_le_mul hg (by omega)
        have : 3 ≤ g * (g - 1) / 2 := by omega
        exact_mod_cast this
      · simp only [contractedSelfInt]
        have : (3 : ℤ) ≤ g := by exact_mod_cast hg
        linarith
