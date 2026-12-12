import OMAStatements.S_mo_469975
import Mathlib

namespace OMA.P_mo_469975
open OMA.S_mo_469975 Finset

theorem ap_sum (A : Finset ℕ) : ((threeAPSet A).card : ℤ) =
    ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, if x + z = 2 * y then (1 : ℤ) else 0 := by
  simp only [threeAPSet, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_product]

theorem en_sum (A : Finset ℕ) : (additiveEnergy A : ℤ) =
    ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ d ∈ A, if a + b = c + d then (1 : ℤ) else 0 := by
  simp only [additiveEnergy, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_product]

theorem conv_sum (N : ℕ) (A : Finset ℕ) (s : ZMod N) : sumConv N A s =
    ∑ p ∈ A ×ˢ A, if (((p.1 + p.2 : ℕ)) : ZMod N) = s then (1 : ℤ) else 0 := by
  simp only [sumConv, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem cast_iff {N a b : ℕ} (ha : a < N) (hb : b < N) : (a : ZMod N) = (b : ZMod N) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem part3 (N : ℕ) [NeZero N] (A : Finset ℕ) (hA : ∀ x ∈ A, 2 * x < N) :
      ((threeAPSet A).card : ℤ) = ∑ y ∈ A, sumConv N A (2 * (y : ZMod N)) ∧
      (additiveEnergy A : ℤ) = ∑ s : ZMod N, (sumConv N A s) ^ 2 := by
  constructor
  · rw [ap_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [conv_sum, Finset.sum_product]
    refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun z hz => ?_))
    have h2 : (2 * (y : ZMod N)) = ((2 * y : ℕ) : ZMod N) := by push_cast; ring
    apply if_congr _ rfl rfl
    rw [h2]
    exact (cast_iff (a := x + z) (by have := hA x hx; have := hA z hz; omega) (hA y hy)).symm
  · simp_rw [conv_sum, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod N)))]
    have : ∀ p ∈ A ×ˢ A, ∀ p' ∈ A ×ˢ A,
        (∑ s : ZMod N, (if (((p.1 + p.2 : ℕ)) : ZMod N) = s then (1 : ℤ) else 0) *
          (if (((p'.1 + p'.2 : ℕ)) : ZMod N) = s then (1 : ℤ) else 0)) =
        if p.1 + p.2 = p'.1 + p'.2 then 1 else 0 := by
      intro p hp p' hp'
      simp only [Finset.mem_product] at hp hp'
      have e1 := hA _ hp.1; have e2 := hA _ hp.2; have e3 := hA _ hp'.1; have e4 := hA _ hp'.2
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq Finset.univ]
      simp only [Finset.mem_univ, if_true]
      apply if_congr _ rfl rfl
      rw [cast_iff (by omega) (by omega)]
      exact eq_comm
    rw [Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (fun p' hp' => this p hp p' hp'))]
    rw [en_sum, Finset.sum_product]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [Finset.sum_product]

theorem part4 (N : ℕ) [NeZero N] (A : Finset ℕ) (hA : ∀ x ∈ A, 2 * x < N) :
      ((threeAPSet A).card : ℤ) ^ 2 ≤ (A.card : ℤ) * (additiveEnergy A : ℤ) := by
  obtain ⟨h1, h2⟩ := part3 N A hA
  rw [h1, h2]
  refine le_trans (sq_sum_le_card_mul_sum_sq) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have inj : Set.InjOn (fun y : ℕ => 2 * (y : ZMod N)) A := by
    intro y hy y' hy' h
    simp only at h
    have e1 : (2 * (y : ZMod N)) = ((2 * y : ℕ) : ZMod N) := by push_cast; ring
    have e2 : (2 * (y' : ZMod N)) = ((2 * y' : ℕ) : ZMod N) := by push_cast; ring
    rw [e1, e2, cast_iff (hA y hy) (hA y' hy')] at h
    omega
  rw [← Finset.sum_image (f := fun s => (sumConv N A s) ^ 2) inj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _)

theorem image_eq (a q X : ℕ) (hq : 0 < q) :
    primesInAP a q X = (compressedPrimes a q X).image (fun m => q * m + a % q) := by
  ext p
  simp only [compressedPrimes, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hp
    have hp' := hp
    simp only [primesInAP, Finset.mem_filter, Finset.mem_Icc] at hp'
    have hd := Nat.div_add_mod p q
    have hle : p / q ≤ p := Nat.div_le_self p q
    refine ⟨p / q, ⟨by omega, ?_⟩, ?_⟩
    · rw [← hp'.2.2, hd]; exact hp
    · rw [← hp'.2.2, hd]
  · rintro ⟨m, ⟨_, hm⟩, rfl⟩; exact hm

theorem aff_iff (q c x y z : ℕ) (hq : 0 < q) :
    (q * x + c) + (q * z + c) = 2 * (q * y + c) ↔ x + z = 2 * y := by
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hq
    linarith
  · intro h
    have : q * (x + z) = q * (2 * y) := by rw [h]
    linarith

theorem aff_iff4 (q c a b d e : ℕ) (hq : 0 < q) :
    (q * a + c) + (q * b + c) = (q * d + c) + (q * e + c) ↔ a + b = d + e := by
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hq
    linarith
  · intro h
    have : q * (a + b) = q * (d + e) := by rw [h]
    linarith

theorem part2 (a q X : ℕ) (hq : 0 < q) :
      (threeAPSet (primesInAP a q X)).card = (threeAPSet (compressedPrimes a q X)).card ∧
      additiveEnergy (primesInAP a q X) = additiveEnergy (compressedPrimes a q X) := by
  have inj : Set.InjOn (fun m => q * m + a % q) (compressedPrimes a q X : Set ℕ) := by
    intro m _ m' _ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left hq (by omega)
  rw [image_eq a q X hq]
  constructor
  · have := ap_sum ((compressedPrimes a q X).image (fun m => q * m + a % q))
    rw [Finset.sum_image inj] at this
    simp_rw [Finset.sum_image inj, aff_iff q (a % q) _ _ _ hq] at this
    rw [← ap_sum] at this
    exact_mod_cast this
  · have := en_sum ((compressedPrimes a q X).image (fun m => q * m + a % q))
    simp_rw [Finset.sum_image inj, aff_iff4 q (a % q) _ _ _ _ hq] at this
    rw [← en_sum] at this
    exact_mod_cast this

theorem part1a (A : Finset ℕ) :
    A.card ≤ (threeAPSet A).card ∧ (threeAPSet A).card ≤ A.card ^ 2 ∧
      Even ((threeAPSet A).card - A.card) := by
  set S := threeAPSet A
  have hdiag : (S.filter (fun t => t.1 = t.2.2)).card = A.card := by
    symm
    apply Finset.card_nbij' (fun x => (x, x, x)) (fun t => t.1)
    · intro x hx
      simp only [Finset.mem_coe] at hx
      simp [S, threeAPSet, hx]; ring
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, S, threeAPSet, Finset.mem_product] at ht
      exact ht.1.1.1
    · intro x _; rfl
    · rintro ⟨x, y, z⟩ ht
      simp only [Finset.mem_coe, Finset.mem_filter, S, threeAPSet, Finset.mem_product] at ht
      obtain ⟨⟨_, h⟩, rfl⟩ := ht
      simp only [Prod.mk.injEq, and_true, true_and]
      omega
  have hsw : (S.filter (fun t => t.1 < t.2.2)).card = (S.filter (fun t => t.2.2 < t.1)).card := by
    apply Finset.card_nbij' (fun t => (t.2.2, t.2.1, t.1)) (fun t => (t.2.2, t.2.1, t.1))
    · rintro ⟨x, y, z⟩ ht
      simp only [Finset.mem_coe, Finset.mem_filter, S, threeAPSet, Finset.mem_product] at ht ⊢
      refine ⟨⟨⟨ht.1.1.2.2, ht.1.1.2.1, ht.1.1.1⟩, by omega⟩, ht.2⟩
    · rintro ⟨x, y, z⟩ ht
      simp only [Finset.mem_coe, Finset.mem_filter, S, threeAPSet, Finset.mem_product] at ht ⊢
      refine ⟨⟨⟨ht.1.1.2.2, ht.1.1.2.1, ht.1.1.1⟩, by omega⟩, ht.2⟩
    · intro t _; rfl
    · intro t _; rfl
  have hsplit : S.card = (S.filter (fun t => t.1 = t.2.2)).card +
      (S.filter (fun t => t.1 < t.2.2)).card + (S.filter (fun t => t.2.2 < t.1)).card := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1
      ext t; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        rcases lt_trichotomy t.1 t.2.2 with h' | h' | h'
        · exact Or.inl (Or.inr ⟨h, h'⟩)
        · exact Or.inl (Or.inl ⟨h, h'⟩)
        · exact Or.inr ⟨h, h'⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [Finset.mem_filter] at h1 h2
      omega
  refine ⟨?_, ?_, ?_⟩
  · omega
  · rw [sq, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun t => (t.1, t.2.2))
    · intro t ht
      simp only [Finset.mem_coe, S, threeAPSet, Finset.mem_filter, Finset.mem_product] at ht ⊢
      exact ⟨ht.1.1, ht.1.2.2⟩
    · rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' h
      simp only [Finset.mem_coe, S, threeAPSet, Finset.mem_filter, Finset.mem_product] at ht ht'
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by omega, rfl⟩
  · rw [hsplit, hdiag, hsw]
    exact ⟨(S.filter (fun t => t.2.2 < t.1)).card, by omega⟩

theorem part1b (a q X x y z : ℕ) (h : (x, y, z) ∈ threeAPSet (primesInAP a q X)) (hxy : x ≤ y) :
    q ∣ (y - x) ∧ q ∣ (z - y) ∧ (2 < x → Nat.lcm 2 q ∣ (y - x)) := by
  simp only [threeAPSet, primesInAP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
  obtain ⟨⟨⟨_, px, mx⟩, ⟨_, py, my⟩, ⟨_, pz, mz⟩⟩, hap⟩ := h
  have hyz : y ≤ z := by omega
  have d1 : q ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp (mx.trans my.symm)
  refine ⟨d1, (Nat.modEq_iff_dvd' hyz).mp (my.trans mz.symm), fun h2 => Nat.lcm_dvd ?_ d1⟩
  have ox : Odd x := px.odd_of_ne_two (by omega)
  have oy : Odd y := py.odd_of_ne_two (by omega)
  exact (Nat.Odd.sub_odd oy ox).two_dvd

end OMA.P_mo_469975

open OMA.S_mo_469975 OMA.P_mo_469975 in
/-- Diagonal/swap decomposition of 3-APs, mod-q congruences and parity of odd primes, the affine W-trick bijection, indicator-sum expansions over ZMod N, and Cauchy-Schwarz. -/
theorem OMA.solution : type_of% @OMA.S_mo_469975.main :=
  ⟨⟨part1a, part1b⟩, part2, fun N _ A hA => part3 N A hA, fun N _ A hA => part4 N A hA⟩
