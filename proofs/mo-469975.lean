import OMAStatements.S_mo_469975
import Mathlib

/-!
(1) The diagonal triples give #A ≤ #T, the map (x, y, z) ↦ (x, z) is injective on T, and the
reversal (x, y, z) ↦ (z, y, x) pairs the triples with x < z and those with z < x, the rest being
the diagonal. For primes in one residue class, differences are divisible by q, and odd primes
have even differences. (2) The prime set is the image of the compressed set under the injective
affine map m ↦ q m + (a mod q), which preserves additive relations, so 3-AP sets and energy
quadruples correspond bijectively. (3) Since all sums are below N, congruence mod N is equality;
counting by fibres gives the convolution identities. (4) Cauchy-Schwarz, and y ↦ 2y is injective
mod N on A.
-/

theorem OMA.solution : type_of% @OMA.S_mo_469975.main := by
  have memT : ∀ (A : Finset ℕ) (x y z : ℕ), (x, y, z) ∈ OMA.S_mo_469975.threeAPSet A ↔
      x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x + z = 2 * y := by
    intro A x y z
    simp only [OMA.S_mo_469975.threeAPSet, Finset.mem_filter, Finset.mem_product, and_assoc]
  have hmod : ∀ (N m n : ℕ), m < N → n < N → ((m : ZMod N) = (n : ZMod N) ↔ m = n) := by
    intro N m n hm hn
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn]
  have h2 : ∀ (N y : ℕ), (2 : ZMod N) * (y : ZMod N) = ((2 * y : ℕ) : ZMod N) := by
    intro N y
    rw [Nat.cast_mul, Nat.cast_ofNat]
  have hEven : ∀ A : Finset ℕ,
      Even ((OMA.S_mo_469975.threeAPSet A).card - A.card) := by
    intro A
    obtain ⟨T, hT⟩ : ∃ T, T = OMA.S_mo_469975.threeAPSet A := ⟨_, rfl⟩
    rw [← hT]
    have hm : ∀ x y z, (x, y, z) ∈ T ↔ x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x + z = 2 * y := by
      rw [hT]
      exact memT A
    have s1 : (T.filter (fun t => t.1 < t.2.2)).card +
        (T.filter (fun t => ¬ t.1 < t.2.2)).card = T.card :=
      Finset.card_filter_add_card_filter_not _
    have s2 : ((T.filter (fun t => ¬ t.1 < t.2.2)).filter (fun t => t.2.2 < t.1)).card +
        ((T.filter (fun t => ¬ t.1 < t.2.2)).filter (fun t => ¬ t.2.2 < t.1)).card =
          (T.filter (fun t => ¬ t.1 < t.2.2)).card :=
      Finset.card_filter_add_card_filter_not _
    have hE : ((T.filter (fun t => ¬ t.1 < t.2.2)).filter (fun t => ¬ t.2.2 < t.1)).card =
        A.card := by
      apply Finset.card_nbij' (fun t => t.1) (fun x => (x, x, x))
      · rintro ⟨x, y, z⟩ ht
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at ht
        exact ((hm x y z).mp ht.1.1).1
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨(hm x x x).mpr ⟨hx, hx, hx, by ring⟩, lt_irrefl x⟩, lt_irrefl x⟩
      · rintro ⟨x, y, z⟩ ht
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at ht
        obtain ⟨⟨h1, h2⟩, h3⟩ := ht
        have h4 := ((hm x y z).mp h1).2.2.2
        have h2' : ¬ x < z := h2
        have h3' : ¬ z < x := h3
        show (x, x, x) = (x, y, z)
        have hz : z = x := by omega
        have hy : y = x := by omega
        rw [hz, hy]
      · intro x _
        rfl
    have hP : (T.filter (fun t => t.1 < t.2.2)).card =
        ((T.filter (fun t => ¬ t.1 < t.2.2)).filter (fun t => t.2.2 < t.1)).card := by
      apply Finset.card_nbij' (fun t => (t.2.2, t.2.1, t.1)) (fun t => (t.2.2, t.2.1, t.1))
      · rintro ⟨x, y, z⟩ ht
        rw [Finset.mem_coe, Finset.mem_filter] at ht
        obtain ⟨h1, h2⟩ := ht
        obtain ⟨hx, hy, hz, hs⟩ := (hm x y z).mp h1
        have h2' : x < z := h2
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨(hm z y x).mpr ⟨hz, hy, hx, by omega⟩, by show ¬ z < x; omega⟩,
          by show x < z; exact h2'⟩
      · rintro ⟨x, y, z⟩ ht
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at ht
        obtain ⟨⟨h1, _⟩, h3⟩ := ht
        obtain ⟨hx, hy, hz, hs⟩ := (hm x y z).mp h1
        have h3' : z < x := h3
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨(hm z y x).mpr ⟨hz, hy, hx, by omega⟩, by show z < x; exact h3'⟩
      · rintro ⟨x, y, z⟩ _
        rfl
      · rintro ⟨x, y, z⟩ _
        rfl
    exact ⟨(T.filter (fun t => t.1 < t.2.2)).card, by omega⟩
  have P3 : ∀ (N : ℕ) [NeZero N] (A : Finset ℕ), (∀ x ∈ A, 2 * x < N) →
      ((OMA.S_mo_469975.threeAPSet A).card : ℤ) =
        ∑ y ∈ A, OMA.S_mo_469975.sumConv N A (2 * (y : ZMod N)) ∧
      (OMA.S_mo_469975.additiveEnergy A : ℤ) =
        ∑ s : ZMod N, (OMA.S_mo_469975.sumConv N A s) ^ 2 := by
    intro N _ A hA
    constructor
    · have H : Set.MapsTo (fun t : ℕ × ℕ × ℕ => t.2.1) ↑(OMA.S_mo_469975.threeAPSet A) ↑A := by
        rintro ⟨x, y, z⟩ ht
        exact ((memT A x y z).mp ht).2.1
      rw [Finset.card_eq_sum_card_fiberwise H, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [OMA.S_mo_469975.sumConv, h2]
      congr 1
      apply Finset.card_nbij' (fun t => (t.1, t.2.2)) (fun p => (p.1, y, p.2))
      · rintro ⟨x, y', z⟩ ht
        rw [Finset.mem_coe, Finset.mem_filter] at ht
        obtain ⟨ht, hyy⟩ := ht
        obtain ⟨hx, _, hz, hs⟩ := (memT A x y' z).mp ht
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hx, hz⟩, ?_⟩
        show ((x + z : ℕ) : ZMod N) = ((2 * y : ℕ) : ZMod N)
        have hyy' : y' = y := hyy
        rw [hs, hyy']
      · rintro ⟨x, z⟩ hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        obtain ⟨⟨hx, hz⟩, hs⟩ := hp
        have hs' : x + z = 2 * y :=
          (hmod N _ _ (by have := hA x hx; have := hA z hz; omega) (hA y hy)).mp hs
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨(memT A x y z).mpr ⟨hx, hy, hz, hs'⟩, rfl⟩
      · rintro ⟨x, y', z⟩ ht
        rw [Finset.mem_coe, Finset.mem_filter] at ht
        have hyy : y' = y := ht.2
        show (x, y, z) = (x, y', z)
        rw [hyy]
      · rintro ⟨x, z⟩ _
        rfl
    · rw [OMA.S_mo_469975.additiveEnergy,
        Finset.card_eq_sum_card_fiberwise
          (f := fun t : ℕ × ℕ × ℕ × ℕ => ((t.1 + t.2.1 : ℕ) : ZMod N)) (t := Finset.univ)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)), Nat.cast_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [OMA.S_mo_469975.sumConv, ← Nat.cast_pow, sq, ← Finset.card_product]
      congr 1
      apply Finset.card_nbij' (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))
        (fun p => (p.1.1, p.1.2, p.2.1, p.2.2))
      · rintro ⟨a, b, c, d⟩ ht
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
          Finset.mem_product, Finset.mem_product] at ht
        obtain ⟨⟨⟨ha, hb, hc, hd⟩, hs⟩, hf⟩ := ht
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
          Finset.mem_product, Finset.mem_product]
        refine ⟨⟨⟨ha, hb⟩, hf⟩, ⟨⟨hc, hd⟩, ?_⟩⟩
        have hs' : a + b = c + d := hs
        show ((c + d : ℕ) : ZMod N) = s
        rw [← hs']
        exact hf
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
          Finset.mem_product, Finset.mem_product] at hp
        obtain ⟨⟨⟨ha, hb⟩, h1⟩, ⟨⟨hc, hd⟩, h2⟩⟩ := hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
          Finset.mem_product, Finset.mem_product]
        refine ⟨⟨⟨ha, hb, hc, hd⟩, ?_⟩, h1⟩
        have h1' : ((a + b : ℕ) : ZMod N) = s := h1
        have h2' : ((c + d : ℕ) : ZMod N) = s := h2
        exact (hmod N (a + b) (c + d) (by have := hA a ha; have := hA b hb; omega)
          (by have := hA c hc; have := hA d hd; omega)).mp (h1'.trans h2'.symm)
      · rintro ⟨a, b, c, d⟩ _
        rfl
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
        rfl
  refine ⟨⟨?_, ?_⟩, ?_, P3, ?_⟩
  · intro A
    refine ⟨?_, ?_, hEven A⟩
    · apply Finset.card_le_card_of_injOn (fun x => (x, x, x))
      · intro x hx
        exact (memT A x x x).mpr ⟨hx, hx, hx, by ring⟩
      · intro x _ y _ h
        exact congrArg Prod.fst h
    · calc (OMA.S_mo_469975.threeAPSet A).card ≤ (A ×ˢ A).card := by
            apply Finset.card_le_card_of_injOn (fun t => (t.1, t.2.2))
            · rintro ⟨x, y, z⟩ ht
              obtain ⟨hx, _, hz, _⟩ := (memT A x y z).mp ht
              exact Finset.mem_product.mpr ⟨hx, hz⟩
            · rintro ⟨x, y, z⟩ hx ⟨x', y', z'⟩ hx' h
              obtain ⟨_, _, _, hs⟩ := (memT A x y z).mp hx
              obtain ⟨_, _, _, hs'⟩ := (memT A x' y' z').mp hx'
              have e1 : x = x' := congrArg Prod.fst h
              have e2 : z = z' := congrArg Prod.snd h
              have e3 : y = y' := by omega
              rw [e1, e2, e3]
        _ = A.card ^ 2 := by rw [Finset.card_product, sq]
  · intro a q X x y z ht hxy
    obtain ⟨hx, hy, hz, hs⟩ := (memT _ x y z).mp ht
    rw [OMA.S_mo_469975.primesInAP, Finset.mem_filter] at hx hy hz
    have hdq : q ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp (hx.2.2.trans hy.2.2.symm)
    refine ⟨hdq, (Nat.modEq_iff_dvd' (by omega)).mp (hy.2.2.trans hz.2.2.symm),
      fun hx2 => Nat.lcm_dvd ?_ hdq⟩
    obtain ⟨i, hi⟩ := hx.2.1.odd_of_ne_two (by omega)
    obtain ⟨j, hj⟩ := hy.2.1.odd_of_ne_two (by omega)
    exact ⟨j - i, by omega⟩
  · intro a0 q X hq
    obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ, ∀ m, φ m = q * m + a0 % q :=
      ⟨fun m => q * m + a0 % q, fun _ => rfl⟩
    have hinj : Function.Injective φ := by
      intro m n h
      rw [hφ, hφ] at h
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel h)
    have hadd : ∀ a b c d, φ a + φ b = φ c + φ d ↔ a + b = c + d := by
      intro a b c d
      rw [hφ, hφ, hφ, hφ]
      constructor
      · intro h
        apply Nat.eq_of_mul_eq_mul_left hq
        rw [mul_add, mul_add]
        omega
      · intro h
        have h' : q * (a + b) = q * (c + d) := by rw [h]
        rw [mul_add, mul_add] at h'
        omega
    have hP : OMA.S_mo_469975.primesInAP a0 q X =
        (OMA.S_mo_469975.compressedPrimes a0 q X).image φ := by
      ext p
      constructor
      · intro hp
        have hp' := hp
        rw [OMA.S_mo_469975.primesInAP, Finset.mem_filter, Finset.mem_Icc] at hp'
        have e : φ (p / q) = p := by rw [hφ, ← hp'.2.2, Nat.div_add_mod]
        refine Finset.mem_image.mpr ⟨p / q, ?_, e⟩
        rw [OMA.S_mo_469975.compressedPrimes, Finset.mem_filter, Finset.mem_range]
        refine ⟨by have := Nat.div_le_self p q; omega, ?_⟩
        rw [← hφ, e]
        exact hp
      · intro h
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
        rw [OMA.S_mo_469975.compressedPrimes, Finset.mem_filter] at hm
        rw [hφ]
        exact hm.2
    have hΦ3 : Function.Injective (fun t : ℕ × ℕ × ℕ => (φ t.1, φ t.2.1, φ t.2.2)) := by
      rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨hinj h.1, hinj h.2.1, hinj h.2.2⟩
    have hΦ4 : Function.Injective
        (fun t : ℕ × ℕ × ℕ × ℕ => (φ t.1, φ t.2.1, φ t.2.2.1, φ t.2.2.2)) := by
      rintro ⟨a, b, c, d⟩ ⟨e, f, g, k⟩ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨hinj h.1, hinj h.2.1, hinj h.2.2.1, hinj h.2.2.2⟩
    have hT3 : ∀ C : Finset ℕ, OMA.S_mo_469975.threeAPSet (C.image φ) =
        (OMA.S_mo_469975.threeAPSet C).image (fun t => (φ t.1, φ t.2.1, φ t.2.2)) := by
      intro C
      ext ⟨u, v, w⟩
      constructor
      · intro h
        obtain ⟨hu, hv, hw, hs⟩ := (memT _ u v w).mp h
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        refine Finset.mem_image.mpr ⟨(x, y, z), (memT C x y z).mpr ⟨hx, hy, hz, ?_⟩, rfl⟩
        have := (hadd x z y y).mp (by rw [hs, two_mul])
        omega
      · intro h
        obtain ⟨⟨x, y, z⟩, ht, he⟩ := Finset.mem_image.mp h
        obtain ⟨hx, hy, hz, hs⟩ := (memT C x y z).mp ht
        rw [← he]
        refine (memT _ _ _ _).mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy,
          Finset.mem_image_of_mem _ hz, ?_⟩
        rw [two_mul]
        exact (hadd x z y y).mpr (by omega)
    have hQ4 : ∀ C : Finset ℕ,
        ((C.image φ) ×ˢ (C.image φ) ×ˢ (C.image φ) ×ˢ (C.image φ)).filter
          (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2) =
        ((C ×ˢ C ×ˢ C ×ˢ C).filter (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2)).image
          (fun t => (φ t.1, φ t.2.1, φ t.2.2.1, φ t.2.2.2)) := by
      intro C
      ext ⟨u1, u2, u3, u4⟩
      constructor
      · intro h
        simp only [Finset.mem_filter, Finset.mem_product] at h
        obtain ⟨⟨h1, h2, h3, h4⟩, hs⟩ := h
        obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨x3, hx3, rfl⟩ := Finset.mem_image.mp h3
        obtain ⟨x4, hx4, rfl⟩ := Finset.mem_image.mp h4
        refine Finset.mem_image.mpr ⟨(x1, x2, x3, x4), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨hx1, hx2, hx3, hx4⟩, (hadd _ _ _ _).mp hs⟩
      · intro h
        obtain ⟨⟨x1, x2, x3, x4⟩, ht, he⟩ := Finset.mem_image.mp h
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product] at ht
        obtain ⟨⟨hx1, hx2, hx3, hx4⟩, hs⟩ := ht
        rw [← he, Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨Finset.mem_image_of_mem _ hx1, Finset.mem_image_of_mem _ hx2,
          Finset.mem_image_of_mem _ hx3, Finset.mem_image_of_mem _ hx4⟩,
          (hadd x1 x2 x3 x4).mpr hs⟩
    rw [hP, hT3, Finset.card_image_of_injective _ hΦ3, OMA.S_mo_469975.additiveEnergy,
      OMA.S_mo_469975.additiveEnergy, hQ4, Finset.card_image_of_injective _ hΦ4]
    exact ⟨rfl, rfl⟩
  · intro N _ A hA
    obtain ⟨h3a, h3b⟩ := P3 N A hA
    rw [h3a, h3b]
    have inj : Set.InjOn (fun y : ℕ => 2 * (y : ZMod N)) ↑A := by
      intro x hx y hy h
      have h' : 2 * (x : ZMod N) = 2 * (y : ZMod N) := h
      rw [h2, h2] at h'
      have := (hmod N _ _ (hA x hx) (hA y hy)).mp h'
      omega
    have e : ∑ y ∈ A, (OMA.S_mo_469975.sumConv N A (2 * (y : ZMod N))) ^ 2 =
        ∑ s ∈ A.image (fun y : ℕ => 2 * (y : ZMod N)), (OMA.S_mo_469975.sumConv N A s) ^ 2 :=
      (Finset.sum_image (f := fun s => (OMA.S_mo_469975.sumConv N A s) ^ 2) inj).symm
    calc (∑ y ∈ A, OMA.S_mo_469975.sumConv N A (2 * (y : ZMod N))) ^ 2
        ≤ (A.card : ℤ) * ∑ y ∈ A, (OMA.S_mo_469975.sumConv N A (2 * (y : ZMod N))) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (A.card : ℤ) * ∑ s : ZMod N, (OMA.S_mo_469975.sumConv N A s) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [e]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => sq_nonneg _)
