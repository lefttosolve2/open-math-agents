import OMAStatements.S_mo_469975
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_469975

private lemma zmod_natCast_eq_iff_of_lt {N a b : ℕ} (ha : a < N) (hb : b < N) :
    ((a : ZMod N) = (b : ZMod N)) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private lemma nat_cast_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    ((∑ i ∈ s, f i : ℕ) : ℤ) = ∑ i ∈ s, (f i : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]

private lemma cauchy_schwarz_int (A : Finset ℕ) (f : ℕ → ℤ) :
    (∑ y ∈ A, f y) ^ 2 ≤ (A.card : ℤ) * ∑ y ∈ A, (f y) ^ 2 := by
  have hnn : (0 : ℤ) ≤ ∑ x ∈ A, ∑ y ∈ A, (f x - f y) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexpand : (∑ x ∈ A, ∑ y ∈ A, (f x - f y) ^ 2) =
      2 * ((A.card : ℤ) * ∑ y ∈ A, (f y) ^ 2 - (∑ y ∈ A, f y) ^ 2) := by
    have hsq : ∀ x y : ℕ, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2 := by
      intro x y; ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma zmod_conv_identities {N : ℕ} [NeZero N] (A : Finset ℕ)
    (hA : ∀ x ∈ A, 2 * x < N) :
    ((threeAPSet A).card : ℤ) = ∑ y ∈ A, sumConv N A (2 * (y : ZMod N)) ∧
    (additiveEnergy A : ℤ) = ∑ s : ZMod N, (sumConv N A s) ^ 2 := by
  constructor
  · have hnat : (threeAPSet A).card =
        ∑ y ∈ A, ((A ×ˢ A).filter (fun p => ((p.1 + p.2 : ℕ) : ZMod N) = 2 * (y : ZMod N))).card := by
      rw [threeAPSet, Finset.card_filter, Finset.sum_product]
      simp_rw [Finset.sum_product]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun z hz => ?_))
      have hx' := hA x hx
      have hy' := hA y hy
      have hz' := hA z hz
      have hcast : (2 * (y : ZMod N)) = (((2 * y : ℕ) : ZMod N)) := by push_cast; rfl
      have hiff : (((x + z : ℕ) : ZMod N) = 2 * (y : ZMod N)) ↔ x + z = 2 * y := by
        rw [hcast]
        exact zmod_natCast_eq_iff_of_lt (by omega) (by omega)
      by_cases h : x + z = 2 * y
      · rw [if_pos h, if_pos (hiff.mpr h)]
      · rw [if_neg h, if_neg (mt hiff.mp h)]
    rw [hnat, nat_cast_sum]
    rfl
  · have hnat : additiveEnergy A =
        ∑ s : ZMod N, (((A ×ˢ A).filter (fun p => ((p.1 + p.2 : ℕ) : ZMod N) = s)).card) ^ 2 := by
      have hrhs : (∑ s : ZMod N,
          (((A ×ˢ A).filter (fun p => ((p.1 + p.2 : ℕ) : ZMod N) = s)).card) ^ 2) =
          ∑ p ∈ A ×ˢ A, ∑ q ∈ A ×ˢ A,
            if ((p.1 + p.2 : ℕ) : ZMod N) = ((q.1 + q.2 : ℕ) : ZMod N) then 1 else 0 := by
        have hsq : ∀ s : ZMod N,
            (((A ×ˢ A).filter (fun p => ((p.1 + p.2 : ℕ) : ZMod N) = s)).card) ^ 2 =
            ∑ p ∈ A ×ˢ A, ∑ q ∈ A ×ˢ A,
              if ((p.1 + p.2 : ℕ) : ZMod N) = s ∧ ((q.1 + q.2 : ℕ) : ZMod N) = s then 1 else 0 := by
          intro s
          rw [sq, Finset.card_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          split_ifs <;> simp_all
        simp_rw [hsq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        by_cases hpq : ((p.1 + p.2 : ℕ) : ZMod N) = ((q.1 + q.2 : ℕ) : ZMod N)
        · rw [if_pos hpq, Finset.sum_eq_single ((p.1 + p.2 : ℕ) : ZMod N)]
          · simp [hpq]
          · intro s _ hs
            exact if_neg (fun h => hs h.1.symm)
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · rw [if_neg hpq]
          refine Finset.sum_eq_zero (fun s _ => ?_)
          exact if_neg (fun h => hpq (h.1.trans h.2.symm))
      rw [hrhs, additiveEnergy, Finset.card_filter]
      simp_rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb =>
        Finset.sum_congr rfl (fun c hc => Finset.sum_congr rfl (fun d hd => ?_))))
      have ha' := hA a ha
      have hb' := hA b hb
      have hc' := hA c hc
      have hd' := hA d hd
      have hiff : (((a + b : ℕ) : ZMod N) = ((c + d : ℕ) : ZMod N)) ↔ a + b = c + d :=
        zmod_natCast_eq_iff_of_lt (by omega) (by omega)
      by_cases h : a + b = c + d
      · rw [if_pos h, if_pos (hiff.mpr h)]
      · rw [if_neg h, if_neg (mt hiff.mp h)]
    rw [hnat, nat_cast_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp [sumConv]

theorem OMA.solution : type_of% @OMA.S_mo_469975.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro A
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.card_le_card_of_injOn (fun x => (x, x, x)) ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, threeAPSet, Finset.mem_filter, Finset.mem_product] at hx ⊢
        exact ⟨⟨hx, hx, hx⟩, by omega⟩
      · intro x _ y _ hxy
        exact (Prod.mk.inj hxy).1
    · have hle : (threeAPSet A).card ≤ (A ×ˢ A).card := by
        refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) ?_ ?_
        · intro t ht
          simp only [Finset.mem_coe, threeAPSet, Finset.mem_filter, Finset.mem_product] at ht ⊢
          exact ⟨ht.1.1, ht.1.2.1⟩
        · intro t₁ ht₁ t₂ ht₂ h12
          simp only [Finset.mem_coe, threeAPSet, Finset.mem_filter, Finset.mem_product] at ht₁ ht₂
          have h1 : t₁.1 = t₂.1 := (Prod.mk.inj h12).1
          have h2 : t₁.2.1 = t₂.2.1 := (Prod.mk.inj h12).2
          have h3 : t₁.2.2 = t₂.2.2 := by omega
          rcases t₁ with ⟨x₁, y₁, z₁⟩
          rcases t₂ with ⟨x₂, y₂, z₂⟩
          dsimp only at h1 h2 h3
          subst h1; subst h2; subst h3; rfl
      simpa [Finset.card_product, sq] using hle
    · let diag : Finset (ℕ × ℕ × ℕ) := A.image (fun x => (x, x, x))
      let nontriv : Finset (ℕ × ℕ × ℕ) := (threeAPSet A).filter (fun t => t.1 ≠ t.2.1)
      have hdiag_card : diag.card = A.card := by
        refine Finset.card_image_of_injective A (fun x y h => (Prod.mk.inj h).1)
      have hdisj : Disjoint diag nontriv := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rcases Finset.mem_image.mp ht1 with ⟨x, _, rfl⟩
        simp [nontriv] at ht2
      have hunion : diag ∪ nontriv = threeAPSet A := by
        ext ⟨x, y, z⟩
        simp only [Finset.mem_union, diag, nontriv, Finset.mem_image, Finset.mem_filter,
          threeAPSet, Finset.mem_product]
        constructor
        · rintro (⟨a, ha, h⟩ | ⟨⟨hmem, hap⟩, _⟩)
          · rcases Prod.mk.inj h with ⟨rfl, h2⟩
            rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            exact ⟨⟨ha, ha, ha⟩, by omega⟩
          · exact ⟨hmem, hap⟩
        · rintro ⟨⟨hx, hy, hz⟩, hap⟩
          by_cases hxy : x = y
          · left
            refine ⟨x, hx, ?_⟩
            have hxz : x = z := by omega
            subst hxy; subst hxz; rfl
          · right
            exact ⟨⟨⟨hx, hy, hz⟩, hap⟩, hxy⟩
      have hsub : (threeAPSet A).card - A.card = nontriv.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hdiag_card, Nat.add_sub_cancel_left]
      rw [hsub]
      let inc : Finset (ℕ × ℕ × ℕ) := nontriv.filter (fun t => t.1 < t.2.1)
      let dec : Finset (ℕ × ℕ × ℕ) := nontriv.filter (fun t => t.2.1 < t.1)
      have hdisj2 : Disjoint inc dec := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [inc, dec, Finset.mem_filter] at ht1 ht2
        omega
      have hunion2 : inc ∪ dec = nontriv := by
        ext t
        simp only [Finset.mem_union, inc, dec, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          have hne : t.1 ≠ t.2.1 := (Finset.mem_filter.mp h).2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hgt⟩
      have hbij : inc.card = dec.card := by
        refine Finset.card_bij (fun t _ => (t.2.2, t.2.1, t.1)) ?_ ?_ ?_
        · intro ⟨x, y, z⟩ ht
          simp only [inc, dec, nontriv, threeAPSet, Finset.mem_filter, Finset.mem_product] at ht ⊢
          exact ⟨⟨⟨⟨ht.1.1.1.2.2, ht.1.1.1.2.1, ht.1.1.1.1⟩, by omega⟩, by omega⟩, by omega⟩
        · intro ⟨x₁, y₁, z₁⟩ _ ⟨x₂, y₂, z₂⟩ _ heq
          dsimp only at heq
          rcases Prod.mk.inj heq with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          rfl
        · intro ⟨x, y, z⟩ ht
          simp only [inc, dec, nontriv, threeAPSet, Finset.mem_filter, Finset.mem_product] at ht ⊢
          refine ⟨(z, y, x), ?_, rfl⟩
          dsimp only
          exact ⟨⟨⟨⟨ht.1.1.1.2.2, ht.1.1.1.2.1, ht.1.1.1.1⟩, by omega⟩, by omega⟩, by omega⟩
      rw [← hunion2, Finset.card_union_of_disjoint hdisj2, ← hbij]
      exact ⟨inc.card, rfl⟩
  · intro a q X x y z hmem hxy
    simp only [threeAPSet, primesInAP, Finset.mem_filter, Finset.mem_product] at hmem
    rcases hmem with ⟨⟨⟨_, hxp, hxm⟩, ⟨_, hyp, hym⟩, ⟨_, _, hzm⟩⟩, hap⟩
    have hmodeq : x ≡ y [MOD q] := hxm.trans hym.symm
    have hdvd1 : q ∣ (y - x) := (Nat.modEq_iff_dvd' hxy).mp hmodeq
    have hzy : z - y = y - x := by omega
    refine ⟨hdvd1, hzy ▸ hdvd1, ?_⟩
    intro hx2
    have hodd_x : Odd x := hxp.odd_of_ne_two (by omega)
    have hodd_y : Odd y := hyp.odd_of_ne_two (by omega)
    have h2dvd : 2 ∣ (y - x) := by
      rcases hodd_x with ⟨kx, rfl⟩
      rcases hodd_y with ⟨ky, rfl⟩
      refine ⟨ky - kx, ?_⟩
      omega
    exact Nat.lcm_dvd h2dvd hdvd1
  · intro a q X hq
    have hmod : a % q < q := Nat.mod_lt a hq
    have hdiv : ∀ m : ℕ, (q * m + a % q) / q = m := by
      intro m
      rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hmod, add_zero]
    have hmem_comp : ∀ x : ℕ, x ∈ primesInAP a q X →
        x / q ∈ compressedPrimes a q X ∧ q * (x / q) + a % q = x := by
      intro x hx
      have hx' := hx
      simp only [primesInAP, Finset.mem_filter, Finset.mem_Icc] at hx'
      have hxq : q * (x / q) + a % q = x := by rw [← hx'.2.2]; exact Nat.div_add_mod x q
      have hxlt : x / q < X + 1 := Nat.lt_succ_of_le ((Nat.div_le_self x q).trans hx'.1.2)
      refine ⟨?_, hxq⟩
      simp only [compressedPrimes, Finset.mem_filter, Finset.mem_range]
      exact ⟨hxlt, by rwa [hxq]⟩
    constructor
    · refine Finset.card_bij (fun t _ => (t.1 / q, t.2.1 / q, t.2.2 / q)) ?_ ?_ ?_
      · intro t ht
        simp only [threeAPSet, Finset.mem_filter, Finset.mem_product] at ht ⊢
        rcases hmem_comp t.1 ht.1.1 with ⟨hc1, he1⟩
        rcases hmem_comp t.2.1 ht.1.2.1 with ⟨hc2, he2⟩
        rcases hmem_comp t.2.2 ht.1.2.2 with ⟨hc3, he3⟩
        refine ⟨⟨hc1, hc2, hc3⟩, ?_⟩
        have hmul : q * (t.1 / q + t.2.2 / q) = q * (2 * (t.2.1 / q)) := by nlinarith
        exact Nat.eq_of_mul_eq_mul_left hq hmul
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [threeAPSet, Finset.mem_filter, Finset.mem_product] at ht₁ ht₂
        rcases Prod.mk.inj heq with ⟨h1, h23⟩
        rcases Prod.mk.inj h23 with ⟨h2, h3⟩
        have hx1 : t₁.1 = t₂.1 := by
          rw [← (hmem_comp t₁.1 ht₁.1.1).2, ← (hmem_comp t₂.1 ht₂.1.1).2, h1]
        have hy1 : t₁.2.1 = t₂.2.1 := by
          rw [← (hmem_comp t₁.2.1 ht₁.1.2.1).2, ← (hmem_comp t₂.2.1 ht₂.1.2.1).2, h2]
        have hz1 : t₁.2.2 = t₂.2.2 := by
          rw [← (hmem_comp t₁.2.2 ht₁.1.2.2).2, ← (hmem_comp t₂.2.2 ht₂.1.2.2).2, h3]
        rcases t₁ with ⟨x₁, y₁, z₁⟩
        rcases t₂ with ⟨x₂, y₂, z₂⟩
        dsimp only at hx1 hy1 hz1
        subst hx1; subst hy1; subst hz1; rfl
      · intro s hs
        simp only [threeAPSet, compressedPrimes, Finset.mem_filter, Finset.mem_product] at hs
        rcases hs with ⟨⟨⟨_, hx⟩, ⟨_, hy⟩, ⟨_, hz⟩⟩, hap⟩
        refine ⟨(q * s.1 + a % q, q * s.2.1 + a % q, q * s.2.2 + a % q), ?_, ?_⟩
        · simp only [threeAPSet, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hx, hy, hz⟩, by nlinarith⟩
        · rcases s with ⟨m₁, m₂, m₃⟩
          simp only [hdiv]
    · unfold additiveEnergy
      refine Finset.card_bij (fun t _ => (t.1 / q, t.2.1 / q, t.2.2.1 / q, t.2.2.2 / q)) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
        rcases hmem_comp t.1 ht.1.1 with ⟨hc1, he1⟩
        rcases hmem_comp t.2.1 ht.1.2.1 with ⟨hc2, he2⟩
        rcases hmem_comp t.2.2.1 ht.1.2.2.1 with ⟨hc3, he3⟩
        rcases hmem_comp t.2.2.2 ht.1.2.2.2 with ⟨hc4, he4⟩
        refine ⟨⟨hc1, hc2, hc3, hc4⟩, ?_⟩
        have hmul : q * (t.1 / q + t.2.1 / q) = q * (t.2.2.1 / q + t.2.2.2 / q) := by nlinarith
        exact Nat.eq_of_mul_eq_mul_left hq hmul
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, Finset.mem_product] at ht₁ ht₂
        rcases Prod.mk.inj heq with ⟨h1, h234⟩
        rcases Prod.mk.inj h234 with ⟨h2, h34⟩
        rcases Prod.mk.inj h34 with ⟨h3, h4⟩
        have hx1 : t₁.1 = t₂.1 := by
          rw [← (hmem_comp t₁.1 ht₁.1.1).2, ← (hmem_comp t₂.1 ht₂.1.1).2, h1]
        have hx2 : t₁.2.1 = t₂.2.1 := by
          rw [← (hmem_comp t₁.2.1 ht₁.1.2.1).2, ← (hmem_comp t₂.2.1 ht₂.1.2.1).2, h2]
        have hx3 : t₁.2.2.1 = t₂.2.2.1 := by
          rw [← (hmem_comp t₁.2.2.1 ht₁.1.2.2.1).2, ← (hmem_comp t₂.2.2.1 ht₂.1.2.2.1).2, h3]
        have hx4 : t₁.2.2.2 = t₂.2.2.2 := by
          rw [← (hmem_comp t₁.2.2.2 ht₁.1.2.2.2).2, ← (hmem_comp t₂.2.2.2 ht₂.1.2.2.2).2, h4]
        rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩
        rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
        dsimp only at hx1 hx2 hx3 hx4
        subst hx1; subst hx2; subst hx3; subst hx4; rfl
      · intro s hs
        simp only [compressedPrimes, Finset.mem_filter, Finset.mem_product] at hs
        rcases hs with ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩⟩, heq⟩
        refine ⟨(q * s.1 + a % q, q * s.2.1 + a % q, q * s.2.2.1 + a % q, q * s.2.2.2 + a % q),
          ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨h1, h2, h3, h4⟩, by nlinarith⟩
        · rcases s with ⟨m₁, m₂, m₃, m₄⟩
          simp only [hdiv]
  · intro N _ A hA
    exact zmod_conv_identities A hA
  · intro N _ A hA
    rcases zmod_conv_identities A hA with ⟨h3ap, henergy⟩
    rw [h3ap, henergy]
    have hcs := cauchy_schwarz_int A (fun y => sumConv N A (2 * (y : ZMod N)))
    have hinj : Set.InjOn (fun y : ℕ => (2 * (y : ZMod N))) (A : Set ℕ) := by
      intro y₁ hy₁ y₂ hy₂ heq
      dsimp only at heq
      have h1 := hA y₁ hy₁
      have h2 := hA y₂ hy₂
      have hcast1 : 2 * (y₁ : ZMod N) = ((2 * y₁ : ℕ) : ZMod N) := by push_cast; rfl
      have hcast2 : 2 * (y₂ : ZMod N) = ((2 * y₂ : ℕ) : ZMod N) := by push_cast; rfl
      rw [hcast1, hcast2, zmod_natCast_eq_iff_of_lt h1 h2] at heq
      omega
    have hle_sum : (∑ y ∈ A, (sumConv N A (2 * (y : ZMod N))) ^ 2) ≤
        ∑ s : ZMod N, (sumConv N A s) ^ 2 := by
      have himg : (∑ s ∈ A.image (fun y : ℕ => (2 * (y : ZMod N))), (sumConv N A s) ^ 2) =
          ∑ y ∈ A, (sumConv N A (2 * (y : ZMod N))) ^ 2 :=
        Finset.sum_image (fun y₁ hy₁ y₂ hy₂ heq => hinj hy₁ hy₂ heq)
      rw [← himg]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    exact hcs.trans (mul_le_mul_of_nonneg_left hle_sum (Nat.cast_nonneg _))
