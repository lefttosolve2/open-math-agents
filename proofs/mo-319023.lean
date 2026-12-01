import OMAStatements.S_mo_319023
import Mathlib

theorem W319_central_div {D : Type*} [DivisionRing D] (a : D) (S : Set D) (hS : S.Finite)
    (h : ∀ g : D, g ≠ 0 → g * a * g⁻¹ ∈ S) (y : D) : y * a = a * y := by
  by_contra hya
  set C : Set D := {c | c * a = a * c} with hC
  have hyc : ∀ c ∈ C, y + c ≠ 0 := by
    intro c hc h0
    have : y = -c := eq_neg_of_add_eq_zero_left h0
    apply hya
    rw [this, neg_mul, mul_neg, hc]
  have hconj : ∀ g : D, g ≠ 0 → ∀ p, g * a * g⁻¹ = p → g * a = p * g := by
    intro g hg p hp
    rw [← hp, mul_assoc (g * a), inv_mul_cancel₀ hg, mul_one]
  have hCfin : C.Finite := by
    refine Set.Finite.of_finite_image (f := fun c => (y + c) * a * (y + c)⁻¹) ?_ ?_
    · exact hS.subset (by rintro _ ⟨c, hc, rfl⟩; exact h _ (hyc c hc))
    · intro c hc d hd hcd
      by_contra hne
      beta_reduce at hcd
      have e1 := hconj (y + c) (hyc c hc) _ rfl
      have e2 := hconj (y + d) (hyc d hd) _ hcd.symm
      set p := (y + c) * a * (y + c)⁻¹
      have e3 : (c - d) * a = p * (c - d) := by
        rw [sub_mul, mul_sub]
        have : c * a - d * a = (y + c) * a - (y + d) * a := by noncomm_ring
        rw [this, e1, e2]; noncomm_ring
      have hcd' : c - d ≠ 0 := sub_ne_zero.mpr hne
      have e4 : (c - d) * a = a * (c - d) := by
        rw [sub_mul, mul_sub, show c * a = a * c from hc, show d * a = a * d from hd]
      have hp : p = a := by
        have := e3.symm.trans e4
        exact mul_right_cancel₀ hcd' this
      apply hya
      have e5 := e1
      rw [hp] at e5
      have : y * a = (y + c) * a - c * a := by noncomm_ring
      rw [this, e5, show c * a = a * c from hc]; noncomm_ring
  -- representatives
  have hrep : ∀ p ∈ S, ∃ r : D, (∃ g : D, g ≠ 0 ∧ g * a * g⁻¹ = p) → r ≠ 0 ∧ r * a * r⁻¹ = p := by
    intro p _
    by_cases hp : ∃ g : D, g ≠ 0 ∧ g * a * g⁻¹ = p
    · obtain ⟨g, hg⟩ := hp
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' hp⟩
  choose r hr using hrep
  have hfin : (Set.univ : Set D).Finite := by
    have h1 : ((fun q : D × D => q.1 * q.2) '' (((fun p : S => r p.1 p.2) '' Set.univ) ×ˢ C) ∪ {0}).Finite := by
      refine Set.Finite.union (Set.Finite.image _ (Set.Finite.prod ?_ hCfin)) (Set.finite_singleton 0)
      have : Finite S := hS.to_subtype
      exact Set.toFinite _
    refine h1.subset ?_
    intro g _
    by_cases hg : g = 0
    · exact Or.inr hg
    · left
      set p := g * a * g⁻¹
      have hpS : p ∈ S := h g hg
      obtain ⟨hr0, hrp⟩ := hr p hpS ⟨g, hg, rfl⟩
      refine ⟨(r p hpS, (r p hpS)⁻¹ * g), ⟨⟨⟨p, hpS⟩, trivial, rfl⟩, ?_⟩, ?_⟩
      · show (r p hpS)⁻¹ * g * a = a * ((r p hpS)⁻¹ * g)
        have e1 := hconj _ hr0 _ hrp
        have e2 := hconj _ hg _ rfl
        set R := r p hpS
        calc R⁻¹ * g * a = R⁻¹ * (g * a) := by rw [mul_assoc]
          _ = R⁻¹ * (p * g) := by rw [e2]
          _ = R⁻¹ * (R * a * R⁻¹) * g := by rw [hrp]; noncomm_ring
          _ = a * (R⁻¹ * g) := by
            simp only [mul_assoc, inv_mul_cancel_left₀ hr0]
      · show r p hpS * ((r p hpS)⁻¹ * g) = g
        rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
  have : Finite D := Set.finite_univ_iff.mp hfin
  exact hya ((Finite.isDomain_to_isField D).mul_comm y a)

open scoped WithZero

theorem W319_exp_iff (γ : ℤᵐ⁰) : γ ≤ WithZero.exp (-((1:ℕ):ℤ)) ↔ γ < 1 := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp
  · rw [← WithZero.exp_log h, ← WithZero.exp_zero, WithZero.exp_le_exp, WithZero.exp_lt_exp]
    omega

theorem W319_le_one {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰]
    (x : OMA.S_mo_319023.Integers K) : (Valued.v : Valuation K ℤᵐ⁰) (x : K) ≤ 1 := x.2

def W319_rc (K : Type*) [DivisionRing K] [Valued K ℤᵐ⁰] :
    RingCon (OMA.S_mo_319023.Integers K) where
  r x y := (Valued.v : Valuation K ℤᵐ⁰) ((x : K) - y) < 1
  iseqv := by
    refine ⟨fun x => by simp, fun {x y} h => by rwa [Valuation.map_sub_swap], fun {x y z} h1 h2 => ?_⟩
    have : (x : K) - z = ((x : K) - y) + ((y : K) - z) := by abel
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)
  add' := by
    intro w x y z h1 h2
    have : ((w + y : OMA.S_mo_319023.Integers K) : K) - ((x + z : OMA.S_mo_319023.Integers K) : K)
        = ((w : K) - x) + ((y : K) - z) := by push_cast; abel
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)
  mul' := by
    intro w x y z h1 h2
    have : ((w * y : OMA.S_mo_319023.Integers K) : K) - ((x * z : OMA.S_mo_319023.Integers K) : K)
        = (w : K) * ((y : K) - z) + ((w : K) - x) * (z : K) := by push_cast; noncomm_ring
    rw [this]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_mul]
      calc _ ≤ 1 * (Valued.v : Valuation K ℤᵐ⁰) ((y : K) - z) :=
            mul_le_mul_of_nonneg_right (W319_le_one w) zero_le
        _ < 1 := by rwa [one_mul]
    · rw [Valuation.map_mul]
      calc _ ≤ (Valued.v : Valuation K ℤᵐ⁰) ((w : K) - x) * 1 :=
            mul_le_mul_of_nonneg_left (W319_le_one z) zero_le
        _ < 1 := by rwa [mul_one]

theorem W319_unit_v {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰]
    (u : (OMA.S_mo_319023.Integers K)ˣ) : (Valued.v : Valuation K ℤᵐ⁰) ((u : OMA.S_mo_319023.Integers K) : K) = 1 := by
  have h1 := W319_le_one (u : OMA.S_mo_319023.Integers K)
  have h2 := W319_le_one (↑u⁻¹ : OMA.S_mo_319023.Integers K)
  have h3 : ((u : OMA.S_mo_319023.Integers K) : K) * ((↑u⁻¹ : OMA.S_mo_319023.Integers K) : K) = 1 := by
    exact_mod_cast congrArg Subtype.val u.mul_inv
  have h4 := congrArg (Valued.v : Valuation K ℤᵐ⁰) h3
  rw [Valuation.map_mul, Valuation.map_one] at h4
  refine le_antisymm h1 ?_
  calc (1 : ℤᵐ⁰) = _ := h4.symm
    _ ≤ (Valued.v : Valuation K ℤᵐ⁰) ((u : OMA.S_mo_319023.Integers K) : K) * 1 := mul_le_mul_of_nonneg_left h2 zero_le
    _ = _ := mul_one _

theorem W319_isUnit {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰]
    (x : OMA.S_mo_319023.Integers K) (hx : ¬ (Valued.v : Valuation K ℤᵐ⁰) (x : K) < 1) : IsUnit x := by
  have hv : (Valued.v : Valuation K ℤᵐ⁰) (x : K) = 1 := le_antisymm (W319_le_one x) (not_lt.mp hx)
  have hx0 : (x : K) ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hv; exact zero_ne_one hv
  have hy : (x : K)⁻¹ ∈ OMA.S_mo_319023.Integers K := by
    show (Valued.v : Valuation K ℤᵐ⁰) (x : K)⁻¹ ≤ 1
    rw [map_inv₀, hv, inv_one]
  exact ⟨⟨x, ⟨_, hy⟩, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩

theorem W319_nontriv (K : Type*) [DivisionRing K] [Valued K ℤᵐ⁰] : Nontrivial (W319_rc K).Quotient := by
  refine ⟨⟨((0 : OMA.S_mo_319023.Integers K) : (W319_rc K).Quotient),
    ((1 : OMA.S_mo_319023.Integers K) : (W319_rc K).Quotient), ?_⟩⟩
  intro h
  have := (RingCon.eq (W319_rc K)).mp h
  change (Valued.v : Valuation K ℤᵐ⁰) (((0 : OMA.S_mo_319023.Integers K) : K) - ((1 : OMA.S_mo_319023.Integers K) : K)) < 1 at this
  simp at this

theorem W319_unitOrZero (K : Type*) [DivisionRing K] [Valued K ℤᵐ⁰] :
    ∀ z : (W319_rc K).Quotient, IsUnit z ∨ z = 0 := by
  intro z
  refine Quotient.inductionOn' z (fun x => ?_)
  change IsUnit (x : (W319_rc K).Quotient) ∨ (x : (W319_rc K).Quotient) = 0
  by_cases hx : (Valued.v : Valuation K ℤᵐ⁰) (x : K) < 1
  · right
    rw [← RingCon.coe_zero, RingCon.eq]
    change (Valued.v : Valuation K ℤᵐ⁰) ((x : K) - ((0 : OMA.S_mo_319023.Integers K) : K)) < 1
    simpa using hx
  · left
    exact (W319_isUnit x hx).map (W319_rc K).mk'

theorem W319_cover {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰]
    (F : Set (OMA.S_mo_319023.Integers K)) (hF : IsCompact F) :
    ∃ T : Finset (OMA.S_mo_319023.Integers K), (∀ t ∈ T, t ∈ F) ∧
      ∀ x ∈ F, ∃ t ∈ T, W319_rc K t x := by
  have hopen : IsOpen {z : K | (Valued.v : Valuation K ℤᵐ⁰) z < 1} := by
    have := Valued.isOpen_ball K 1
    simpa only [Valuation.restrict_lt_one_iff] using this
  obtain ⟨T, hT1, hT2⟩ := hF.elim_nhds_subcover (fun t => {x | W319_rc K t x}) (by
    intro t _
    refine IsOpen.mem_nhds ?_ ?_
    · exact hopen.preimage (continuous_const.sub continuous_subtype_val)
    · exact (W319_rc K).refl t)
  refine ⟨T, hT1, fun x hx => ?_⟩
  have := hT2 hx
  simp only [Set.mem_iUnion] at this
  obtain ⟨t, ht, hx⟩ := this
  exact ⟨t, ht, hx⟩

theorem W319_claim {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰]
    (F : Set (OMA.S_mo_319023.Integers K)) (hF : IsCompact F)
    (hinv : ∀ x ∈ F, ∀ u : (OMA.S_mo_319023.Integers K)ˣ, OMA.S_mo_319023.unitConjugate u x ∈ F)
    (b : OMA.S_mo_319023.Integers K) (hb : b ∈ F) (u : (OMA.S_mo_319023.Integers K)ˣ) :
    W319_rc K ((u : OMA.S_mo_319023.Integers K) * b) (b * u) := by
  obtain ⟨T, hT1, hT2⟩ := W319_cover F hF
  have := W319_nontriv K
  letI : DivisionRing (W319_rc K).Quotient := DivisionRing.ofIsUnitOrEqZero (W319_unitOrZero K)
  set S : Set (W319_rc K).Quotient := (fun x : OMA.S_mo_319023.Integers K => (x : (W319_rc K).Quotient)) '' F
  have hS : S.Finite := by
    refine ((T : Set (OMA.S_mo_319023.Integers K)).toFinite.image
      (fun x : OMA.S_mo_319023.Integers K => (x : (W319_rc K).Quotient))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, htx⟩ := hT2 x hx
    exact ⟨t, ht, (RingCon.eq _).mpr htx⟩
  have hconj : ∀ g : (W319_rc K).Quotient, g ≠ 0 →
      g * (b : (W319_rc K).Quotient) * g⁻¹ ∈ S := by
    intro g hg
    refine Quotient.inductionOn' g (fun x => ?_) hg
    intro hx
    change (x : (W319_rc K).Quotient) ≠ 0 at hx
    have hxv : ¬ (Valued.v : Valuation K ℤᵐ⁰) (x : K) < 1 := by
      intro h; apply hx
      rw [← RingCon.coe_zero, RingCon.eq]
      change (Valued.v : Valuation K ℤᵐ⁰) ((x : K) - ((0 : OMA.S_mo_319023.Integers K) : K)) < 1
      simpa using h
    obtain ⟨w, rfl⟩ := W319_isUnit x hxv
    have hinvq : ((w : OMA.S_mo_319023.Integers K) : (W319_rc K).Quotient)⁻¹ =
        ((↑w⁻¹ : OMA.S_mo_319023.Integers K) : (W319_rc K).Quotient) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← RingCon.coe_mul, Units.mul_inv, RingCon.coe_one]
    change ((w : OMA.S_mo_319023.Integers K) : (W319_rc K).Quotient) * (b : (W319_rc K).Quotient) *
      ((w : OMA.S_mo_319023.Integers K) : (W319_rc K).Quotient)⁻¹ ∈ S
    rw [hinvq, ← RingCon.coe_mul, ← RingCon.coe_mul]
    exact ⟨_, hinv b hb w, rfl⟩
  have := W319_central_div (b : (W319_rc K).Quotient) S hS hconj
    ((u : OMA.S_mo_319023.Integers K) : (W319_rc K).Quotient)
  rw [← RingCon.coe_mul, ← RingCon.coe_mul, RingCon.eq] at this
  exact this

theorem W319_mem {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰] (b x : OMA.S_mo_319023.Integers K) :
    x ∈ OMA.S_mo_319023.depthBall 1 b ↔ W319_rc K b x :=
  W319_exp_iff _

theorem OMA.solution : type_of% @OMA.S_mo_319023.main := by
  intro K _ _ _ _ F hF hinv
  obtain ⟨T, hT1, hT2⟩ := W319_cover F hF
  classical
  let r : OMA.S_mo_319023.Integers K → OMA.S_mo_319023.Integers K := fun x =>
    Classical.epsilon (fun y => y ∈ F ∧ W319_rc K x y)
  have hr : ∀ t ∈ T, r t ∈ F ∧ W319_rc K t (r t) := fun t ht =>
    Classical.epsilon_spec (p := fun y => y ∈ F ∧ W319_rc K t y) ⟨t, hT1 t ht, (W319_rc K).refl t⟩
  have hreq : ∀ x x', W319_rc K x x' → r x = r x' := by
    intro x x' h
    have : (fun y => y ∈ F ∧ W319_rc K x y) = (fun y => y ∈ F ∧ W319_rc K x' y) := by
      funext y
      apply propext
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, (W319_rc K).trans ((W319_rc K).symm h) h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (W319_rc K).trans h h2⟩
    simp only [r, this]
  refine ⟨1, T.image r, one_pos, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    exact (hr t ht).1
  · intro b hb c hc hbc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rw [W319_mem] at hz1 hz2
    apply hbc
    apply hreq
    exact (W319_rc K).trans (hr t ht).2 ((W319_rc K).trans hz1
      ((W319_rc K).trans ((W319_rc K).symm hz2) ((W319_rc K).symm (hr s hs).2)))
  · intro x hx
    obtain ⟨t, ht, htx⟩ := hT2 x hx
    refine ⟨r t, Finset.mem_image_of_mem r ht, ?_⟩
    rw [W319_mem]
    exact (W319_rc K).trans ((W319_rc K).symm (hr t ht).2) htx
  · intro b hb u x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have hbF := (hr t ht).1
    set b := r t
    rw [W319_mem] at hx ⊢
    have hC := W319_claim F hF hinv b hbF u
    change (Valued.v : Valuation K ℤᵐ⁰) (((u : OMA.S_mo_319023.Integers K) * b : OMA.S_mo_319023.Integers K) - ((b * u : OMA.S_mo_319023.Integers K) : K)) < 1 at hC
    change (Valued.v : Valuation K ℤᵐ⁰) ((b : K) - (((u : OMA.S_mo_319023.Integers K) * x * ↑u⁻¹ : OMA.S_mo_319023.Integers K) : K)) < 1
    change (Valued.v : Valuation K ℤᵐ⁰) ((b : K) - (x : K)) < 1 at hx
    have hu1 : ((u : OMA.S_mo_319023.Integers K) : K) * ((↑u⁻¹ : OMA.S_mo_319023.Integers K) : K) = 1 := by
      exact_mod_cast congrArg Subtype.val u.mul_inv
    have hu2 : ((↑u⁻¹ : OMA.S_mo_319023.Integers K) : K) * ((u : OMA.S_mo_319023.Integers K) : K) = 1 := by
      exact_mod_cast congrArg Subtype.val u.inv_mul
    set U : K := ((u : OMA.S_mo_319023.Integers K) : K)
    set V : K := ((↑u⁻¹ : OMA.S_mo_319023.Integers K) : K)
    have hvU : (Valued.v : Valuation K ℤᵐ⁰) U = 1 := W319_unit_v u
    have hvV : (Valued.v : Valuation K ℤᵐ⁰) V = 1 := W319_unit_v u⁻¹
    push_cast at hC ⊢
    have key : (b : K) - U * x * V = -((U * b - b * U) * V) + U * ((b : K) - x) * V := by
      have : (b : K) = b * U * V := by rw [mul_assoc, hu1, mul_one]
      calc (b : K) - U * x * V = b * U * V - U * x * V := by rw [← this]
        _ = _ := by noncomm_ring
    rw [key]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg, Valuation.map_mul, hvV, mul_one]; exact hC
    · rw [Valuation.map_mul, Valuation.map_mul, hvU, hvV, one_mul, mul_one]; exact hx

