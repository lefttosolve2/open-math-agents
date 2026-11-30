import OMAStatements.S_mo_314539
import Mathlib

namespace OMA.P314539

open OMA.S_mo_314539

abbrev V (r : ℕ) := Multiplicative (Fin r → ZMod 3)

def phi (r : ℕ) : ℤˣ →* MulAut (V r) where
  toFun u := if u = 1 then 1 else MulEquiv.inv (V r)
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp
    · simp
    · have h : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [h, if_false, mul_neg, mul_one, neg_neg, if_true]
      ext x
      simp

abbrev Model (r : ℕ) := SemidirectProduct (V r) ℤˣ (phi r)

instance (r : ℕ) : Fintype (Model r) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

lemma card_model (r : ℕ) : Fintype.card (Model r) = 3 ^ r * 2 := by
  rw [Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod]
  simp [V, Fintype.card_units_int]

lemma coprime_succ (m : ℕ) : Nat.Coprime m (m + 1) := by
  simpa [add_comm] using (Nat.coprime_add_self_right (m := m) (n := 1)).2 (Nat.coprime_one_right m)

lemma odd_conj {G : Type} [Group G] (q u : G) (hq : Odd (orderOf q)) (hu : Odd (orderOf u))
    (h : q⁻¹ * u * q = u⁻¹) : u = 1 := by
  have h2 : Commute (q ^ 2) u := by
    have h' : q * u⁻¹ * q⁻¹ = u := by rw [← h]; group
    show q ^ 2 * u = u * q ^ 2
    have : q * u * q⁻¹ = u⁻¹ := by
      have := congrArg (fun x => q * x⁻¹ * q⁻¹) h
      simp only [inv_inv] at this
      rw [← this]; group
    calc q ^ 2 * u = q * (q * u * q⁻¹) * q⁻¹ * q ^ 2 := by simp only [pow_two]; group
      _ = u * q ^ 2 := by rw [this, h']
  obtain ⟨m, hm⟩ := hq
  have hqq : (q ^ 2) ^ (m + 1) = q := by
    rw [← pow_mul, show 2 * (m + 1) = orderOf q + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
  have hc : Commute q u := hqq ▸ h2.pow_left (m + 1)
  have : u = u⁻¹ := by rw [← h, mul_assoc, ← hc.eq]; group
  have hu2 : orderOf u ∣ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_two]; nth_rewrite 2 [this]; exact mul_inv_cancel u
  rcases (Nat.dvd_prime Nat.prime_two).1 hu2 with h1 | h1
  · exact orderOf_eq_one_iff.1 h1
  · rw [h1] at hu; exact absurd hu (by decide)

lemma rational_model (r : ℕ) : IsRational (Model r) := by
  intro g k hk
  have hg := (SemidirectProduct.inl_left_mul_inr_right g).symm
  rcases Int.units_eq_one_or g.right with h | h
  · rw [h, map_one, mul_one] at hg
    by_cases hn : g.left = 1
    · rw [hg, hn, map_one, one_pow]
    have h3 : g ^ 3 = 1 := by
      rw [hg, ← map_pow]
      have : g.left ^ 3 = 1 := by
        apply Multiplicative.toAdd.injective
        ext i
        simp only [toAdd_pow, toAdd_one, Pi.smul_apply, Pi.zero_apply]
        generalize (Multiplicative.toAdd g.left) i = z
        revert z; decide
      rw [this, map_one]
    have hne : g ≠ 1 := by
      intro h1; apply hn; rw [h1]; rfl
    have ho : orderOf g = 3 := orderOf_eq_prime h3 hne
    rw [ho] at hk
    rw [← pow_mod_orderOf, ho]
    have : k % 3 = 1 ∨ k % 3 = 2 := by
      have := Nat.mod_lt k (show 3 > 0 by norm_num)
      have h0 : k % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ k := Nat.dvd_of_mod_eq_zero h0
        have := Nat.Coprime.coprime_dvd_left this hk
        norm_num at this
      omega
    rcases this with h1 | h1
    · rw [h1, pow_one]
    · rw [h1]
      rw [isConj_iff]
      refine ⟨SemidirectProduct.inr (-1), ?_⟩
      have hg2 : g ^ 2 = g⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, h3]
      rw [hg2, hg, ← map_inv, ← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut]
      congr 1
      simp [phi]
  · have hm1 : (-1 : ℤˣ) ≠ 1 := by decide
    have hne : g ≠ 1 := by
      intro h1
      have : g.right = 1 := by rw [h1]; rfl
      rw [this] at h; exact hm1 h.symm
    have h2 : g ^ 2 = 1 := by
      rw [pow_two]
      ext
      · simp [h, phi, hm1]
      · simp [h]
    have ho : orderOf g = 2 := orderOf_eq_prime h2 hne
    rw [ho, Nat.coprime_comm, Nat.coprime_two_left] at hk
    rw [← pow_mod_orderOf, ho, Nat.odd_iff.1 hk, pow_one]

lemma iso_model (r : ℕ) (G : Type) [Group G] [Fintype G] (hcard : Fintype.card G = 3 ^ r * 2)
    (hr : IsRational G) : Nonempty (Model r ≃* G) := by
  classical
  haveI h3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime 3 (n := r) (G := G)
    (by rw [Nat.card_eq_fintype_card, hcard]; exact Dvd.intro 2 rfl)
  have hidx : P.index = 2 := by
    have := P.index_mul_card
    rw [hP, Nat.card_eq_fintype_card, hcard, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hmem : ∀ a b : G, a * b ∈ P ↔ (a ∈ P ↔ b ∈ P) := fun a b =>
    Subgroup.mul_mem_iff_of_index_two hidx
  have hodd : ∀ p ∈ P, Odd (orderOf p) := by
    intro p hp
    have h1 : orderOf p ∣ 3 ^ r := hP ▸ Subgroup.orderOf_dvd_natCard P hp
    obtain ⟨j, -, hj'⟩ := (Nat.dvd_prime_pow (by norm_num)).1 h1
    rw [hj']; exact Odd.pow (by decide)
  have hsq : ∀ x, x ∉ P → x * x = 1 := by
    intro x hx
    have huP : x * x ∈ P := (hmem x x).2 Iff.rfl
    set u := x * x with hu
    have hpos := orderOf_pos u
    have hk := hr u (orderOf u - 1) (by
      have := coprime_succ (orderOf u - 1)
      rwa [Nat.sub_add_cancel hpos] at this)
    obtain ⟨c, hc⟩ := isConj_iff.1 hk
    have huinv : u ^ (orderOf u - 1) = u⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [pow_sub_one_mul hpos.ne', pow_orderOf_eq_one]
    rw [huinv] at hc
    have hc' : c⁻¹ * u * c = u⁻¹ := by
      calc c⁻¹ * u * c = c⁻¹ * (c * u⁻¹ * c⁻¹) * c := by rw [hc]
        _ = u⁻¹ := by group
    by_cases hcP : c ∈ P
    · exact odd_conj c u (hodd c hcP) (hodd u huP) hc'
    · have hq : x⁻¹ * c ∈ P := (hmem _ _).2 (by simp [hx, hcP])
      apply odd_conj (x⁻¹ * c) u (hodd _ hq) (hodd u huP)
      rw [← hc', hu]; group
  have ht : ∃ t, t ∉ P := by
    by_contra hne
    push_neg at hne
    have : P = ⊤ := eq_top_iff.2 (fun x _ => hne x)
    rw [this, Subgroup.index_top] at hidx
    exact absurd hidx (by decide)
  obtain ⟨t, htP⟩ := ht
  have ht2 : t * t = 1 := hsq t htP
  have htinv : t⁻¹ = t := (eq_inv_of_mul_eq_one_left ht2).symm
  have htp : ∀ p ∈ P, t * p * t⁻¹ = p⁻¹ := by
    intro p hp
    have h1 : (t * p) * (t * p) = 1 := hsq _ (by rw [hmem]; simp [htP, hp])
    rw [htinv]
    apply eq_inv_of_mul_eq_one_left
    rw [← h1]; group
  have hcomm : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a := by
    intro a ha b hb
    have h1 := htp (a * b) (P.mul_mem ha hb)
    have h2 : t * (a * b) * t⁻¹ = (t * a * t⁻¹) * (t * b * t⁻¹) := by group
    rw [h2, htp a ha, htp b hb, mul_inv_rev] at h1
    have := congrArg (fun x => x⁻¹) h1
    simpa using this.symm
  have hexp : ∀ p ∈ P, p ^ 3 = 1 := by
    intro p hp
    obtain ⟨c, hc⟩ := isConj_iff.1 (hr p 2 (Nat.coprime_two_left.2 (hodd p hp)))
    by_cases hcP : c ∈ P
    · have : c * p ^ 2 * c⁻¹ = p ^ 2 := by
        rw [hcomm c hcP _ (P.pow_mem hp 2)]; group
      rw [this] at hc
      have hp1 : p = 1 := by
        have : p * p = p * 1 := by rw [← pow_two, hc, mul_one]
        exact mul_left_cancel this
      rw [hp1, one_pow]
    · have hq : t⁻¹ * c ∈ P := (hmem _ _).2 (by simp [htP, hcP])
      have hcq : c = t * (t⁻¹ * c) := by group
      have : c * p ^ 2 * c⁻¹ = (p ^ 2)⁻¹ := by
        rw [hcq]
        have := hcomm _ hq _ (P.pow_mem hp 2)
        calc t * (t⁻¹ * c) * p ^ 2 * (t * (t⁻¹ * c))⁻¹
            = t * ((t⁻¹ * c) * p ^ 2) * (t⁻¹ * c)⁻¹ * t⁻¹ := by group
          _ = (p ^ 2)⁻¹ := by
            rw [this, ← htp _ (P.pow_mem hp 2)]; group
      rw [this] at hc
      calc p ^ 3 = p ^ 2 * p := pow_succ p 2
        _ = p ^ 2 * (p ^ 2)⁻¹ := by rw [hc]
        _ = 1 := mul_inv_cancel _
  -- the vector space structure on P
  letI : CommGroup P :=
    { (inferInstance : Group P) with
      mul_comm := fun a b => Subtype.ext (hcomm a a.2 b b.2) }
  letI : Module (ZMod 3) (Additive P) := AddCommGroup.zmodModule (fun x => by
    apply Additive.toMul.injective
    apply Subtype.ext
    simp [hexp _ (Additive.toMul x).2])
  have hfin : Module.finrank (ZMod 3) (Additive P) = Module.finrank (ZMod 3) (Fin r → ZMod 3) := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := Additive P)
    have h2 : Nat.card (Additive P) = 3 ^ r := hP
    rw [h2, Nat.card_zmod] at h1
    rw [Module.finrank_fin_fun]
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 3) h1).symm
  let e := (LinearEquiv.ofFinrankEq _ _ hfin).symm
  let fn : V r →* G :=
    { toFun := fun v => ((Additive.toMul (e (Multiplicative.toAdd v)) : P) : G)
      map_one' := by simp
      map_mul' := fun a b => by simp }
  have hfnP : ∀ v, fn v ∈ P := fun v => (Additive.toMul (e (Multiplicative.toAdd v))).2
  have hfninj : Function.Injective fn := by
    intro a b hab
    have : e (Multiplicative.toAdd a) = e (Multiplicative.toAdd b) := by
      apply Additive.toMul.injective; exact Subtype.ext hab
    exact Multiplicative.toAdd.injective (e.injective this)
  let fh : ℤˣ →* G :=
    { toFun := fun u => if u = 1 then 1 else t
      map_one' := by simp
      map_mul' := fun u v => by
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or v with rfl | rfl
        · simp
        · simp
        · simp
        · have h : (-1 : ℤˣ) ≠ 1 := by decide
          simp [h, ht2] }
  have hm1 : (-1 : ℤˣ) ≠ 1 := by decide
  let F : Model r →* G := SemidirectProduct.lift fn fh (by
    intro u
    refine MonoidHom.ext (fun (v : V r) => ?_)
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [phi, fh]
    · show fn (phi r (-1) v) = fh (-1) * fn v * (fh (-1))⁻¹
      have e1 : phi r (-1) v = (v⁻¹ : V r) := by
        show (if (-1 : ℤˣ) = 1 then 1 else MulEquiv.inv (V r)) v = (v⁻¹ : V r)
        rw [if_neg hm1]; rfl
      have e2 : fh (-1) = t := by
        show (if (-1 : ℤˣ) = 1 then 1 else t) = t
        rw [if_neg hm1]
      rw [e1, e2, htp _ (hfnP v), map_inv fn v])
  have hFinj : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    intro x hx
    rw [← SemidirectProduct.inl_left_mul_inr_right x, map_mul] at hx
    simp only [F, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr] at hx
    rcases Int.units_eq_one_or x.right with h | h
    · have h1 : fh x.right = 1 := by simp [fh, h]
      rw [h1, mul_one] at hx
      have h2 : x.left = 1 := hfninj (by rw [hx, map_one])
      exact SemidirectProduct.ext h2 h
    · have h1 : fh x.right = t := by simp [fh, h, hm1]
      rw [h1] at hx
      exfalso; apply htP
      have : t = (fn x.left)⁻¹ := eq_inv_of_mul_eq_one_right hx
      rw [this]; exact P.inv_mem (hfnP _)
  have hbij : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hFinj, by rw [card_model, hcard]⟩
  exact ⟨MulEquiv.ofBijective F hbij⟩

end OMA.P314539

theorem OMA.solution : type_of% @OMA.S_mo_314539.main := by
  apply Set.infinite_of_injective_forall_mem (f := fun r : ℕ => 3 ^ r * 2)
  · intro a b h
    have h1 : 3 ^ a = 3 ^ b := Nat.eq_of_mul_eq_mul_right (by norm_num) h
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h1
  · intro r
    refine ⟨⟨OMA.P314539.Model r, inferInstance, inferInstance, OMA.P314539.card_model r,
      OMA.P314539.rational_model r⟩, ?_⟩
    intro G H _ _ _ _ hG hH hrG hrH
    obtain ⟨eG⟩ := OMA.P314539.iso_model r G hG hrG
    obtain ⟨eH⟩ := OMA.P314539.iso_model r H hH hrH
    exact ⟨eG.symm.trans eH⟩
