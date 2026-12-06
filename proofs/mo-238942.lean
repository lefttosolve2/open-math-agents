import OMAStatements.S_mo_238942

namespace OMA.S_mo_238942

private abbrev A := ZMod 3 × ZMod 3
private abbrev V := Multiplicative A
private abbrev L := MulAut V
private abbrev G := SemidirectProduct V L (MonoidHom.id L)

private def upperAdd : A ≃+ A where
  toFun x := (x.1 + x.2, x.2)
  invFun x := (x.1 - x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    apply Prod.ext
    all_goals simp only [Prod.fst_add, Prod.snd_add]; try ring

private def lowerAdd : A ≃+ A where
  toFun x := (x.1, x.2 - x.1)
  invFun x := (x.1, x.2 + x.1)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    apply Prod.ext
    all_goals simp only [Prod.fst_add, Prod.snd_add]; try ring

private def upper : L := AddEquiv.toMultiplicative upperAdd
private def lower : L := AddEquiv.toMultiplicative lowerAdd

private theorem orbit_certificate (v : A) (hv : v ≠ 0) :
    ∃ a b c : Fin 3, (lower ^ (a : ℕ) * upper ^ (b : ℕ) * lower ^ (c : ℕ))
      (Multiplicative.ofAdd v) = Multiplicative.ofAdd (1, 0) := by
  revert v
  decide

private theorem upper_cube : upper ^ 3 = 1 := by
  apply MulEquiv.ext
  intro x
  revert x
  decide

private theorem lower_cube : lower ^ 3 = 1 := by
  apply MulEquiv.ext
  intro x
  revert x
  decide

private def involution : L := (upper * lower * upper) ^ 2

private theorem involution_sq : involution ^ 2 = 1 := by
  apply MulEquiv.ext
  intro x
  revert x
  decide

private theorem involution_ne : involution ≠ 1 := by
  intro h
  have he := DFunLike.congr_fun h (Multiplicative.ofAdd ((1, 0) : A))
  exact (by decide : involution (Multiplicative.ofAdd ((1, 0) : A)) ≠
    (1 : L) (Multiplicative.ofAdd ((1, 0) : A))) he

private theorem order_two {T : Type} [Group T] {x : T} (hx : x ≠ 1)
    (hpow : x ^ 2 = 1) : orderOf x = 2 := by
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · exact (hx (orderOf_eq_one_iff.mp h)).elim
  · exact h

private theorem odd_generator_mem {T : Type} [Group T] {K : Subgroup T}
    [K.Normal] (hP : IsPGroup 2 (T ⧸ K)) {x : T} (hx : x ^ 3 = 1) : x ∈ K := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let y := (QuotientGroup.mk' K) x
  have hy : y ^ 3 = 1 := by rw [← map_pow, hx, map_one]
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP y
  have h := orderOf_dvd_of_pow_eq_one hy
  rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ h with h1 | h3
  · exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp h1)
  · have hdiv : 3 ∣ 2 ^ k := by rw [← hk, h3]
    have hdiv' : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hdiv
    omega

private theorem no_normal_two_complement {T : Type} [Group T]
    (u l : T) (hu : u ^ 3 = 1) (hl : l ^ 3 = 1)
    (hz : (u * l * u) ^ 2 ≠ 1) (hz2 : ((u * l * u) ^ 2) ^ 2 = 1) :
    ¬ HasNormalTwoComplement T := by
  rintro ⟨K, hK, hodd, hP⟩
  let := hK
  have hU := odd_generator_mem hP hu
  have hL := odd_generator_mem hP hl
  have hmem := K.pow_mem (K.mul_mem (K.mul_mem hU hL) hU) 2
  let w : K := ⟨(u * l * u) ^ 2, hmem⟩
  have hw : w ≠ 1 := by
    intro h
    exact hz (congrArg Subtype.val h)
  have hw2 : w ^ 2 = 1 := Subtype.ext hz2
  apply hodd
  exact order_two hw hw2 ▸ orderOf_dvd_natCard w

private abbrev inclusion : V →* G := SemidirectProduct.inl
private abbrev liftAut : L →* G := SemidirectProduct.inr
private abbrev projection : G →* L := SemidirectProduct.rightHom
private abbrev H : Subgroup G := projection.ker

private theorem inclusion_mem (v : V) : inclusion v ∈ H := rfl

private theorem eq_inclusion_of_mem (x : G) (hx : x ∈ H) : inclusion x.left = x := by
  change x.right = 1 at hx
  simpa only [hx, map_one, mul_one] using SemidirectProduct.inl_left_mul_inr_right x

private theorem H_eq_range : H = inclusion.range := by
  ext x
  exact ⟨fun hx => ⟨x.left, eq_inclusion_of_mem x hx⟩, fun ⟨v, hv⟩ => hv ▸ inclusion_mem v⟩

private theorem centralizer_eq :
    Subgroup.centralizer (H : Set G) = H := by
  ext x
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    change x.right = 1
    apply MulEquiv.ext
    intro v
    have he := congrArg SemidirectProduct.left (h (inclusion v) (inclusion_mem v))
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left] at he
    change v * (1 : L) x.left = x.left * x.right v at he
    rw [MulAut.one_apply, mul_comm v x.left] at he
    exact (mul_left_cancel he).symm
  · intro hx y hy
    rw [← eq_inclusion_of_mem x hx, ← eq_inclusion_of_mem y hy, ← map_mul, ← map_mul,
      mul_comm x.left y.left]

private theorem aut_transitive (v w : V) (hv : v ≠ 1) (hw : w ≠ 1) :
    ∃ a : L, a v = w := by
  obtain ⟨a, b, c, h₁⟩ := orbit_certificate v.toAdd hv
  obtain ⟨d, e, f, h₂⟩ := orbit_certificate w.toAdd hw
  let A : L := lower ^ (a : ℕ) * upper ^ (b : ℕ) * lower ^ (c : ℕ)
  let B : L := lower ^ (d : ℕ) * upper ^ (e : ℕ) * lower ^ (f : ℕ)
  refine ⟨B⁻¹ * A, ?_⟩
  change B.symm (A v) = w
  rw [show A v = B w from h₁.trans h₂.symm, MulEquiv.symm_apply_apply]

private theorem chief (K : Subgroup G) (hK : K.Normal) (hle : K ≤ H) :
    K = ⊥ ∨ K = H := by
  classical
  by_cases hb : K = ⊥
  · exact Or.inl hb
  right
  obtain ⟨x, hx, hx1⟩ : ∃ x ∈ K, x ≠ 1 := by
    by_contra! hz
    exact hb (le_bot_iff.mp (fun a ha => Subgroup.mem_bot.mpr (hz a ha)))
  apply le_antisymm hle
  intro y hy
  by_cases hy1 : y = 1
  · simp [hy1]
  have hxl : x.left ≠ 1 := by
    intro h
    exact hx1 (by simpa [h] using (eq_inclusion_of_mem x (hle hx)).symm)
  have hyl : y.left ≠ 1 := by
    intro h
    exact hy1 (by simpa [h] using (eq_inclusion_of_mem y hy).symm)
  obtain ⟨a, ha⟩ := aut_transitive x.left y.left hxl hyl
  have hconj := hK.conj_mem x hx (liftAut a)
  have he := SemidirectProduct.inl_aut (φ := MonoidHom.id L) a x.left
  change inclusion (a x.left) = liftAut a * inclusion x.left * liftAut a⁻¹ at he
  rw [ha, eq_inclusion_of_mem y hy, eq_inclusion_of_mem x (hle hx), map_inv] at he
  exact he ▸ hconj

private theorem H_card : Nat.card H = 9 := by
  rw [H_eq_range, ← Nat.card_congr (MulEquiv.ofBijective inclusion.rangeRestrict
    ⟨fun _ _ eq => SemidirectProduct.inl_injective (congrArg Subtype.val eq),
      inclusion.rangeRestrict_surjective⟩).toEquiv]
  change Nat.card A = 9
  norm_num [A, Nat.card_eq_fintype_card]

private theorem H_ne : H ≠ ⊥ := by
  intro h
  have hmem := inclusion_mem (Multiplicative.ofAdd ((1, 0) : A))
  have he : inclusion (Multiplicative.ofAdd ((1, 0) : A)) = 1 := Subgroup.mem_bot.mp (h ▸ hmem)
  have hv : Multiplicative.ofAdd ((1, 0) : A) = (1 : V) :=
    SemidirectProduct.inl_injective (by simpa using he)
  exact (by decide : Multiplicative.ofAdd ((1, 0) : A) ≠ (1 : V)) hv

private theorem solve : type_of% @main := by
  let _ : Finite L := Finite.of_injective (fun x : L => (x : V → V)) DFunLike.coe_injective
  let _ : Finite G :=
    Finite.of_injective (fun x : G => (x.left, x.right))
      (by intro a b he; cases a; cases b; cases he; rfl)
  have hC : (Subgroup.centralizer (H : Set G)).Normal := centralizer_eq.symm ▸ inferInstanceAs H.Normal
  let := hC
  let C := Subgroup.centralizer (H : Set G)
  let j : L →* (G ⧸ C) := (QuotientGroup.mk' C).comp liftAut
  have hj : Function.Injective j := (MonoidHom.ker_eq_bot_iff j).mp (le_bot_iff.mp (by
    intro a ha
    apply Subgroup.mem_bot.mpr
    have h1 : (QuotientGroup.mk' C) (liftAut a) = 1 := ha
    have haC : liftAut a ∈ C := (QuotientGroup.eq_one_iff _).mp h1
    have haH : liftAut a ∈ H := centralizer_eq ▸ haC
    exact haH))
  have hG2 : 2 ∣ Nat.card G := by
    have hne : liftAut involution ≠ 1 := by
      intro he
      exact involution_ne (SemidirectProduct.inr_injective (by simpa using he))
    have hsq : liftAut involution ^ 2 = 1 := by rw [← map_pow, involution_sq, map_one]
    exact order_two hne hsq ▸ orderOf_dvd_natCard (liftAut involution)
  refine ⟨G, inferInstance, inferInstance, hG2, H, inferInstance, ?_, H_ne, chief, 3,
    by decide, ?_, hC, ?_⟩
  · rw [H_card]
    decide
  · rw [H_card]
    decide
  · have hu : (j upper) ^ 3 = 1 := by rw [← map_pow, upper_cube, map_one]
    have hl : (j lower) ^ 3 = 1 := by rw [← map_pow, lower_cube, map_one]
    have hz : j involution ≠ 1 := by
      intro he
      exact involution_ne (hj (by simpa using he))
    have hz2 : (j involution) ^ 2 = 1 := by rw [← map_pow, involution_sq, map_one]
    apply no_normal_two_complement (j upper) (j lower) hu hl
    · simpa only [involution, map_mul, map_pow] using hz
    · simpa only [involution, map_mul, map_pow] using hz2

end OMA.S_mo_238942

theorem OMA.solution : type_of% @OMA.S_mo_238942.main := OMA.S_mo_238942.solve
