import OMAStatements.S_mo_237035
open OMA.S_mo_237035
namespace OMAAux_S_mo_237035

theorem main_aux :
    ∀ a : AddSubgroup ℚ, a ≠ ⊥ →
      let center := Subring.center (AddMonoid.End a)
      IsDomain center ∧ IsPrincipalIdealRing center  := by
  intro a ha center
  obtain ⟨x0, hx0, hx0ne⟩ := a.bot_or_exists_ne_zero.resolve_left ha
  let e : a := ⟨x0, hx0⟩
  have act : ∀ (f : AddMonoid.End a) (y : a), ((f y : a) : ℚ) = ((f e : a) : ℚ) / x0 * (y : ℚ) := by
    intro f y
    have rel : ((y : ℚ) / x0).den • y = ((y : ℚ) / x0).num • e := by
      apply Subtype.ext
      push_cast
      rw [nsmul_eq_mul, zsmul_eq_mul]
      show (((y : ℚ) / x0).den : ℚ) * (y : ℚ) = (((y : ℚ) / x0).num : ℚ) * x0
      have h := Rat.mul_den_eq_num ((y : ℚ) / x0)
      rw [← h]
      field_simp
    have h2 := congrArg (fun z => ((f z : a) : ℚ)) rel
    simp only [map_nsmul, map_zsmul, AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul, nsmul_eq_mul,
      zsmul_eq_mul] at h2
    have h := Rat.mul_den_eq_num ((y : ℚ) / x0)
    rw [← h] at h2
    have d0 : ((((y : ℚ) / x0).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_ne_zero _)
    apply mul_left_cancel₀ d0
    rw [h2]
    ring
  let ψ : AddMonoid.End a →+* ℚ :=
    { toFun := fun f => ((f e : a) : ℚ) / x0
      map_one' := by
        show x0 / x0 = 1
        exact div_self hx0ne
      map_mul' := by
        intro f g
        show ((f (g e) : a) : ℚ) / x0 = ((f e : a) : ℚ) / x0 * (((g e : a) : ℚ) / x0)
        rw [act f (g e)]
        ring
      map_zero' := by
        show (0:ℚ) / x0 = 0
        exact zero_div _
      map_add' := by
        intro f g
        show (((f e : a) : ℚ) + ((g e : a) : ℚ)) / x0 = _
        rw [add_div] }
  have inj : Function.Injective ψ := by
    intro f g h
    refine DFunLike.ext _ _ (fun y => Subtype.ext ?_)
    rw [act f y, act g y]
    show ψ f * (y : ℚ) = ψ g * (y : ℚ)
    rw [h]
  have comm : ∀ f g : AddMonoid.End a, f * g = g * f := by
    intro f g
    apply inj
    rw [map_mul, map_mul, mul_comm]
  have mem : ∀ f : AddMonoid.End a, f ∈ center := fun f => Subring.mem_center_iff.mpr (fun g => comm g f)
  let φ : center →+* ℚ := ψ.comp center.subtype
  have φinj : Function.Injective φ := fun s t h => Subtype.ext (inj h)
  have dom : IsDomain center := Function.Injective.isDomain φ φinj
  refine ⟨dom, ⟨fun I => ?_⟩⟩
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (I.comap (Int.castRingHom center))).principal
  have dI : (d : center) ∈ I := by
    have : d ∈ I.comap (Int.castRingHom center) := by
      rw [hd]
      exact Submodule.mem_span_singleton_self d
    exact this
  refine ⟨⟨(d : center), le_antisymm (fun c hc => ?_) ?_⟩⟩
  · have cop := Rat.isCoprime_num_den (φ c)
    obtain ⟨u, v, huv⟩ := cop
    let f : center := (u : center) * c + (v : center)
    have q0 : ((φ c).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_ne_zero _)
    have pq : φ c * ((φ c).den : ℚ) = ((φ c).num : ℚ) := Rat.mul_den_eq_num _
    have huvq : (u : ℚ) * ((φ c).num : ℚ) + (v : ℚ) * ((φ c).den : ℚ) = 1 := by exact_mod_cast huv
    have hf : φ f * ((φ c).den : ℚ) = 1 := by
      have : φ f = (u : ℚ) * φ c + (v : ℚ) := by simp [f]
      rw [this]
      linear_combination huvq + (u : ℚ) * pq
    have pc : (((φ c).num : ℤ) : center) = c * ((φ c).den : center) := by
      apply φinj
      rw [map_mul, map_intCast, map_natCast]
      exact pq.symm
    have pI : (φ c).num ∈ I.comap (Int.castRingHom center) := by
      show (((φ c).num : ℤ) : center) ∈ I
      rw [pc]
      exact I.mul_mem_right _ hc
    rw [hd] at pI
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp pI
    have : c = (d : center) * ((k : center) * f) := by
      apply φinj
      rw [map_mul, map_mul, map_intCast, map_intCast]
      apply mul_right_cancel₀ q0
      rw [pq, ← hk]
      simp only [smul_eq_mul, Int.cast_mul]
      linear_combination (-(k : ℚ) * (d : ℚ)) * hf
    show c ∈ Ideal.span {(d : center)}
    exact Ideal.mem_span_singleton.mpr ⟨_, this⟩
  · show Ideal.span {(d : center)} ≤ I
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact dI
end OMAAux_S_mo_237035

theorem OMA.solution : type_of% @OMA.S_mo_237035.main := by exact @OMAAux_S_mo_237035.main_aux
