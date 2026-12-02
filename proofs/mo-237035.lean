import OMAStatements.S_mo_237035
import Mathlib

theorem OMA.scal237035 (a : AddSubgroup ℚ) (x0 : a) (hx0 : (x0 : ℚ) ≠ 0)
    (f : AddMonoid.End a) (z : a) :
    ((f z : a) : ℚ) * (x0 : ℚ) = ((f x0 : a) : ℚ) * (z : ℚ) := by
  have hz := Rat.mul_den_eq_num (z : ℚ)
  have hx := Rat.mul_den_eq_num (x0 : ℚ)
  have hrel' : ((((z : ℚ).den : ℤ) * (x0 : ℚ).num : ℤ) : ℚ) * (z : ℚ)
      = (((z : ℚ).num * ((x0 : ℚ).den : ℤ) : ℤ) : ℚ) * (x0 : ℚ) := by
    push_cast
    linear_combination (((x0 : ℚ).num : ℚ)) * hz - (((z : ℚ).num : ℚ)) * hx
  have hrel : (((z : ℚ).den : ℤ) * (x0 : ℚ).num) • z
      = ((z : ℚ).num * ((x0 : ℚ).den : ℤ)) • x0 := by
    apply Subtype.ext
    rw [AddSubgroup.coe_zsmul, AddSubgroup.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    exact hrel'
  have h2 := congrArg f hrel
  rw [map_zsmul, map_zsmul] at h2
  have h3 := congrArg (fun w : a => (w : ℚ)) h2
  simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul] at h3
  have hn : ((((z : ℚ).den : ℤ) * (x0 : ℚ).num : ℤ) : ℚ) ≠ 0 := by
    have h4 : (x0 : ℚ).num ≠ 0 := Rat.num_ne_zero.2 hx0
    have h5 : (z : ℚ).den ≠ 0 := (z : ℚ).den_nz
    push_cast
    exact mul_ne_zero (by exact_mod_cast h5) (by exact_mod_cast h4)
  apply mul_left_cancel₀ hn
  linear_combination ((x0 : ℚ)) * h3 - (((f x0 : a) : ℚ)) * hrel'

theorem OMA.emb237035 (a : AddSubgroup ℚ) (ha : a ≠ ⊥) :
    ∃ φ : AddMonoid.End a →+* ℚ, Function.Injective φ := by
  obtain ⟨x0, hx0n⟩ := (AddSubgroup.ne_bot_iff_exists_ne_zero).1 ha
  have hx0 : (x0 : ℚ) ≠ 0 := fun h => hx0n (Subtype.ext h)
  refine ⟨{ toFun := fun f => ((f x0 : a) : ℚ) / (x0 : ℚ), map_one' := ?_, map_mul' := ?_,
            map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · show ((x0 : a) : ℚ) / (x0 : ℚ) = 1
    exact div_self hx0
  · intro f g
    show ((f (g x0) : a) : ℚ) / (x0 : ℚ) = ((f x0 : a) : ℚ) / (x0 : ℚ) * (((g x0 : a) : ℚ) / (x0 : ℚ))
    have h := OMA.scal237035 a x0 hx0 f (g x0)
    rw [div_mul_div_comm, div_eq_div_iff hx0 (mul_ne_zero hx0 hx0)]
    linear_combination ((x0 : ℚ)) * h
  · show (((0 : a) : ℚ)) / (x0 : ℚ) = 0
    simp
  · intro f g
    show ((f x0 + g x0 : a) : ℚ) / (x0 : ℚ) = ((f x0 : a) : ℚ) / (x0 : ℚ) + ((g x0 : a) : ℚ) / (x0 : ℚ)
    rw [AddSubgroup.coe_add, add_div]
  · intro f g h
    have h' : ((f x0 : a) : ℚ) / (x0 : ℚ) = ((g x0 : a) : ℚ) / (x0 : ℚ) := h
    have h0 : ((f x0 : a) : ℚ) = ((g x0 : a) : ℚ) := by
      field_simp at h'
      exact h'
    have hall : ∀ z : a, f z = g z := by
      intro z
      apply Subtype.ext
      have hf := OMA.scal237035 a x0 hx0 f z
      have hg := OMA.scal237035 a x0 hx0 g z
      apply mul_right_cancel₀ hx0
      rw [h0] at hf
      exact hf.trans hg.symm
    exact AddMonoidHom.ext hall

theorem OMA.pir237035 (C : Type) [CommRing C] (φ : C →+* ℚ) (hφ : Function.Injective φ) :
    IsPrincipalIdealRing C := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]
    exact bot_isPrincipal
  have key : ∀ f ∈ I, (((φ f).num : ℤ) : C) ∈ I := by
    intro f hf
    have e : (((φ f).num : ℤ) : C) = (((φ f).den : ℕ) : C) * f := by
      apply hφ
      rw [map_mul, map_intCast, map_natCast, mul_comm]
      exact (Rat.mul_den_eq_num _).symm
    rw [e]
    exact I.mul_mem_left _ hf
  have hex : ∃ n : ℕ, 0 < n ∧ (n : C) ∈ I := by
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hq : φ f ≠ 0 := fun h => hf0 (hφ (by rw [h, map_zero]))
    have hnum : (φ f).num ≠ 0 := Rat.num_ne_zero.2 hq
    refine ⟨(φ f).num.natAbs, Int.natAbs_pos.2 hnum, ?_⟩
    have h1 := key f hf
    have h2 : ((((φ f).num.natAbs : ℕ) : ℤ) : C) ∈ I := by
      rcases Int.natAbs_eq (φ f).num with h | h
      · rw [← h]
        exact h1
      · have h3 : (((φ f).num.natAbs : ℕ) : ℤ) = -(φ f).num := by omega
        rw [h3, Int.cast_neg]
        exact I.neg_mem h1
    rwa [Int.cast_natCast] at h2
  obtain ⟨hd0, hdI⟩ := Nat.find_spec hex
  refine ⟨⟨((Nat.find hex : ℕ) : C), ?_⟩⟩
  show I = Ideal.span {((Nat.find hex : ℕ) : C)}
  apply le_antisymm
  · intro f hf
    have ha := key f hf
    have hdvd : ((Nat.find hex : ℕ) : ℤ) ∣ (φ f).num := by
      have hdpos : (0 : ℤ) < (Nat.find hex : ℕ) := by exact_mod_cast hd0
      have hr0 : 0 ≤ (φ f).num % ((Nat.find hex : ℕ) : ℤ) := Int.emod_nonneg _ hdpos.ne'
      have hrlt : (φ f).num % ((Nat.find hex : ℕ) : ℤ) < (Nat.find hex : ℕ) :=
        Int.emod_lt_of_pos _ hdpos
      have hrI : ((((φ f).num % ((Nat.find hex : ℕ) : ℤ)).toNat : ℕ) : C) ∈ I := by
        have e1 : ((((φ f).num % ((Nat.find hex : ℕ) : ℤ)).toNat : ℕ) : ℤ)
            = (φ f).num - ((Nat.find hex : ℕ) : ℤ) * ((φ f).num / ((Nat.find hex : ℕ) : ℤ)) := by
          rw [Int.toNat_of_nonneg hr0]
          have := Int.emod_add_mul_ediv (φ f).num ((Nat.find hex : ℕ) : ℤ)
          linarith
        have e2 := congrArg (fun t : ℤ => (t : C)) e1
        simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul] at e2
        rw [e2]
        exact I.sub_mem ha (I.mul_mem_right _ hdI)
      by_contra hnd
      have hne : (φ f).num % ((Nat.find hex : ℕ) : ℤ) ≠ 0 :=
        fun h => hnd (Int.dvd_of_emod_eq_zero h)
      have hrpos : 0 < ((φ f).num % ((Nat.find hex : ℕ) : ℤ)).toNat := by omega
      have hmin := Nat.find_min' hex ⟨hrpos, hrI⟩
      omega
    obtain ⟨c, hc⟩ := hdvd
    have hcop : IsCoprime (φ f).num ((φ f).den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have := (φ f).reduced
      simpa [Int.gcd] using this
    obtain ⟨u, v, huv⟩ := hcop
    rw [Ideal.mem_span_singleton']
    refine ⟨(c : C) * ((u : C) * f + (v : C)), ?_⟩
    apply hφ
    simp only [map_mul, map_add, map_intCast, map_natCast]
    have hq : (φ f) * ((φ f).den : ℚ) = (φ f).num := Rat.mul_den_eq_num _
    have hden : ((φ f).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (φ f).den_nz
    have hc' : ((φ f).num : ℚ) = ((Nat.find hex : ℕ) : ℚ) * (c : ℚ) := by exact_mod_cast hc
    have huv' : (u : ℚ) * (φ f).num + v * (φ f).den = 1 := by exact_mod_cast huv
    apply mul_right_cancel₀ hden
    linear_combination ((c : ℚ) * ((Nat.find hex : ℕ) : ℚ) * u - 1) * hq
      + ((c : ℚ) * ((Nat.find hex : ℕ) : ℚ)) * huv' - hc'
  · rw [Ideal.span_singleton_le_iff_mem]
    exact hdI

theorem OMA.solution : type_of% @OMA.S_mo_237035.main := by
  intro a ha
  obtain ⟨φ0, hφ0⟩ := OMA.emb237035 a ha
  have hφ : Function.Injective (φ0.comp (Subring.center (AddMonoid.End a)).subtype) :=
    hφ0.comp Subtype.coe_injective
  exact ⟨hφ.isDomain _, OMA.pir237035 _ _ hφ⟩
