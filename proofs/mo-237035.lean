import OMAStatements.S_mo_237035

namespace OMA.X_mo_237035

theorem pid_of_inj {S : Type*} [CommRing S] (ψ : S →+* ℚ) (hψ : Function.Injective ψ) :
    IsPrincipalIdealRing S := by
  constructor
  intro I
  let J : Ideal ℤ := Ideal.comap (Int.castRingHom S) I
  let g : ℤ := Submodule.IsPrincipal.generator J
  have hJ : ∀ n : ℤ, (n : S) ∈ I ↔ g ∣ n := by
    intro n
    rw [← Submodule.IsPrincipal.mem_iff_generator_dvd J]
    simp [J]
  refine ⟨⟨(g : S), ?_⟩⟩
  ext s
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hs
    set q := ψ s with hq
    have hden : ((q.den : ℤ) : S) * s = (q.num : S) := by
      apply hψ
      simp only [map_mul, map_intCast, ← hq]
      rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num q
    have hnum : g ∣ q.num := by
      rw [← hJ, ← hden]; exact I.mul_mem_left _ hs
    obtain ⟨c, hc⟩ := hnum
    -- Bezout: u * num + v * den = 1
    have hcop : IsCoprime q.num (q.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast q.reduced
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨(c : S) * ((u : S) * s + (v : S)), ?_⟩
    apply hψ
    simp only [smul_eq_mul, map_mul, map_add, map_intCast, ← hq]
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have h1 : (u : ℚ) * q.num + v * q.den = 1 := by exact_mod_cast huv
    have h2 : (q.num : ℚ) = g * c := by exact_mod_cast hc
    have h3 : q = q.num / q.den := (Rat.num_div_den q).symm
    rw [h3]
    field_simp
    linear_combination ((c : ℚ) * g) * h1 - h2
  · rintro ⟨r, rfl⟩
    exact I.mul_mem_left r ((hJ g).mpr dvd_rfl)

theorem key (a : AddSubgroup ℚ) (x0 : a) (hx0 : (x0 : ℚ) ≠ 0) (φ : AddMonoid.End a) (x : a) :
    ((φ x : a) : ℚ) * x0 = ((φ x0 : a) : ℚ) * x := by
  set q : ℚ := (x : ℚ) / x0 with hq
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hrel : (x : ℚ) * q.den = q.num * x0 := by
    have h1 := Rat.mul_den_eq_num q
    have h2 : (x : ℚ) = q * x0 := by rw [hq]; field_simp
    rw [h2]; linear_combination (x0 : ℚ) * h1
  have hrelA : (q.den : ℤ) • x = q.num • x0 := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul]
    push_cast
    linarith [hrel]
  have himg := congrArg (fun z : a => (z : ℚ)) (congrArg φ hrelA)
  simp only [map_zsmul, AddSubgroup.coe_zsmul, zsmul_eq_mul] at himg
  push_cast at himg
  have : (q.den : ℚ) * (((φ x : a) : ℚ) * x0 - ((φ x0 : a) : ℚ) * x) = 0 := by
    linear_combination (x0 : ℚ) * himg - ((φ x0 : a) : ℚ) * hrel
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hd
  · linarith

noncomputable def psi (a : AddSubgroup ℚ) (x0 : a) (hx0 : (x0 : ℚ) ≠ 0) :
    Subring.center (AddMonoid.End a) →+* ℚ where
  toFun c := (((c : AddMonoid.End a) x0 : a) : ℚ) / x0
  map_one' := by simp [hx0]
  map_mul' c d := by
    have hm : (((c * d : Subring.center (AddMonoid.End a)) : AddMonoid.End a) x0) =
      (c : AddMonoid.End a) ((d : AddMonoid.End a) x0) := rfl
    rw [hm]
    have := key a x0 hx0 (c : AddMonoid.End a) ((d : AddMonoid.End a) x0)
    field_simp
    linear_combination this
  map_zero' := by simp
  map_add' c d := by
    have hm : (((c + d : Subring.center (AddMonoid.End a)) : AddMonoid.End a) x0) =
      (c : AddMonoid.End a) x0 + (d : AddMonoid.End a) x0 := rfl
    rw [hm, AddSubgroup.coe_add]
    ring

theorem psi_inj (a : AddSubgroup ℚ) (x0 : a) (hx0 : (x0 : ℚ) ≠ 0) :
    Function.Injective (psi a x0 hx0) := by
  intro c d h
  simp only [psi, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at h
  have h0 : (((c : AddMonoid.End a) x0 : a) : ℚ) = (((d : AddMonoid.End a) x0 : a) : ℚ) := by
    field_simp at h; exact h
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  have h1 := key a x0 hx0 (c : AddMonoid.End a) x
  have h2 := key a x0 hx0 (d : AddMonoid.End a) x
  rw [h0, ← h2] at h1
  exact mul_right_cancel₀ hx0 h1

end OMA.X_mo_237035

theorem OMA.solution : type_of% @OMA.S_mo_237035.main := by
  intro a ha
  obtain ⟨x0, hx0⟩ : ∃ x0 : a, (x0 : ℚ) ≠ 0 := by
    obtain ⟨y, hy0⟩ := (AddSubgroup.ne_bot_iff_exists_ne_zero).mp ha
    exact ⟨y, by simpa using hy0⟩
  exact ⟨(OMA.X_mo_237035.psi_inj a x0 hx0).isDomain _,
    OMA.X_mo_237035.pid_of_inj _ (OMA.X_mo_237035.psi_inj a x0 hx0)⟩
