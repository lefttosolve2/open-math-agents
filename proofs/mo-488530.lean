import OMAStatements.S_mo_488530
import Mathlib

namespace W74P

open OMA.S_mo_488530

theorem h3 : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by
  have := Padic.norm_p (p := 3)
  simpa using this

theorem h3pow (k : ℕ) : ‖(3 : ℚ_[3]) ^ k‖ = (3 ^ k)⁻¹ := by
  rw [norm_pow, h3, inv_pow]

theorem repr3 (q : ℚ) (hq : q ∈ localizedIntegers 3) : ∃ m : ℤ, ∃ k : ℕ, q = m / 3 ^ k := by
  unfold localizedIntegers at hq
  induction hq using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ⟨1, k, by push_cast; simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m1, k1, rfl⟩ := hx
    obtain ⟨m2, k2, rfl⟩ := hy
    refine ⟨m1 * 3 ^ k2 + m2 * 3 ^ k1, k1 + k2, ?_⟩
    push_cast
    field_simp
    ring
  | neg x _ hx =>
    obtain ⟨m, k, rfl⟩ := hx
    exact ⟨-m, k, by push_cast; ring⟩

theorem memL (n : ℤ) (k : ℕ) : (n : ℚ) / 3 ^ k ∈ localizedIntegers 3 := by
  have hg : (((3 : ℕ) : ℚ) ^ k)⁻¹ ∈ localizedIntegers 3 :=
    AddSubgroup.subset_closure ⟨k, rfl⟩
  have := AddSubgroup.zsmul_mem _ hg n
  convert this using 1
  push_cast
  rw [zsmul_eq_mul, div_eq_mul_inv]

theorem intg (q : ℚ) (hq : q ∈ localizedIntegers 3) (hn : ‖(q : ℚ_[3])‖ ≤ 1) :
    ∃ n : ℤ, q = n := by
  obtain ⟨m, k, rfl⟩ := repr3 q hq
  have h1 : ((m : ℚ) : ℚ_[3]) = (((m : ℚ) / 3 ^ k : ℚ) : ℚ_[3]) * 3 ^ k := by
    push_cast
    field_simp
  have h2 : ‖((m : ℤ) : ℚ_[3])‖ ≤ (3 : ℝ) ^ (-(k : ℤ)) := by
    have e : ((m : ℤ) : ℚ_[3]) = ((m : ℚ) : ℚ_[3]) := by push_cast; rfl
    rw [e, h1, norm_mul, h3pow, zpow_neg, zpow_natCast]
    have hp : (0 : ℝ) < (3 ^ k)⁻¹ := by positivity
    nlinarith
  have h4 := (Padic.norm_int_le_pow_iff_dvd (p := 3) m k).1 (by exact_mod_cast h2)
  obtain ⟨c, hc⟩ := h4
  refine ⟨c, ?_⟩
  rw [hc]
  push_cast
  field_simp

theorem bnd (q : ℚ) (hq : q ∈ localizedIntegers 3) (K : ℕ) (hn : ‖(q : ℚ_[3])‖ ≤ 3 ^ K) :
    ∃ n : ℤ, q = n / 3 ^ K := by
  have hm : ((3 : ℤ) ^ K) • q ∈ localizedIntegers 3 := AddSubgroup.zsmul_mem _ hq _
  rw [zsmul_eq_mul] at hm
  obtain ⟨n, hn'⟩ := intg _ hm (by
    push_cast
    rw [norm_mul, h3pow]
    have hp : (0 : ℝ) < 3 ^ K := by positivity
    rw [inv_mul_le_iff₀ hp]
    linarith)
  refine ⟨n, ?_⟩
  push_cast at hn'
  rw [← hn']
  field_simp

theorem ratroot (r : ℚ) : r ^ 2 ≠ 3 * r + 1 := by
  intro h
  have hirr := Nat.Prime.irrational_sqrt (p := 13) (by norm_num)
  apply hirr
  refine ⟨|2 * r - 3|, ?_⟩
  have h13 : (13 : ℝ) = ((|2 * r - 3| : ℚ) : ℝ) ^ 2 := by
    push_cast
    rw [sq_abs]
    have : ((r : ℝ)) ^ 2 = 3 * r + 1 := by exact_mod_cast h
    nlinarith
  push_cast at h13 ⊢
  rw [h13, Real.sqrt_sq (abs_nonneg _)]

theorem lam_exists : ∃ l : ℤ_[3], l ^ 2 = 3 * l + 1 ∧ ‖l - 1‖ < 1 := by
  have hn : ‖(Polynomial.X ^ 2 - Polynomial.C (3 : ℤ_[3]) * Polynomial.X - 1 :
      Polynomial ℤ_[3]).aeval (1 : ℤ_[3])‖ <
      ‖(Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C (3 : ℤ_[3]) * Polynomial.X - 1 :
        Polynomial ℤ_[3])).aeval (1 : ℤ_[3])‖ ^ 2 := by
    have h3' : ‖(3 : ℤ_[3])‖ = 3⁻¹ := by simpa using PadicInt.norm_p (p := 3)
    simp
    norm_num
    rw [h3']
    norm_num
  obtain ⟨z, hz, hz1, -⟩ := hensels_lemma hn
  refine ⟨z, ?_, ?_⟩
  · simp at hz
    linear_combination hz
  · convert hz1 using 1
    simp
    rw [show (1 + 1 - 3 : ℤ_[3]) = -1 by ring]
    simp

end W74P

open OMA.S_mo_488530 W74P in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488530.main) := by
  intro hmain
  obtain ⟨lam, hlam, hlam1⟩ := lam_exists
  set l : ℚ_[3] := (lam : ℚ_[3]) with hl
  have hl2 : l ^ 2 = 3 * l + 1 := by rw [hl]; exact_mod_cast congrArg (fun z : ℤ_[3] => (z : ℚ_[3])) hlam
  have hl1 : ‖l - 1‖ ≤ 3⁻¹ := by
    have := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one (lam - 1) (-1)).2 (by simpa using hlam1)
    have e : ‖l - 1‖ = ‖lam - 1‖ := by rw [hl]; norm_cast
    rw [e]; simpa using this
  have hl0 : ‖l‖ ≤ 1 := PadicInt.norm_le_one lam
  have hl3 : ‖3 - l‖ ≤ 1 := by
    have := PadicInt.norm_le_one (3 - lam)
    have e : ‖3 - l‖ = ‖3 - lam‖ := by rw [hl]; norm_cast
    rw [e]; exact this
  have hl4 : ‖l - 2‖ ≤ 1 := by
    have := PadicInt.norm_le_one (lam - 2)
    have e : ‖l - 2‖ = ‖lam - 2‖ := by rw [hl]; norm_cast
    rw [e]; exact this
  have irr : ∀ a b : ℚ, (a : ℚ_[3]) - l * (b : ℚ_[3]) = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    by_cases hb : b = 0
    · subst hb; simp at h; exact ⟨h, rfl⟩
    · exfalso
      have hb' : (b : ℚ_[3]) ≠ 0 := by exact_mod_cast hb
      have hlr : l = ((a / b : ℚ) : ℚ_[3]) := by
        push_cast; field_simp; linear_combination -h
      apply ratroot (a / b)
      have : ((a / b : ℚ) : ℚ_[3]) ^ 2 = 3 * ((a / b : ℚ) : ℚ_[3]) + 1 := by rw [← hlr]; exact hl2
      exact_mod_cast this
  have apprl : ∀ k : ℕ, ∃ N : ℤ, ‖l - N‖ * 3 ^ k ≤ 1 := by
    intro k
    refine ⟨(PadicInt.appr lam k : ℤ), ?_⟩
    have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ k).2 (PadicInt.appr_spec k lam)
    have e : ‖l - ((PadicInt.appr lam k : ℤ) : ℚ_[3])‖ = ‖lam - (PadicInt.appr lam k : ℤ_[3])‖ := by
      rw [hl]; norm_cast
    rw [e]
    have e2 : ((3 : ℕ) : ℝ) ^ (-(k : ℤ)) = (3 ^ k)⁻¹ := by
      rw [zpow_neg, zpow_natCast]; norm_num
    rw [e2] at h
    have hp : (0 : ℝ) < 3 ^ k := by positivity
    calc ‖lam - (PadicInt.appr lam k : ℤ_[3])‖ * 3 ^ k ≤ (3 ^ k)⁻¹ * 3 ^ k := by
          apply mul_le_mul_of_nonneg_right _ hp.le
          simpa using h
      _ = 1 := inv_mul_cancel₀ hp.ne'
  -- the groups
  let v : localizedIntegers 3 × localizedIntegers 3 → ℚ_[3] :=
    fun x => (((x.1 : ℚ)) : ℚ_[3]) - l * (((x.2 : ℚ)) : ℚ_[3])
  have vadd : ∀ x y, v (x + y) = v x + v y := by
    intro x y; simp only [v, Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add]; push_cast; ring
  have vneg : ∀ x, v (-x) = -v x := by
    intro x; simp only [v, Prod.fst_neg, Prod.snd_neg, AddSubgroup.coe_neg]; push_cast; ring
  let H : AddSubgroup (localizedIntegers 3 × localizedIntegers 3) :=
    { carrier := {x | ‖v x‖ ≤ 1}
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_setOf_eq] at hx hy ⊢
        rw [vadd]
        exact (Padic.nonarchimedean _ _).trans (max_le hx hy)
      zero_mem' := by simp [v]
      neg_mem' := by
        intro x hx
        simp only [Set.mem_setOf_eq] at hx ⊢
        rw [vneg, norm_neg]; exact hx }
  have memH : ∀ x, x ∈ H ↔ ‖v x‖ ≤ 1 := fun x => Iff.rfl
  let φ : H →+ RationalModIntegers :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp
      ((localizedIntegers 3).subtype.comp ((AddMonoidHom.snd _ _).comp H.subtype))
  let F : AddSubgroup H := φ.ker
  have memF : ∀ x : H, x ∈ F ↔ ∃ n : ℤ, ((x.1.2 : ℚ)) = n := by
    intro x
    simp only [F, φ, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, hn.symm⟩
    · rintro ⟨n, hn⟩; exact ⟨n, hn.symm⟩
  have extH : ∀ x y : H, ((x.1.1 : ℚ)) = y.1.1 → ((x.1.2 : ℚ)) = y.1.2 → x = y := by
    intro x y h1 h2
    exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  -- integrality in F
  have intF : ∀ x : H, x ∈ F → (∃ m : ℤ, ((x.1.1 : ℚ)) = m) ∧ ∃ n : ℤ, ((x.1.2 : ℚ)) = n := by
    intro x hx
    obtain ⟨n, hn⟩ := (memF x).1 hx
    refine ⟨?_, n, hn⟩
    apply intg _ x.1.1.2
    have hv : ‖v x.1‖ ≤ 1 := x.2
    have e : (((x.1.1 : ℚ)) : ℚ_[3]) = v x.1 + l * (n : ℚ_[3]) := by
      simp only [v, hn]; push_cast; ring
    rw [e]
    refine (Padic.nonarchimedean _ _).trans (max_le hv ?_)
    rw [norm_mul]
    have := Padic.norm_int_le_one (p := 3) n
    nlinarith [norm_nonneg l, norm_nonneg ((n : ℚ_[3]))]
  -- F is Z^2
  have eF : Nonempty (F ≃+ ℤ × ℤ) := by
    let mk : ℤ × ℤ → F := fun z => ⟨⟨(⟨(z.1 : ℚ) / 3 ^ 0, memL z.1 0⟩, ⟨(z.2 : ℚ) / 3 ^ 0, memL z.2 0⟩), by
        rw [memH]
        simp only [v, pow_zero, div_one]
        rw [sub_eq_add_neg]
        refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
        · push_cast; exact Padic.norm_int_le_one _
        · rw [norm_neg, norm_mul]
          have := Padic.norm_int_le_one (p := 3) z.2
          push_cast
          nlinarith [norm_nonneg l, norm_nonneg ((z.2 : ℚ_[3]))]⟩, by
        rw [memF]; exact ⟨z.2, by simp⟩⟩
    have mk1 : ∀ z, (((mk z).1.1.1 : ℚ)) = z.1 := fun z => by simp [mk]
    have mk2 : ∀ z, (((mk z).1.1.2 : ℚ)) = z.2 := fun z => by simp [mk]
    let g : ℤ × ℤ →+ F :=
      { toFun := mk
        map_zero' := by apply Subtype.ext; apply extH <;> simp [mk]
        map_add' := by
          intro a b; apply Subtype.ext; apply extH <;> simp [mk] }
    refine ⟨(AddEquiv.ofBijective g ⟨?_, ?_⟩).symm⟩
    · intro a b hab
      have h1 := congrArg (fun x : F => ((x.1.1.1 : ℚ))) hab
      have h2 := congrArg (fun x : F => ((x.1.1.2 : ℚ))) hab
      simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mk1, mk2] at h1 h2
      exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro x
      obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := intF x.1 x.2
      refine ⟨(m, n), ?_⟩
      apply Subtype.ext; apply extH
      · simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mk1]; exact hm.symm
      · simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mk2]; exact hn.symm
  -- quotient is Prufer
  have hrange : φ.range = pruferGroup 3 := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨m, k, hmk⟩ := repr3 _ x.1.2.2
      apply AddSubgroup.subset_closure
      refine ⟨k, ?_⟩
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_zmultiples_iff]
      refine ⟨m, ?_⟩
      rw [zsmul_eq_mul, mul_one]
      simp only [AddSubgroup.coe_subtype, AddMonoidHom.coe_snd]
      rw [nsmul_eq_mul, hmk]
      push_cast
      field_simp
    · unfold pruferGroup
      rw [AddSubgroup.closure_le]
      rintro y ⟨k, hk⟩
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_zmultiples_iff] at hk
      obtain ⟨n, hn⟩ := hk
      have hq : q = (n : ℚ) / 3 ^ k := by
        rw [nsmul_eq_mul] at hn
        simp at hn
        field_simp
        push_cast at hn
        linarith
      obtain ⟨N, hN⟩ := apprl k
      have hx : ((⟨((N * n : ℤ) : ℚ) / 3 ^ k, memL _ k⟩ : localizedIntegers 3),
          (⟨(n : ℚ) / 3 ^ k, memL _ k⟩ : localizedIntegers 3)) ∈ H := by
        rw [memH]
        simp only [v]
        have e : (((((N * n : ℤ) : ℚ) / 3 ^ k : ℚ)) : ℚ_[3]) - l * (((n : ℚ) / 3 ^ k : ℚ) : ℚ_[3])
            = -((l - N) * (n : ℚ_[3]) / 3 ^ k) := by
          push_cast; ring
        rw [e, norm_neg, norm_div, norm_mul, norm_pow, h3]
        have hn1 := Padic.norm_int_le_one (p := 3) n
        have hp : (0 : ℝ) < 3 ^ k := by positivity
        rw [inv_pow, div_inv_eq_mul]
        nlinarith [norm_nonneg (l - N), norm_nonneg ((n : ℚ_[3]))]
      refine ⟨⟨_, hx⟩, ?_⟩
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
      rw [hq]; rfl
  have eQ : Nonempty ((H ⧸ F) ≃+ pruferGroup 3) :=
    ⟨(QuotientAddGroup.quotientKerEquivRange φ).trans (AddEquiv.addSubgroupCongr hrange)⟩
  -- the automorphism
  have hαmem : ∀ x : H, ((3 : ℤ) • x.1.1 + x.1.2, x.1.1) ∈ H := by
    intro x
    rw [memH]
    have hv : ‖v x.1‖ ≤ 1 := x.2
    have e : v ((3 : ℤ) • x.1.1 + x.1.2, x.1.1) = (3 - l) * v x.1 := by
      simp only [v, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, zsmul_eq_mul]
      push_cast
      linear_combination (-(((x.1.2 : ℚ)) : ℚ_[3])) * hl2
    rw [e, norm_mul]
    nlinarith [norm_nonneg (3 - l), norm_nonneg (v x.1)]
  have hβmem : ∀ x : H, (x.1.2, x.1.1 - (3 : ℤ) • x.1.2) ∈ H := by
    intro x
    rw [memH]
    have hv : ‖v x.1‖ ≤ 1 := x.2
    have e : v (x.1.2, x.1.1 - (3 : ℤ) • x.1.2) = -(l * v x.1) := by
      simp only [v, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, zsmul_eq_mul]
      push_cast
      linear_combination (-(((x.1.2 : ℚ)) : ℚ_[3])) * hl2
    rw [e, norm_neg, norm_mul]
    nlinarith [norm_nonneg l, norm_nonneg (v x.1)]
  let α : H ≃+ H :=
    { toFun := fun x => ⟨_, hαmem x⟩
      invFun := fun x => ⟨_, hβmem x⟩
      left_inv := by
        intro x; apply extH <;> simp
      right_inv := by
        intro x; apply extH <;> simp
      map_add' := by
        intro x y; apply extH <;> simp <;> ring }
  have α1 : ∀ x : H, ((α x).1.1 : ℚ) = 3 * x.1.1 + x.1.2 := fun x => by simp [α]
  have α2 : ∀ x : H, ((α x).1.2 : ℚ) = x.1.1 := fun x => rfl
  have β2 : ∀ x : H, ((α.symm x).1.2 : ℚ) = x.1.1 - 3 * x.1.2 := fun x => by simp [α]
  -- rank one subgroups
  have hrank : ∀ J : AddSubgroup H, Module.rank ℤ J = 1 → IsAddCyclic J := by
    intro J hJ
    obtain ⟨x0, hx0⟩ : ∃ x : J, x ≠ 0 := by
      by_contra h
      push_neg at h
      have : Subsingleton J := ⟨fun a b => (h a).trans (h b).symm⟩
      rw [rank_subsingleton'] at hJ
      exact zero_ne_one hJ
    let A : J →+ ℚ := (localizedIntegers 3).subtype.comp
      ((AddMonoidHom.fst _ _).comp (H.subtype.comp J.subtype))
    let B : J →+ ℚ := (localizedIntegers 3).subtype.comp
      ((AddMonoidHom.snd _ _).comp (H.subtype.comp J.subtype))
    have extJ : ∀ y : J, A y = 0 → B y = 0 → y = 0 := by
      intro y h1 h2
      apply Subtype.ext; apply extH
      · exact h1
      · exact h2
    have hAB0 : ¬ (A x0 = 0 ∧ B x0 = 0) := fun h => hx0 (extJ x0 h.1 h.2)
    have dep : ∀ y : J, ∃ r : ℚ, A y = r * A x0 ∧ B y = r * B x0 := by
      intro y
      have hnli : ¬ LinearIndependent ℤ ![x0, y] := by
        intro hli
        have := hli.cardinal_le_rank
        rw [hJ] at this
        simp at this
      rw [LinearIndependent.pair_iff] at hnli
      push_neg at hnli
      obtain ⟨s, t, hst, hne⟩ := hnli
      have e1 := congrArg A hst
      have e2 := congrArg B hst
      simp only [map_add, map_zsmul, map_zero, zsmul_eq_mul] at e1 e2
      have ht : t ≠ 0 := by
        intro ht
        subst ht
        have hs0 : s ≠ 0 := fun h => hne h rfl
        simp at e1 e2
        exact hAB0 ⟨e1.resolve_left (by exact_mod_cast hs0), e2.resolve_left (by exact_mod_cast hs0)⟩
      refine ⟨-(s : ℚ) / t, ?_, ?_⟩
      · field_simp; linarith
      · field_simp; linarith
    have vJ : ∀ y : J, v y.1.1 = (A y : ℚ_[3]) - l * (B y : ℚ_[3]) := fun y => rfl
    have c0pos : 0 < ‖v x0.1.1‖ := by
      rw [norm_pos_iff, vJ]
      intro h
      exact hAB0 (irr _ _ h)
    have key : ∀ ψ : J →+ ℚ, ψ x0 ≠ 0 → (∀ y, ψ y ∈ localizedIntegers 3) →
        (∀ y, ∀ r : ℚ, A y = r * A x0 → B y = r * B x0 → ψ y = r * ψ x0) → IsAddCyclic J := by
      intro ψ hψ0 hψL hψr
      obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (‖((ψ x0 : ℚ) : ℚ_[3])‖ / ‖v x0.1.1‖)
        (by norm_num : (1 : ℝ) < 3)
      have hb : ∀ y, ∃ n : ℤ, ψ y = n / 3 ^ K := by
        intro y
        obtain ⟨r, hr1, hr2⟩ := dep y
        apply bnd _ (hψL y) K
        rw [hψr y r hr1 hr2]
        have hvy : ‖v y.1.1‖ ≤ 1 := y.1.2
        rw [vJ, hr1, hr2] at hvy
        have e : ((r * A x0 : ℚ) : ℚ_[3]) - l * ((r * B x0 : ℚ) : ℚ_[3]) = (r : ℚ_[3]) * v x0.1.1 := by
          rw [vJ]; push_cast; ring
        rw [e, norm_mul] at hvy
        push_cast
        rw [norm_mul]
        have hr : ‖(r : ℚ_[3])‖ ≤ 1 / ‖v x0.1.1‖ := by
          rw [le_div_iff₀ c0pos]; linarith
        have hK' : ‖((ψ x0 : ℚ) : ℚ_[3])‖ ≤ 3 ^ K * ‖v x0.1.1‖ := by
          rw [div_lt_iff₀ c0pos] at hK; linarith
        calc ‖(r : ℚ_[3])‖ * ‖((ψ x0 : ℚ) : ℚ_[3])‖
            ≤ (1 / ‖v x0.1.1‖) * (3 ^ K * ‖v x0.1.1‖) :=
              mul_le_mul hr hK' (norm_nonneg _) (by positivity)
          _ = 3 ^ K := by field_simp
      have hinj : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]
        intro y hy
        obtain ⟨r, hr1, hr2⟩ := dep y
        rw [hψr y r hr1 hr2] at hy
        have hr0 : r = 0 := (mul_eq_zero.1 hy).resolve_right hψ0
        apply extJ y
        · rw [hr1, hr0, zero_mul]
        · rw [hr2, hr0, zero_mul]
      let ψ' : J →+ AddSubgroup.zmultiples (((3 : ℚ) ^ K)⁻¹) :=
        ψ.codRestrict _ (fun y => by
          obtain ⟨n, hn⟩ := hb y
          rw [AddSubgroup.mem_zmultiples_iff]
          exact ⟨n, by rw [hn, zsmul_eq_mul, div_eq_mul_inv]⟩)
      exact isAddCyclic_of_injective ψ' (fun a b h => hinj (congrArg Subtype.val h))
    by_cases hA : A x0 = 0
    · have hB : B x0 ≠ 0 := fun h => hAB0 ⟨hA, h⟩
      exact key B hB (fun y => (y.1.1.2).2) (fun y r _ h2 => h2)
    · exact key A hA (fun y => (y.1.1.1).2) (fun y r h1 _ => h1)
  refine hmain 3 Nat.prime_three ⟨1, by norm_num⟩ H F eF eQ hrank ⟨α, ?_, ?_, ?_⟩
  · -- F preserved
    ext x
    rw [AddSubgroup.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨⟨m, hm⟩, -⟩ := intF y hy
      rw [memF]
      exact ⟨m, by rw [AddEquiv.coe_toAddMonoidHom, α2]; exact hm⟩
    · intro hx
      refine ⟨α.symm x, ?_, by simp⟩
      obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := intF x hx
      rw [memF]
      exact ⟨m - 3 * n, by rw [β2, hm, hn]; push_cast; ring⟩
  · intro x hx
    obtain ⟨n, hn⟩ := (memF _).1 hx
    have hb : ((x.1.2 : ℚ)) = n / 3 := by
      have : ((((3 : ℕ) • x).1.2 : ℚ)) = 3 * x.1.2 := by simp
      rw [this] at hn
      field_simp
      linarith
    rw [memF]
    have e2 : (((α x - x).1.2 : ℚ)) = x.1.1 - x.1.2 := by
      simp only [AddSubgroup.coe_sub, Prod.snd_sub]
      rw [α2]
    rw [e2]
    have hmem : ((x.1.1 : ℚ)) - x.1.2 ∈ localizedIntegers 3 :=
      (localizedIntegers 3).sub_mem x.1.1.2 x.1.2.2
    apply intg _ hmem
    have hv : ‖v x.1‖ ≤ 1 := x.2
    have e : (((((x.1.1 : ℚ)) - x.1.2 : ℚ)) : ℚ_[3]) = v x.1 + (l - 1) * (((x.1.2 : ℚ)) : ℚ_[3]) := by
      simp only [v]; push_cast; ring
    rw [e]
    refine (Padic.nonarchimedean _ _).trans (max_le hv ?_)
    rw [norm_mul, hb]
    push_cast
    rw [norm_div, h3]
    have hn1 := Padic.norm_int_le_one (p := 3) n
    rw [div_inv_eq_mul]
    nlinarith [norm_nonneg (l - 1), norm_nonneg ((n : ℚ_[3]))]
  · obtain ⟨N, hN⟩ := apprl 2
    have hx : ((⟨((N : ℤ) : ℚ) / 3 ^ 2, memL _ 2⟩ : localizedIntegers 3),
        (⟨((1 : ℤ) : ℚ) / 3 ^ 2, memL _ 2⟩ : localizedIntegers 3)) ∈ H := by
      rw [memH]
      simp only [v]
      have e : (((((N : ℤ) : ℚ) / 3 ^ 2 : ℚ)) : ℚ_[3]) - l * ((((1 : ℤ) : ℚ) / 3 ^ 2 : ℚ) : ℚ_[3])
          = -((l - N) / 3 ^ 2) := by
        push_cast; ring
      rw [e, norm_neg, norm_div, h3pow]
      rw [div_inv_eq_mul]
      exact hN
    refine ⟨⟨_, hx⟩, ?_⟩
    rw [memF]
    rintro ⟨c, hc⟩
    have e2 : (((α ⟨_, hx⟩ - ⟨_, hx⟩).1.2 : ℚ)) = (N : ℚ) / 3 ^ 2 - 1 / 3 ^ 2 := by
      simp only [AddSubgroup.coe_sub, Prod.snd_sub]
      rw [α2]; simp
    rw [e2] at hc
    have hNc : (N : ℚ_[3]) = 9 * c + 1 := by
      have : (N : ℚ) = 9 * c + 1 := by linarith [show (N : ℚ) / 3 ^ 2 - 1 / 3 ^ 2 = (N - 1) / 9 by ring]
      exact_mod_cast this
    have h9 : ‖(9 : ℚ_[3])‖ = (3 ^ 2)⁻¹ := by
      rw [show (9 : ℚ_[3]) = 3 ^ 2 by norm_num, h3pow]
    have hl1' : ‖l - 1‖ ≤ 1 / 9 := by
      have e : l - 1 = (l - N) + 9 * (c : ℚ_[3]) := by rw [hNc]; ring
      rw [e]
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
      · nlinarith [norm_nonneg (l - N)]
      · rw [norm_mul, h9]
        have := Padic.norm_int_le_one (p := 3) c
        nlinarith [norm_nonneg ((c : ℚ_[3]))]
    have e3 : (l - 1) * (l - 2) = 3 := by linear_combination hl2
    have := congrArg norm e3
    rw [norm_mul, h3] at this
    nlinarith [norm_nonneg (l - 1), norm_nonneg (l - 2)]
