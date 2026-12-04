import OMAStatements.S_mo_237035

private theorem inv_den_mem (s : Subring ℚ) (x : s) :
    (((x : ℚ).den : ℚ)⁻¹ : ℚ) ∈ s := by
  let q : ℚ := x
  let a := Int.gcdA q.num (q.den : ℤ)
  let b := Int.gcdB q.num (q.den : ℤ)
  have hg : Int.gcd q.num (q.den : ℤ) = 1 := by
    exact q.reduced
  have hab : q.num * a + (q.den : ℤ) * b = 1 := by
    simpa [hg, a, b] using (Int.gcd_eq_gcd_ab q.num (q.den : ℤ)).symm
  have he : q * (a : ℚ) + (b : ℚ) = ((q.den : ℚ)⁻¹) := by
    have hne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    apply (mul_left_inj' hne).mp
    have h : (q.num : ℚ) * a + (q.den : ℚ) * b = 1 := by exact_mod_cast hab
    calc
      (q * (a : ℚ) + b) * q.den = q.num * (a : ℚ) + (q.den : ℚ) * b := by
        rw [add_mul, mul_right_comm q, Rat.mul_den_eq_num, mul_comm (b : ℚ)]
      _ = 1 := h
      _ = (q.den : ℚ)⁻¹ * q.den := (inv_mul_cancel₀ hne).symm
  exact he ▸ s.add_mem (s.mul_mem x.property (intCast_mem s a)) (intCast_mem s b)

private theorem rational_subring_pid (s : Subring ℚ) : IsPrincipalIdealRing s := by
  classical
  constructor
  intro I
  let J := I.comap (Int.castRingHom s)
  obtain ⟨d, hd⟩ := (inferInstance : J.IsPrincipal).principal
  refine ⟨⟨(d : s), le_antisymm ?_ ?_⟩⟩
  · intro x hx
    let q : ℚ := x
    have hn : (q.num : s) ∈ I := by
      have hmul := I.mul_mem_left (q.den : s) hx
      have he : (q.den : s) * x = (q.num : s) := by
        apply Subtype.ext
        exact Rat.den_mul_eq_num q
      exact he ▸ hmul
    have hJ : q.num ∈ J := hn
    rw [hd, Ideal.mem_span_singleton] at hJ
    obtain ⟨k, hk⟩ := hJ
    apply Ideal.mem_span_singleton.mpr
    let invden : s := ⟨(q.den : ℚ)⁻¹, inv_den_mem s x⟩
    refine ⟨(k : s) * invden, Subtype.ext ?_⟩
    change q = (d : ℚ) * ((k : ℚ) * (q.den : ℚ)⁻¹)
    rw [← mul_assoc, ← Int.cast_mul, ← hk, ← div_eq_mul_inv, Rat.num_div_den]
  · apply Ideal.span_le.mpr
    intro x hx
    have he : x = (d : s) := Set.mem_singleton_iff.mp hx
    subst x
    have hj : d ∈ J := hd ▸ Ideal.subset_span (Set.mem_singleton d)
    exact hj

private def multiplierRing (a : AddSubgroup ℚ) : Subring ℚ where
  carrier := {c | ∀ x ∈ a, c * x ∈ a}
  one_mem' := by simpa
  mul_mem' := by intro x y hx hy z hz; rw [mul_assoc]; exact hx _ (hy _ hz)
  zero_mem' := by simp
  add_mem' := by intro x y hx hy z hz; rw [add_mul]; exact a.add_mem (hx _ hz) (hy _ hz)
  neg_mem' := by intro x hx z hz; rw [neg_mul]; exact a.neg_mem (hx _ hz)

private def scalarEnd (a : AddSubgroup ℚ) : multiplierRing a →+* AddMonoid.End a where
  toFun c :=
    { toFun := fun x => ⟨(c : ℚ) * (x : ℚ), c.property x x.property⟩
      map_zero' := Subtype.ext (mul_zero _)
      map_add' := fun x y => Subtype.ext (mul_add _ _ _) }
  map_zero' := by ext; exact zero_mul _
  map_one' := by ext; exact one_mul _
  map_mul' := by intro x y; ext; exact mul_assoc _ _ _
  map_add' := by intro x y; ext; exact add_mul _ _ _

private theorem end_scalar (a : AddSubgroup ℚ) (w : a) (hw : (w : ℚ) ≠ 0)
    (f : AddMonoid.End a) (x : a) :
    (f x : ℚ) = ((f w : ℚ) / (w : ℚ)) * (x : ℚ) := by
  let q : ℚ := w
  let r : ℚ := x
  let m : ℤ := (r.den : ℤ) * q.num
  let n : ℤ := (q.den : ℤ) * r.num
  have h : m • x = n • w := by
    apply Subtype.ext
    change (m : ℚ) * r = (n : ℚ) * q
    dsimp [m, n]
    push_cast
    rw [← Rat.mul_den_eq_num q, ← Rat.mul_den_eq_num r]
    ring
  have h1 : (m : ℚ) * (f x : ℚ) = (n : ℚ) * (f w : ℚ) := by
    exact congrArg Subtype.val ((f.map_zsmul m x).symm.trans
      ((congrArg f h).trans (f.map_zsmul n w)))
  have h2 : q * (f x : ℚ) = r * (f w : ℚ) := by
    have hden : (q.den : ℚ) * (r.den : ℚ) ≠ 0 := mul_ne_zero
      (by exact_mod_cast q.den_ne_zero) (by exact_mod_cast r.den_ne_zero)
    apply (mul_right_inj' hden).mp
    dsimp [m, n] at h1
    push_cast at h1
    rw [← Rat.mul_den_eq_num q, ← Rat.mul_den_eq_num r] at h1
    linear_combination h1
  change (f x : ℚ) = ((f w : ℚ) / q) * r
  calc
    (f x : ℚ) = (r * (f w : ℚ)) / q :=
      (eq_div_iff (show q ≠ 0 from hw)).2 (by linear_combination h2)
    _ = ((f w : ℚ) / q) * r := by ring

theorem OMA.solution : type_of% @OMA.S_mo_237035.main := by
  intro a ha
  have hsome : ∃ q ∈ a, q ≠ 0 := by
    by_contra! h
    exact ha (le_antisymm (fun x hx => AddSubgroup.mem_bot.mpr (h x hx)) bot_le)
  obtain ⟨q, hq, hne⟩ := hsome
  let w : a := ⟨q, hq⟩
  let s := multiplierRing a
  have hbij : Function.Bijective (scalarEnd a) := by
    constructor
    · intro c d h
      apply Subtype.ext
      apply (mul_left_inj' hne).mp
      exact congrArg (fun f : AddMonoid.End a => (f w : ℚ)) h
    · intro f
      let c : ℚ := (f w : ℚ) / q
      have hc : c ∈ s := fun x hx =>
        end_scalar a w hne f ⟨x, hx⟩ ▸ (f ⟨x, hx⟩).property
      refine ⟨⟨c, hc⟩, ?_⟩
      ext x
      exact (end_scalar a w hne f x).symm
  let e := RingEquiv.ofBijective (scalarEnd a) hbij
  let z := Subring.center s
  let ez : z ≃+* Subring.center (AddMonoid.End a) := Subring.centerCongr e
  have hz : z = ⊤ := Subring.center_eq_top _
  let ezs : z ≃+* s := (RingEquiv.subringCongr hz).trans Subring.topEquiv
  let equiv := ezs.symm.trans ez
  constructor
  · exact Function.Injective.isDomain equiv.symm equiv.symm.injective
  · letI := rational_subring_pid s
    exact IsPrincipalIdealRing.of_surjective equiv equiv.surjective
