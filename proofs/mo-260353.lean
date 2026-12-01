import OMAStatements.S_mo_260353
import Mathlib

open OMA.S_mo_260353 MulOpposite

section Helpers

variable {R : Type*} [Ring R]

private def memR (a : R) (I : Ideal Rᵐᵒᵖ) : Prop := op a ∈ I

private lemma memR_mul_right {a : R} {I : Ideal Rᵐᵒᵖ} (h : memR a I) (r : R) :
    memR (a * r) I := by
  have := I.smul_mem (op r) h
  simpa [memR, smul_eq_mul] using this

private lemma memR_span_iff (e y : R) (he : e * e = e) :
    memR y (Ideal.span ({op e} : Set Rᵐᵒᵖ)) ↔ e * y = y := by
  change op y ∈ Submodule.span Rᵐᵒᵖ ({op e} : Set Rᵐᵒᵖ) ↔ e * y = y
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    have hy : y = e * unop r := by
      have := congrArg unop hr
      simpa [smul_eq_mul] using this.symm
    rw [hy, ← mul_assoc, he]
  · intro h
    refine ⟨op y, ?_⟩
    simpa [smul_eq_mul, ← op_mul] using congrArg op h

private lemma memR_span_self (e : R) : memR e (Ideal.span ({op e} : Set Rᵐᵒᵖ)) :=
  Ideal.subset_span rfl

private lemma atom_eq_span {I : Ideal Rᵐᵒᵖ} (hI : IsAtom I) {a : R} (ha : memR a I) (hne : a ≠ 0) :
    Ideal.span ({op a} : Set Rᵐᵒᵖ) = I := by
  have hle : Ideal.span ({op a} : Set Rᵐᵒᵖ) ≤ I := Ideal.span_le.2 (Set.singleton_subset_iff.2 ha)
  have hne_bot : Ideal.span ({op a} : Set Rᵐᵒᵖ) ≠ ⊥ := by
    intro hbot
    have h0 : op a ∈ (⊥ : Ideal Rᵐᵒᵖ) := hbot ▸ Ideal.subset_span rfl
    exact hne (op_injective ((Submodule.mem_bot Rᵐᵒᵖ).1 h0))
  rcases hle.lt_or_eq with hlt | heq
  · exact absurd (hI.2 _ hlt) hne_bot
  · exact heq

private def leftMulMap (x : R) : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun y := op (x * unop y)
  map_add' a b := by simp [mul_add]
  map_smul' r a := by simp [smul_eq_mul, mul_assoc]

private def leftMulIdeal (x : R) (I : Ideal Rᵐᵒᵖ) : Ideal Rᵐᵒᵖ :=
  Submodule.map (leftMulMap x) I

private lemma memR_leftMulIdeal {x a : R} {I : Ideal Rᵐᵒᵖ} (ha : memR a I) :
    memR (x * a) (leftMulIdeal x I) := by
  exact Submodule.mem_map.2 ⟨op a, ha, by simp [leftMulMap]⟩

private lemma leftMulIdeal_atom_or_bot (x : R) {I : Ideal Rᵐᵒᵖ} (hI : IsAtom I) :
    leftMulIdeal x I = ⊥ ∨ IsAtom (leftMulIdeal x I) := by
  by_cases hbot : leftMulIdeal x I = ⊥
  · exact Or.inl hbot
  · right
    refine ⟨hbot, fun J hJ => ?_⟩
    let φ := leftMulMap x
    have hJle : J ≤ Submodule.map φ I := hJ.le
    let K : Ideal Rᵐᵒᵖ := I ⊓ Submodule.comap φ J
    have hKle : K ≤ I := inf_le_left
    rcases hKle.lt_or_eq with hKlt | hKeq
    · have hKbot : K = ⊥ := hI.2 K hKlt
      apply eq_bot_iff.2
      intro z hz
      have hzmap : z ∈ Submodule.map φ I := hJle hz
      rcases Submodule.mem_map.1 hzmap with ⟨w, hwI, rfl⟩
      have hwK : w ∈ K := ⟨hwI, hz⟩
      rw [hKbot] at hwK
      have hw0 : w = 0 := (Submodule.mem_bot Rᵐᵒᵖ).1 hwK
      simp [hw0]
    · exfalso
      have hIsub : I ≤ Submodule.comap φ J := by
        rw [← hKeq]
        exact inf_le_right
      have hmap : Submodule.map φ I ≤ J := Submodule.map_le_iff_le_comap.2 hIsub
      exact hJ.not_ge hmap

private lemma brauer {I : Ideal Rᵐᵒᵖ} (hI : IsAtom I) :
    (∀ a b : R, memR a I → memR b I → a * b = 0) ∨
      ∃ e : R, e * e = e ∧ e ≠ 0 ∧ I = Ideal.span ({op e} : Set Rᵐᵒᵖ) := by
  by_cases hsq : ∀ a b : R, memR a I → memR b I → a * b = 0
  · exact Or.inl hsq
  · right
    push Not at hsq
    rcases hsq with ⟨a, b, haI, hbI, hab⟩
    have hsub : leftMulIdeal a I ≤ I := by
      intro z hz
      rcases Submodule.mem_map.1 hz with ⟨y, _, rfl⟩
      simpa [leftMulMap, memR] using memR_mul_right haI (unop y)
    have hne_bot : leftMulIdeal a I ≠ ⊥ := by
      intro hbot
      have hmem : op (a * b) ∈ (⊥ : Ideal Rᵐᵒᵖ) := hbot ▸ memR_leftMulIdeal hbI
      exact hab (op_injective ((Submodule.mem_bot Rᵐᵒᵖ).1 hmem))
    have heqI : leftMulIdeal a I = I := by
      rcases hsub.lt_or_eq with hlt | heq
      · exact absurd (hI.2 _ hlt) hne_bot
      · exact heq
    have ha_in : op a ∈ leftMulIdeal a I := heqI.symm ▸ haI
    rcases Submodule.mem_map.1 ha_in with ⟨y, hyI, hay⟩
    set e : R := unop y
    have heI : memR e I := by simpa [memR, e] using hyI
    have hae : a * e = a := op_injective (by simpa [leftMulMap, e] using hay)
    have hene : e ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hae
      have ha0 : a = 0 := hae.symm
      rw [ha0, zero_mul] at hab
      exact hab rfl
    let K : Ideal Rᵐᵒᵖ :=
      { carrier := {z | z ∈ I ∧ a * unop z = 0}
        add_mem' := fun {u v} hu hv => ⟨I.add_mem hu.1 hv.1, by simp [mul_add, hu.2, hv.2]⟩
        zero_mem' := ⟨I.zero_mem, by simp⟩
        smul_mem' := fun r {z} hz => ⟨I.smul_mem r hz.1, by
          have : unop (r • z) = unop z * unop r := by simp [smul_eq_mul]
          rw [this, ← mul_assoc, hz.2, zero_mul]⟩ }
    have hKlt : K < I := by
      refine lt_of_le_of_ne (fun z hz => hz.1) ?_
      intro hKI
      have heK : op e ∈ K := hKI ▸ heI
      have ha0 : a = 0 := by
        have := heK.2
        simpa [hae] using this
      rw [ha0, zero_mul] at hab
      exact hab rfl
    have hKbot : K = ⊥ := hI.2 K hKlt
    have hee_mem : op (e * e - e) ∈ K := by
      refine ⟨I.sub_mem (memR_mul_right heI e) heI, ?_⟩
      simp [mul_sub, ← mul_assoc, hae]
    rw [hKbot] at hee_mem
    have hee : e * e = e := sub_eq_zero.1 (op_injective ((Submodule.mem_bot Rᵐᵒᵖ).1 hee_mem))
    exact ⟨e, hee, hene, (atom_eq_span hI heI hene).symm⟩

private def InJ (z : R) : Prop := ∀ r : R, IsUnit (1 - z * r)

private lemma inJ_zero : InJ (0 : R) := by
  intro r
  simpa using isUnit_one

private lemma inJ_of_sq_zero {I : Ideal Rᵐᵒᵖ} (hsq : ∀ a b, memR a I → memR b I → a * b = 0)
    {a : R} (ha : memR a I) : InJ a := by
  intro r
  have h1 : (a * r) * (a * r) = 0 := hsq (a * r) (a * r) (memR_mul_right ha r) (memR_mul_right ha r)
  refine ⟨⟨1 - a * r, 1 + a * r, ?_, ?_⟩, rfl⟩
  · calc (1 - a * r) * (1 + a * r) = 1 - (a * r) * (a * r) := by noncomm_ring
    _ = 1 := by rw [h1, sub_zero]
  · calc (1 + a * r) * (1 - a * r) = 1 - (a * r) * (a * r) := by noncomm_ring
    _ = 1 := by rw [h1, sub_zero]

private lemma inJ_add {z w : R} (hz : InJ z) (hw : InJ w) : InJ (z + w) := by
  intro r
  obtain ⟨u, hu⟩ := hz r
  obtain ⟨v, hv⟩ := hw (r * (u⁻¹ : Rˣ))
  have hfac : (1 - w * (r * (u⁻¹ : Rˣ))) * (1 - z * r) = 1 - (z + w) * r := by
    calc
      (1 - w * (r * (u⁻¹ : Rˣ))) * (1 - z * r)
        = (1 - z * r) - w * r * ((u⁻¹ : Rˣ) * (1 - z * r)) := by noncomm_ring
      _ = (1 - z * r) - w * r * 1 := by rw [← hu, u.inv_mul]
      _ = 1 - (z + w) * r := by noncomm_ring
  rw [← hfac, ← hu, ← hv]
  exact (v * u).isUnit

private lemma atom_mul_inJ_eq_zero {I : Ideal Rᵐᵒᵖ} (hI : IsAtom I) {a z : R}
    (ha : memR a I) (hz : InJ z) : a * z = 0 := by
  by_contra hne
  have hazI : memR (a * z) I := memR_mul_right ha z
  have hspan : Ideal.span ({op (a * z)} : Set Rᵐᵒᵖ) = I := atom_eq_span hI hazI hne
  have ha_span : op a ∈ Ideal.span ({op (a * z)} : Set Rᵐᵒᵖ) := hspan.symm ▸ ha
  rcases Submodule.mem_span_singleton.1 (by exact ha_span) with ⟨r, hr⟩
  have har : a = a * z * unop r := by
    have := congrArg unop hr
    simpa [smul_eq_mul] using this.symm
  have hzero : a * (1 - z * unop r) = 0 := by
    calc a * (1 - z * unop r) = a - a * z * unop r := by noncomm_ring
    _ = 0 := by rw [← har, sub_self]
  obtain ⟨u, hu⟩ := hz (unop r)
  have ha0 : a = 0 := by
    calc a = a * ((1 - z * unop r) * (u⁻¹ : Rˣ)) := by rw [← hu, u.mul_inv, mul_one]
    _ = (a * (1 - z * unop r)) * (u⁻¹ : Rˣ) := by rw [mul_assoc]
    _ = 0 := by rw [hzero, zero_mul]
  rw [ha0, zero_mul] at hne
  exact hne rfl

private def IsCornerClean (e : R) : Prop :=
  ∀ a : R, e * a * e = a →
    ∃ u p : R, e * u * e = u ∧ e * p * e = p ∧ p * p = p ∧ a = u + p ∧
      ∃ u' : R, e * u' * e = u' ∧ u * u' = e ∧ u' * u = e

private lemma isCornerClean_zero : IsCornerClean (0 : R) := by
  intro a ha
  have ha0 : a = 0 := by simpa using ha.symm
  subst ha0
  exact ⟨0, 0, by simp, by simp, by simp, by simp, 0, by simp, by simp, by simp⟩

private lemma isCornerClean_of_atom {e : R} (he : e * e = e)
    (hI : IsAtom (Ideal.span ({op e} : Set Rᵐᵒᵖ))) : IsCornerClean e := by
  intro a ha
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨-e, e, by simp [he], by simp [he], he, (neg_add_cancel e).symm,
      -e, by simp [he], by simp [he], by simp [he]⟩
  · have ha_left : e * a = a := by rw [← ha, ← mul_assoc, ← mul_assoc, he]
    have ha_right : a * e = a := by rw [← ha, mul_assoc, he]
    have ha_mem : memR a (Ideal.span ({op e} : Set Rᵐᵒᵖ)) := (memR_span_iff e a he).2 ha_left
    have hspan_a : Ideal.span ({op a} : Set Rᵐᵒᵖ) = Ideal.span ({op e} : Set Rᵐᵒᵖ) :=
      atom_eq_span hI ha_mem ha0
    have he_in_a : op e ∈ Ideal.span ({op a} : Set Rᵐᵒᵖ) :=
      hspan_a.symm ▸ Ideal.subset_span rfl
    rcases Submodule.mem_span_singleton.1 (by exact he_in_a) with ⟨r, hr⟩
    have har : a * unop r = e := by
      have := congrArg unop hr
      simpa [smul_eq_mul] using this
    set u' : R := e * unop r * e
    have hu'_corner : e * u' * e = u' := by
      simp only [u', mul_assoc, he]
      rw [← mul_assoc e e, he]
    have hau' : a * u' = e := by
      calc a * u' = (a * e) * unop r * e := by simp only [u', mul_assoc]
      _ = (a * unop r) * e := by rw [ha_right]
      _ = e * e := by rw [har]
      _ = e := he
    have hu'_ne : u' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hau'
      have he0 : e = 0 := hau'.symm
      rw [he0, zero_mul] at ha_left
      exact ha0 ha_left.symm
    have hu'_left : e * u' = u' := by rw [← hu'_corner, ← mul_assoc, ← mul_assoc, he]
    have hu'_mem : memR u' (Ideal.span ({op e} : Set Rᵐᵒᵖ)) := (memR_span_iff e u' he).2 hu'_left
    have hspan_u' : Ideal.span ({op u'} : Set Rᵐᵒᵖ) = Ideal.span ({op e} : Set Rᵐᵒᵖ) :=
      atom_eq_span hI hu'_mem hu'_ne
    have he_in_u' : op e ∈ Ideal.span ({op u'} : Set Rᵐᵒᵖ) :=
      hspan_u'.symm ▸ Ideal.subset_span rfl
    rcases Submodule.mem_span_singleton.1 (by exact he_in_u') with ⟨s, hs⟩
    have hu's : u' * unop s = e := by
      have := congrArg unop hs
      simpa [smul_eq_mul] using this
    set w : R := e * unop s * e
    have hu'w : u' * w = e := by
      have hu'_right : u' * e = u' := by rw [← hu'_corner, mul_assoc, he]
      calc u' * w = (u' * e) * unop s * e := by simp only [w, mul_assoc]
      _ = (u' * unop s) * e := by rw [hu'_right]
      _ = e * e := by rw [hu's]
      _ = e := he
    have hw_eq_a : w = a := by
      calc w = e * w := by simp only [w, ← mul_assoc, he]
      _ = (a * u') * w := by rw [hau']
      _ = a * (u' * w) := by rw [mul_assoc]
      _ = a * e := by rw [hu'w]
      _ = a := ha_right
    have hu'a : u' * a = e := hw_eq_a ▸ hu'w
    exact ⟨a, 0, ha, by simp, by simp, by simp, u', hu'_corner, hau', hu'a⟩

private lemma isCornerClean_orth_add {f h : R} (hf : f * f = f) (hh : h * h = h)
    (hfh : f * h = 0) (hhf : h * f = 0)
    (hcf : IsCornerClean f) (hch : IsCornerClean h) : IsCornerClean (f + h) := by
  intro x hx
  set a : R := f * x * f
  set b : R := f * x * h
  set c : R := h * x * f
  set d : R := h * x * h
  have ha_corner : f * a * f = a := by simp only [a, mul_assoc, hf]; rw [← mul_assoc f f, hf]
  obtain ⟨u, p, hu_c, hp_c, hp_id, ha_eq, u', hu'_c, huu', hu'u⟩ := hcf a ha_corner
  set d' : R := d - c * u' * b
  have hd'_corner : h * d' * h = d' := by
    have hd_c : h * d * h = d := by simp only [d, mul_assoc, hh]; rw [← mul_assoc h h, hh]
    have hc_l : h * c = c := by simp only [c, ← mul_assoc, hh]
    have hb_r : b * h = b := by simp only [b, mul_assoc, hh]
    calc h * (d - c * u' * b) * h
      = h * d * h - (h * c) * u' * (b * h) := by noncomm_ring
      _ = d - c * u' * b := by rw [hd_c, hc_l, hb_r]
  obtain ⟨v, q, hv_c, hq_c, hq_id, hd'_eq, v', hv'_c, hvv', hv'v⟩ := hch d' hd'_corner
  have hx_decomp : x = a + b + c + d := by
    have : (f + h) * x * (f + h) = a + b + c + d := by simp only [a, b, c, d]; noncomm_ring
    rw [← hx, this]
  have h_e_sq : (f + h) * (f + h) = f + h := by
    calc (f + h) * (f + h) = f * f + f * h + h * f + h * h := by noncomm_ring
    _ = f + h := by rw [hf, hfh, hhf, hh]; abel
  have huf : u * f = u := by rw [← hu_c, mul_assoc, hf]
  have hfu : f * u = u := by rw [← hu_c, ← mul_assoc, ← mul_assoc, hf]
  have hu'f : u' * f = u' := by rw [← hu'_c, mul_assoc, hf]
  have hfu' : f * u' = u' := by rw [← hu'_c, ← mul_assoc, ← mul_assoc, hf]
  have hvh : v * h = v := by rw [← hv_c, mul_assoc, hh]
  have hhv : h * v = v := by rw [← hv_c, ← mul_assoc, ← mul_assoc, hh]
  have hv'h : v' * h = v' := by rw [← hv'_c, mul_assoc, hh]
  have hhv' : h * v' = v' := by rw [← hv'_c, ← mul_assoc, ← mul_assoc, hh]
  have hpf : p * f = p := by rw [← hp_c, mul_assoc, hf]
  have hfp : f * p = p := by rw [← hp_c, ← mul_assoc, ← mul_assoc, hf]
  have hqh : q * h = q := by rw [← hq_c, mul_assoc, hh]
  have hhq : h * q = q := by rw [← hq_c, ← mul_assoc, ← mul_assoc, hh]
  have hfb : f * b = b := by simp only [b, ← mul_assoc, hf]
  have hbh : b * h = b := by simp only [b, mul_assoc, hh]
  have hhc : h * c = c := by simp only [c, ← mul_assoc, hh]
  have hcf_r : c * f = c := by simp only [c, mul_assoc, hf]
  have hpq : p * q = 0 := by rw [← hpf, ← hhq, mul_assoc p, ← mul_assoc f, hfh, zero_mul, mul_zero]
  have hqp : q * p = 0 := by rw [← hqh, ← hfp, mul_assoc q, ← mul_assoc h, hhf, zero_mul, mul_zero]
  have huv' : u * v' = 0 := by rw [← huf, ← hhv', mul_assoc u, ← mul_assoc f, hfh, zero_mul, mul_zero]
  have hv'u : v' * u = 0 := by rw [← hv'h, ← hfu, mul_assoc v', ← mul_assoc h, hhf, zero_mul, mul_zero]
  have hvu' : v * u' = 0 := by rw [← hvh, ← hfu', mul_assoc v, ← mul_assoc h, hhf, zero_mul, mul_zero]
  have hu'v : u' * v = 0 := by rw [← hu'f, ← hhv, mul_assoc u', ← mul_assoc f, hfh, zero_mul, mul_zero]
  have hbu' : b * u' = 0 := by rw [← hbh, ← hfu', mul_assoc b, ← mul_assoc h, hhf, zero_mul, mul_zero]
  have hu'c : u' * c = 0 := by rw [← hu'f, ← hhc, mul_assoc u', ← mul_assoc f, hfh, zero_mul, mul_zero]
  have hhu' : h * u' = 0 := by rw [← hfu', ← mul_assoc, hhf, zero_mul]
  have hu'h : u' * h = 0 := by rw [← hu'f, mul_assoc, hfh, mul_zero]
  have hbf : b * f = 0 := by rw [← hbh, mul_assoc, hhf, mul_zero]
  have hfc : f * c = 0 := by rw [← hhc, ← mul_assoc, hfh, zero_mul]
  set P : R := p + q
  set U : R := u + b + c + (v + c * u' * b)
  set U' : R := (f + h - u' * b) * (u' + v') * (f + h - c * u')
  have hP_c : (f + h) * P * (f + h) = P := by
    have hhp : h * p = 0 := by rw [← hfp, ← mul_assoc, hhf, zero_mul]
    have hph : p * h = 0 := by rw [← hpf, mul_assoc, hfh, mul_zero]
    have hfq : f * q = 0 := by rw [← hhq, ← mul_assoc, hfh, zero_mul]
    have hqf : q * f = 0 := by rw [← hqh, mul_assoc, hhf, mul_zero]
    calc (f + h) * (p + q) * (f + h)
      = (f * p + h * p + f * q + h * q) * (f + h) := by noncomm_ring
      _ = (p + q) * (f + h) := by rw [hfp, hhp, hfq, hhq]; abel
      _ = p * f + p * h + q * f + q * h := by noncomm_ring
      _ = p + q := by rw [hpf, hph, hqf, hqh]; abel
  have hP_id : P * P = P := by
    calc (p + q) * (p + q) = p * p + p * q + q * p + q * q := by noncomm_ring
    _ = p + q := by rw [hp_id, hpq, hqp, hq_id]; abel
  have hx_eq : x = U + P := by
    have hd_eq : d = v + q + c * u' * b := by
      have : d - c * u' * b = v + q := hd'_eq
      calc d = (d - c * u' * b) + c * u' * b := by abel
      _ = v + q + c * u' * b := by rw [this]
    rw [hx_decomp, ha_eq, hd_eq]
    simp only [U, P]
    abel
  have hU_c : (f + h) * U * (f + h) = U := by
    have hUx : U = x - P := by rw [hx_eq]; abel
    rw [hUx, mul_sub, sub_mul, hx, hP_c]
  have hfh_u'b : (f + h) * (u' * b) = u' * b := by
    calc (f + h) * (u' * b) = (f * u') * b + (h * u') * b := by noncomm_ring
    _ = u' * b := by rw [hfu', hhu', zero_mul, add_zero]
  have hu'b_fh : (u' * b) * (f + h) = u' * b := by
    calc (u' * b) * (f + h) = u' * (b * f) + u' * (b * h) := by noncomm_ring
    _ = u' * b := by rw [hbf, hbh, mul_zero, zero_add]
  have hfh_cu' : (f + h) * (c * u') = c * u' := by
    calc (f + h) * (c * u') = (f * c) * u' + (h * c) * u' := by noncomm_ring
    _ = c * u' := by rw [hfc, hhc, zero_mul, zero_add]
  have hcu'_fh : (c * u') * (f + h) = c * u' := by
    calc (c * u') * (f + h) = c * (u' * f) + c * (u' * h) := by noncomm_ring
    _ = c * u' := by rw [hu'f, hu'h, mul_zero, add_zero]
  have hU'_c : (f + h) * U' * (f + h) = U' := by
    have hL : (f + h) * (f + h - u' * b) = f + h - u' * b := by
      rw [mul_sub, h_e_sq, hfh_u'b]
    have hR : (f + h - c * u') * (f + h) = f + h - c * u' := by
      rw [sub_mul, h_e_sq, hcu'_fh]
    simp only [U']
    rw [← mul_assoc, ← mul_assoc, hL, mul_assoc, mul_assoc, hR, ← mul_assoc]
  have hU_fac : U = (f + h + c * u') * (u + v) * (f + h + u' * b) := by
    have h1 : (f + h + c * u') * (u + v) = u + v + c := by
      have hhu : h * u = 0 := by rw [← hfu, ← mul_assoc, hhf, zero_mul]
      have hfv : f * v = 0 := by rw [← hhv, ← mul_assoc, hfh, zero_mul]
      calc (f + h + c * u') * (u + v)
        = f * u + f * v + h * u + h * v + c * (u' * u) + c * (u' * v) := by noncomm_ring
        _ = u + 0 + 0 + v + c * f + c * 0 := by rw [hfu, hfv, hhu, hhv, hu'u, hu'v]
        _ = u + v + c := by rw [hcf_r, mul_zero]; abel
    have huf_b : u * (u' * b) = b := by rw [← mul_assoc, huu', hfb]
    have hvh_0 : v * f = 0 := by rw [← hvh, mul_assoc, hhf, mul_zero]
    have huh_0 : u * h = 0 := by rw [← huf, mul_assoc, hfh, mul_zero]
    have hch_0 : c * h = 0 := by rw [← hcf_r, mul_assoc, hfh, mul_zero]
    rw [h1]
    symm
    calc (u + v + c) * (f + h + u' * b)
      = u * f + u * h + u * (u' * b) + v * f + v * h + (v * u') * b +
          c * f + c * h + c * u' * b := by noncomm_ring
      _ = u + 0 + b + 0 + v + 0 * b + c + 0 + c * u' * b := by
          rw [huf, huh_0, huf_b, hvh_0, hvh, hvu', hcf_r, hch_0]
      _ = U := by simp only [U, zero_mul]; abel
  have hu'b_sq : (u' * b) * (u' * b) = 0 := by
    calc (u' * b) * (u' * b) = u' * (b * u') * b := by noncomm_ring
    _ = 0 := by rw [hbu', mul_zero, zero_mul]
  have hcu'_sq : (c * u') * (c * u') = 0 := by
    calc (c * u') * (c * u') = c * (u' * c) * u' := by noncomm_ring
    _ = 0 := by rw [hu'c, mul_zero, zero_mul]
  have hR_inv1 : (f + h + u' * b) * (f + h - u' * b) = f + h := by
    calc (f + h + u' * b) * (f + h - u' * b)
      = (f + h) * (f + h) - (f + h) * (u' * b) + (u' * b) * (f + h) - (u' * b) * (u' * b) := by
          noncomm_ring
      _ = f + h := by rw [h_e_sq, hfh_u'b, hu'b_fh, hu'b_sq]; abel
  have hR_inv2 : (f + h - u' * b) * (f + h + u' * b) = f + h := by
    calc (f + h - u' * b) * (f + h + u' * b)
      = (f + h) * (f + h) + (f + h) * (u' * b) - (u' * b) * (f + h) - (u' * b) * (u' * b) := by
          noncomm_ring
      _ = f + h := by rw [h_e_sq, hfh_u'b, hu'b_fh, hu'b_sq]; abel
  have hL_inv1 : (f + h + c * u') * (f + h - c * u') = f + h := by
    calc (f + h + c * u') * (f + h - c * u')
      = (f + h) * (f + h) - (f + h) * (c * u') + (c * u') * (f + h) - (c * u') * (c * u') := by
          noncomm_ring
      _ = f + h := by rw [h_e_sq, hfh_cu', hcu'_fh, hcu'_sq]; abel
  have hL_inv2 : (f + h - c * u') * (f + h + c * u') = f + h := by
    calc (f + h - c * u') * (f + h + c * u')
      = (f + h) * (f + h) + (f + h) * (c * u') - (c * u') * (f + h) - (c * u') * (c * u') := by
          noncomm_ring
      _ = f + h := by rw [h_e_sq, hfh_cu', hcu'_fh, hcu'_sq]; abel
  have hM_inv1 : (u + v) * (u' + v') = f + h := by
    calc (u + v) * (u' + v') = u * u' + u * v' + v * u' + v * v' := by noncomm_ring
    _ = f + h := by rw [huu', huv', hvu', hvv']; abel
  have hM_inv2 : (u' + v') * (u + v) = f + h := by
    calc (u' + v') * (u + v) = u' * u + u' * v + v' * u + v' * v := by noncomm_ring
    _ = f + h := by rw [hu'u, hu'v, hv'u, hv'v]; abel
  have hM_absorb1 : (u + v) * (f + h) = u + v := by
    have huh_0 : u * h = 0 := by rw [← huf, mul_assoc, hfh, mul_zero]
    have hvf_0 : v * f = 0 := by rw [← hvh, mul_assoc, hhf, mul_zero]
    calc (u + v) * (f + h) = u * f + u * h + v * f + v * h := by noncomm_ring
    _ = u + v := by rw [huf, huh_0, hvf_0, hvh]; abel
  have hM_absorb2 : (u' + v') * (f + h) = u' + v' := by
    have hv'f_0 : v' * f = 0 := by rw [← hv'h, mul_assoc, hhf, mul_zero]
    calc (u' + v') * (f + h) = u' * f + u' * h + v' * f + v' * h := by noncomm_ring
    _ = u' + v' := by rw [hu'f, hu'h, hv'f_0, hv'h]; abel
  have hUU' : U * U' = f + h := by
    rw [hU_fac]
    simp only [U']
    calc
      ((f + h + c * u') * (u + v) * (f + h + u' * b)) * ((f + h - u' * b) * (u' + v') * (f + h - c * u'))
        = (f + h + c * u') * ((u + v) * ((f + h + u' * b) * (f + h - u' * b)) * (u' + v')) *
            (f + h - c * u') := by noncomm_ring
      _ = (f + h + c * u') * (((u + v) * (f + h)) * (u' + v')) * (f + h - c * u') := by rw [hR_inv1]
      _ = (f + h + c * u') * ((u + v) * (u' + v')) * (f + h - c * u') := by rw [hM_absorb1]
      _ = ((f + h + c * u') * (f + h)) * (f + h - c * u') := by rw [hM_inv1]
      _ = (f + h + c * u') * (f + h - c * u') := by
          rw [add_mul, h_e_sq, hcu'_fh]
      _ = f + h := hL_inv1
  have hU'U : U' * U = f + h := by
    rw [hU_fac]
    simp only [U']
    calc
      ((f + h - u' * b) * (u' + v') * (f + h - c * u')) * ((f + h + c * u') * (u + v) * (f + h + u' * b))
        = (f + h - u' * b) * ((u' + v') * ((f + h - c * u') * (f + h + c * u')) * (u + v)) *
            (f + h + u' * b) := by noncomm_ring
      _ = (f + h - u' * b) * (((u' + v') * (f + h)) * (u + v)) * (f + h + u' * b) := by rw [hL_inv2]
      _ = (f + h - u' * b) * ((u' + v') * (u + v)) * (f + h + u' * b) := by rw [hM_absorb2]
      _ = ((f + h - u' * b) * (f + h)) * (f + h + u' * b) := by rw [hM_inv2]
      _ = (f + h - u' * b) * (f + h + u' * b) := by
          rw [sub_mul, h_e_sq, hu'b_fh]
      _ = f + h := hR_inv2
  exact ⟨U, P, hU_c, hP_c, hP_id, hx_eq, U', hU'_c, hUU', hU'U⟩

private def listSum : List (Ideal Rᵐᵒᵖ) → Ideal Rᵐᵒᵖ
  | [] => ⊥
  | I :: L => I ⊔ listSum L

private lemma decomp_atom_list (L : List (Ideal Rᵐᵒᵖ)) (hL : ∀ I ∈ L, IsAtom I) :
    ∃ (e : R) (N : Ideal Rᵐᵒᵖ),
      e * e = e ∧
      IsCornerClean e ∧
      listSum L = Ideal.span ({op e} : Set Rᵐᵒᵖ) ⊔ N ∧
      (∀ z : R, memR z N → InJ z) ∧
      (∀ a z : R, memR a N → InJ z → a * z = 0) := by
  induction L with
  | nil =>
    refine ⟨0, ⊥, by simp, isCornerClean_zero, by simp [listSum], ?_, ?_⟩
    · intro z hz
      have hz0 : z = 0 := op_injective ((Submodule.mem_bot Rᵐᵒᵖ).1 (by exact hz))
      subst hz0; exact inJ_zero
    · intro a z ha _
      have ha0 : a = 0 := op_injective ((Submodule.mem_bot Rᵐᵒᵖ).1 (by exact ha))
      simp [ha0]
  | cons I L ih =>
    have hI : IsAtom I := hL I List.mem_cons_self
    have hL' : ∀ J ∈ L, IsAtom J := fun J hJ => hL J (List.mem_cons_of_mem I hJ)
    obtain ⟨f, N, hf, hcf, hB, hNJ, hNkill⟩ := ih hL'
    set J : Ideal Rᵐᵒᵖ := leftMulIdeal (1 - f) I
    have hsup_eq : I ⊔ listSum L = J ⊔ (Ideal.span ({op f} : Set Rᵐᵒᵖ) ⊔ N) := by
      rw [hB]
      apply le_antisymm
      · refine sup_le ?_ le_sup_right
        intro y hy
        set a : R := unop y
        have haI : memR a I := by simpa [memR, a] using hy
        have hdecomp : op a = op ((1 - f) * a) + op (f * a) := by
          rw [← op_add]
          congr 1
          noncomm_ring
        have h1 : op ((1 - f) * a) ∈ J := memR_leftMulIdeal haI
        have h2 : op (f * a) ∈ Ideal.span ({op f} : Set Rᵐᵒᵖ) :=
          (memR_span_iff f (f * a) hf).2 (by rw [← mul_assoc, hf])
        have hy' : y = op a := (op_unop y).symm
        rw [hy', hdecomp]
        exact Submodule.add_mem_sup h1 (Submodule.mem_sup_left h2)
      · refine sup_le ?_ (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_right le_sup_right))
        intro z hz
        rcases Submodule.mem_map.1 hz with ⟨y, hyI, rfl⟩
        set a : R := unop y
        have hdecomp : leftMulMap (1 - f) y = op a - op (f * a) := by
          simp only [leftMulMap, LinearMap.coe_mk, AddHom.coe_mk, a]
          rw [← op_sub]; congr 1; noncomm_ring
        rw [hdecomp]
        have h1 : op a ∈ I ⊔ (Ideal.span ({op f} : Set Rᵐᵒᵖ) ⊔ N) :=
          Submodule.mem_sup_left (by simpa [a] using hyI)
        have h2 : op (f * a) ∈ I ⊔ (Ideal.span ({op f} : Set Rᵐᵒᵖ) ⊔ N) :=
          Submodule.mem_sup_right (Submodule.mem_sup_left
            ((memR_span_iff f (f * a) hf).2 (by rw [← mul_assoc, hf])))
        exact Submodule.sub_mem _ h1 h2
    rcases leftMulIdeal_atom_or_bot (1 - f) hI with hJbot | hJatom
    · refine ⟨f, N, hf, hcf, ?_, hNJ, hNkill⟩
      rw [listSum, hsup_eq]
      dsimp only [J]
      rw [hJbot, bot_sup_eq]
    · rcases brauer hJatom with hJsq | ⟨g, hg, hgne, hJspan⟩
      · refine ⟨f, J ⊔ N, hf, hcf, ?_, ?_, ?_⟩
        · rw [listSum, hsup_eq, sup_left_comm]
        · intro z hz
          rcases Submodule.mem_sup.1 (by exact hz) with ⟨u, huJ, v, hvN, huv⟩
          have hz_eq : z = unop u + unop v := by
            have := congrArg unop huv; simpa using this.symm
          rw [hz_eq]
          exact inJ_add (inJ_of_sq_zero hJsq (by simpa [memR] using huJ))
            (hNJ (unop v) (by simpa [memR] using hvN))
        · intro a z ha hz
          rcases Submodule.mem_sup.1 (by exact ha) with ⟨u, huJ, v, hvN, huv⟩
          have ha_eq : a = unop u + unop v := by
            have := congrArg unop huv; simpa using this.symm
          rw [ha_eq, add_mul,
            atom_mul_inJ_eq_zero hJatom (by simpa [memR] using huJ) hz,
            hNkill (unop v) z (by simpa [memR] using hvN) hz,
            add_zero]
      · have hgJ : op g ∈ J := by dsimp only [J]; rw [hJspan]; exact Ideal.subset_span rfl
        rcases Submodule.mem_map.1 hgJ with ⟨y, _, hgy⟩
        have hfg : f * g = 0 := by
          have hg_eq : g = (1 - f) * unop y := op_injective (by simpa [leftMulMap] using hgy.symm)
          rw [hg_eq, ← mul_assoc]
          have : f * (1 - f) = 0 := by rw [mul_sub, mul_one, hf, sub_self]
          rw [this, zero_mul]
        set h : R := g * (1 - f)
        have hfh : f * h = 0 := by simp only [h, ← mul_assoc, hfg, zero_mul]
        have hhf : h * f = 0 := by
          simp only [h, mul_assoc]
          have : (1 - f) * f = 0 := by rw [sub_mul, one_mul, hf, sub_self]
          rw [this, mul_zero]
        have hh : h * h = h := by
          calc g * (1 - f) * (g * (1 - f))
            = g * (g - f * g) * (1 - f) := by noncomm_ring
            _ = g * g * (1 - f) := by rw [hfg, sub_zero]
            _ = g * (1 - f) := by rw [hg]
        have hne_h : h ≠ 0 := by
          intro h0
          have hgf : g * f = g := by
            have : g - g * f = 0 := by simpa [h, mul_sub] using h0
            exact (sub_eq_zero.1 this).symm
          have hg0 : g = 0 := by
            calc g = g * g := hg.symm
            _ = (g * f) * g := by rw [hgf]
            _ = g * (f * g) := by rw [mul_assoc]
            _ = 0 := by rw [hfg, mul_zero]
          exact hgne hg0
        have h_in_J : memR h J := by
          dsimp only [J]
          rw [hJspan]
          exact (memR_span_iff g h hg).2 (by simp only [h, ← mul_assoc, hg])
        have hspan_h : Ideal.span ({op h} : Set Rᵐᵒᵖ) = J := atom_eq_span hJatom h_in_J hne_h
        have hch : IsCornerClean h := isCornerClean_of_atom hh (hspan_h.symm ▸ hJatom)
        have he_id : (f + h) * (f + h) = f + h := by
          calc (f + h) * (f + h) = f * f + f * h + h * f + h * h := by noncomm_ring
          _ = f + h := by rw [hf, hfh, hhf, hh]; abel
        have hspan_fh : Ideal.span ({op (f + h)} : Set Rᵐᵒᵖ) =
            J ⊔ Ideal.span ({op f} : Set Rᵐᵒᵖ) := by
          rw [← hspan_h]
          apply le_antisymm
          · rw [Ideal.span_le, Set.singleton_subset_iff]
            have : op (f + h) = op h + op f := by rw [← op_add, add_comm]
            rw [this]
            exact Submodule.add_mem_sup (Ideal.subset_span rfl) (Ideal.subset_span rfl)
          · refine sup_le ?_ ?_
            · rw [Ideal.span_le, Set.singleton_subset_iff]
              exact (memR_span_iff (f + h) h he_id).2 (by rw [add_mul, hfh, hh, zero_add])
            · rw [Ideal.span_le, Set.singleton_subset_iff]
              exact (memR_span_iff (f + h) f he_id).2 (by rw [add_mul, hf, hhf, add_zero])
        refine ⟨f + h, N, he_id, isCornerClean_orth_add hf hh hfh hhf hcf hch, ?_, hNJ, hNkill⟩
        rw [listSum, hsup_eq, ← sup_assoc, hspan_fh]

private lemma mem_sSup_atoms_exists_list {y : Rᵐᵒᵖ}
    (hy : y ∈ sSup {I : Ideal Rᵐᵒᵖ | IsAtom I}) :
    ∃ L : List (Ideal Rᵐᵒᵖ), (∀ I ∈ L, IsAtom I) ∧ y ∈ listSum L := by
  classical
  rcases Submodule.mem_sSup_iff_exists_finset.1 hy with ⟨s, hs, hys⟩
  have hmem_list : ∀ (M : List (Ideal Rᵐᵒᵖ)) (I : Ideal Rᵐᵒᵖ), I ∈ M → I ≤ listSum M := by
    intro M I hI
    induction M with
    | nil => simp at hI
    | cons A t ih =>
      rw [listSum]
      rcases List.mem_cons.1 hI with rfl | ht
      · exact le_sup_left
      · exact le_sup_of_le_right (ih ht)
  refine ⟨s.toList, fun I hI => hs (Finset.mem_toList.1 hI), ?_⟩
  have hle : (⨆ I ∈ s, I) ≤ listSum s.toList :=
    iSup₂_le fun I hI => hmem_list s.toList I (Finset.mem_toList.2 hI)
  exact hle hys

private lemma listSum_append (L₁ L₂ : List (Ideal Rᵐᵒᵖ)) :
    listSum (L₁ ++ L₂) = listSum L₁ ⊔ listSum L₂ := by
  induction L₁ with
  | nil => simp [listSum]
  | cons I L ih => simp [listSum, ih, sup_assoc]

private lemma mem_leftMul_listSum (x : R) (L : List (Ideal Rᵐᵒᵖ)) {y : R} (hy : memR y (listSum L)) :
    memR (x * y) (listSum (L.map (leftMulIdeal x))) := by
  induction L generalizing y with
  | nil =>
    have hy0 : y = 0 := op_injective ((Submodule.mem_bot Rᵐᵒᵖ).1 (by exact hy))
    subst hy0; simp [memR, listSum]
  | cons I L ih =>
    change op y ∈ I ⊔ listSum L at hy
    rcases Submodule.mem_sup.1 hy with ⟨u, hu, v, hv, huv⟩
    have hy_eq : y = unop u + unop v := by
      have := congrArg unop huv; simpa using this.symm
    rw [hy_eq, mul_add]
    simp only [List.map_cons, listSum, memR, op_add]
    exact Submodule.add_mem_sup
      (memR_leftMulIdeal (by simpa [memR] using hu))
      (ih (by simpa [memR] using hv))

private lemma listSum_filter_ne_bot (L : List (Ideal Rᵐᵒᵖ)) [DecidablePred fun I : Ideal Rᵐᵒᵖ => I ≠ ⊥] :
    listSum (L.filter (fun I => decide (I ≠ ⊥))) = listSum L := by
  induction L with
  | nil => rfl
  | cons I L ih =>
    by_cases hI : I = ⊥
    · subst hI
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, listSum, bot_sup_eq]
      exact ih
    · simp only [List.filter_cons, ne_eq, hI, not_false_eq_true, decide_true, ↓reduceIte, listSum]
      rw [ih]

private lemma corner_clean_of_sq_sub_sq_zero {e' d' : R} (he' : e' * e' = e')
    (hd' : e' * d' * e' = d')
    (hz : (d' * d' - d') * (d' * d' - d') = 0) :
    ∃ v q : R, e' * v * e' = v ∧ e' * q * e' = q ∧ q * q = q ∧ d' = v + q ∧
      ∃ v' : R, e' * v' * e' = v' ∧ v * v' = e' ∧ v' * v = e' := by
  set z : R := d' * d' - d'
  have hd'_l : e' * d' = d' := by rw [← hd', ← mul_assoc, ← mul_assoc, he']
  have hd'_r : d' * e' = d' := by rw [← hd', mul_assoc, he']
  have hz_l : e' * z = z := by simp only [z, mul_sub, ← mul_assoc, hd'_l]
  have hz_r : z * e' = z := by simp only [z, sub_mul, mul_assoc, hd'_r]
  have hdz : d' * z = z * d' := by simp only [z]; noncomm_ring
  set f : R := d' + (e' - 2 * d') * z
  set q : R := e' - f
  set v : R := (2 * d' - e') * (e' - z)
  set v' : R := (e' + z) * (2 * d' - e') * (e' - 4 * z)
  have hf_l : e' * f = f := by
    simp only [f]
    calc e' * (d' + (e' - 2 * d') * z)
      = e' * d' + (e' * e' - 2 * (e' * d')) * z := by noncomm_ring
      _ = d' + (e' - 2 * d') * z := by rw [he', hd'_l]
  have hf_r : f * e' = f := by
    simp only [f]
    calc (d' + (e' - 2 * d') * z) * e'
      = d' * e' + (e' - 2 * d') * (z * e') := by noncomm_ring
      _ = d' + (e' - 2 * d') * z := by rw [hd'_r, hz_r]
  have hf_id : f * f = f := by
    have hz2 : z * z = 0 := hz
    have h1 : (e' - 2 * d') * z = z - 2 * (d' * z) := by
      calc (e' - 2 * d') * z = e' * z - 2 * (d' * z) := by noncomm_ring
      _ = z - 2 * (d' * z) := by rw [hz_l]
    have h2 : d' * (z - 2 * (d' * z)) = d' * z - 2 * (d' * d' * z) := by noncomm_ring
    have h3 : (z - 2 * (d' * z)) * d' = d' * z - 2 * (d' * d' * z) := by
      calc (z - 2 * (d' * z)) * d' = z * d' - 2 * (d' * (z * d')) := by noncomm_ring
      _ = d' * z - 2 * (d' * d' * z) := by rw [← hdz]; noncomm_ring
    have h4 : (z - 2 * (d' * z)) * (z - 2 * (d' * z)) = 0 := by
      calc (z - 2 * (d' * z)) * (z - 2 * (d' * z))
        = z * z - 2 * (z * d') * z - 2 * d' * (z * z) + 4 * d' * (z * d') * z := by noncomm_ring
        _ = z * z - 2 * (d' * z) * z - 2 * d' * (z * z) + 4 * d' * (d' * z) * z := by rw [← hdz]
        _ = z * z - 2 * d' * (z * z) - 2 * d' * (z * z) + 4 * d' * d' * (z * z) := by noncomm_ring
        _ = 0 := by rw [hz2]; noncomm_ring
    have h5 : d' * d' * z = d' * z := by
      have : (d' * d' - d') * z = 0 := hz2
      have : d' * d' * z - d' * z = 0 := by simpa [sub_mul] using this
      exact sub_eq_zero.1 this
    calc f * f = (d' + (z - 2 * (d' * z))) * (d' + (z - 2 * (d' * z))) := by simp only [f, h1]
      _ = d' * d' + d' * (z - 2 * (d' * z)) + (z - 2 * (d' * z)) * d' +
            (z - 2 * (d' * z)) * (z - 2 * (d' * z)) := by noncomm_ring
      _ = d' * d' + (d' * z - 2 * (d' * d' * z)) + (d' * z - 2 * (d' * d' * z)) + 0 := by
            rw [h2, h3, h4]
      _ = d' * d' + (d' * z - 2 * (d' * z)) + (d' * z - 2 * (d' * z)) := by rw [h5, add_zero]
      _ = d' + (d' * d' - d') - 2 * (d' * z) := by noncomm_ring
      _ = d' + (z - 2 * (d' * z)) := by simp only [z]; abel
      _ = f := by simp only [f, h1]
  have hq_c : e' * q * e' = q := by
    simp only [q]
    calc e' * (e' - f) * e' = e' * e' * e' - (e' * f) * e' := by noncomm_ring
    _ = e' - f := by rw [he', he', hf_l, hf_r]
  have hq_id : q * q = q := by
    simp only [q]
    calc (e' - f) * (e' - f) = e' * e' - e' * f - f * e' + f * f := by noncomm_ring
    _ = e' - f := by rw [he', hf_l, hf_r, hf_id]; abel
  have hd'_eq : d' = v + q := by
    simp only [v, q, f]
    symm
    calc (2 * d' - e') * (e' - z) + (e' - (d' + (e' - 2 * d') * z))
      = 2 * (d' * e') - e' * e' - 2 * (d' * z) + e' * z + e' - d' - e' * z + 2 * (d' * z) := by
          noncomm_ring
      _ = d' := by rw [hd'_r, he']; noncomm_ring
  have hv_c : e' * v * e' = v := by
    have hv_eq : v = d' - q := by rw [hd'_eq]; abel
    rw [hv_eq, mul_sub, sub_mul, hd', hq_c]
  have hv'_c : e' * v' * e' = v' := by
    have hL : e' * (e' + z) = e' + z := by rw [mul_add, he', hz_l]
    have hR : (e' - 4 * z) * e' = e' - 4 * z := by
      calc (e' - 4 * z) * e' = e' * e' - 4 * (z * e') := by noncomm_ring
      _ = e' - 4 * z := by rw [he', hz_r]
    simp only [v']
    rw [← mul_assoc, ← mul_assoc, hL, mul_assoc, mul_assoc, hR, ← mul_assoc]
  have hsq2d : (2 * d' - e') * (2 * d' - e') = e' + 4 * z := by
    calc (2 * d' - e') * (2 * d' - e')
      = 4 * (d' * d') - 2 * (d' * e') - 2 * (e' * d') + e' * e' := by noncomm_ring
      _ = e' + 4 * (d' * d' - d') := by rw [hd'_r, hd'_l, he']; noncomm_ring
      _ = e' + 4 * z := rfl
  have hcomm1 : (2 * d' - e') * z = z * (2 * d' - e') := by
    calc (2 * d' - e') * z = 2 * (d' * z) - e' * z := by noncomm_ring
    _ = 2 * (z * d') - z * e' := by rw [hdz, hz_l, hz_r]
    _ = z * (2 * d' - e') := by noncomm_ring
  have hinv_z1 : (e' - z) * (e' + z) = e' := by
    calc (e' - z) * (e' + z) = e' * e' + e' * z - z * e' - z * z := by noncomm_ring
    _ = e' := by rw [he', hz_l, hz_r, hz]; abel
  have hinv_z2 : (e' + z) * (e' - z) = e' := by
    calc (e' + z) * (e' - z) = e' * e' - e' * z + z * e' - z * z := by noncomm_ring
    _ = e' := by rw [he', hz_l, hz_r, hz]; abel
  have hinv_4z : (e' + 4 * z) * (e' - 4 * z) = e' := by
    calc (e' + 4 * z) * (e' - 4 * z)
      = e' * e' - 4 * (e' * z) + 4 * (z * e') - 16 * (z * z) := by noncomm_ring
      _ = e' := by rw [he', hz_l, hz_r, hz]; noncomm_ring
  have h2d_e' : (2 * d' - e') * e' = 2 * d' - e' := by
    calc (2 * d' - e') * e' = 2 * (d' * e') - e' * e' := by noncomm_ring
    _ = 2 * d' - e' := by rw [hd'_r, he']
  have he'_2d : e' * (2 * d' - e') = 2 * d' - e' := by
    calc e' * (2 * d' - e') = 2 * (e' * d') - e' * e' := by noncomm_ring
    _ = 2 * d' - e' := by rw [hd'_l, he']
  have hvv' : v * v' = e' := by
    simp only [v, v']
    calc
      ((2 * d' - e') * (e' - z)) * ((e' + z) * (2 * d' - e') * (e' - 4 * z))
        = (2 * d' - e') * ((e' - z) * (e' + z)) * (2 * d' - e') * (e' - 4 * z) := by noncomm_ring
      _ = ((2 * d' - e') * e') * (2 * d' - e') * (e' - 4 * z) := by rw [hinv_z1]
      _ = ((2 * d' - e') * (2 * d' - e')) * (e' - 4 * z) := by rw [h2d_e']
      _ = (e' + 4 * z) * (e' - 4 * z) := by rw [hsq2d]
      _ = e' := hinv_4z
  have hv'v : v' * v = e' := by
    simp only [v, v']
    have hcomm2 : (e' - 4 * z) * (2 * d' - e') = (2 * d' - e') * (e' - 4 * z) := by
      calc (e' - 4 * z) * (2 * d' - e')
        = e' * (2 * d' - e') - 4 * (z * (2 * d' - e')) := by noncomm_ring
        _ = (2 * d' - e') * e' - 4 * ((2 * d' - e') * z) := by rw [he'_2d, h2d_e', hcomm1]
        _ = (2 * d' - e') * (e' - 4 * z) := by noncomm_ring
    calc
      ((e' + z) * (2 * d' - e') * (e' - 4 * z)) * ((2 * d' - e') * (e' - z))
        = (e' + z) * ((2 * d' - e') * ((e' - 4 * z) * (2 * d' - e'))) * (e' - z) := by noncomm_ring
      _ = (e' + z) * (((2 * d' - e') * (2 * d' - e')) * (e' - 4 * z)) * (e' - z) := by
          rw [hcomm2]; noncomm_ring
      _ = (e' + z) * ((e' + 4 * z) * (e' - 4 * z)) * (e' - z) := by rw [hsq2d]
      _ = ((e' + z) * e') * (e' - z) := by rw [hinv_4z]
      _ = (e' + z) * (e' - z) := by
          have : (e' + z) * e' = e' + z := by rw [add_mul, he', hz_r]
          rw [this]
      _ = e' := hinv_z2
  exact ⟨v, q, hv_c, hq_c, hq_id, hd'_eq, v', hv'_c, hvv', hv'v⟩

private lemma clean_of_boolean_mod_socle
    (hbool : ∀ x : R, op (x * x - x) ∈ sSup {I : Ideal Rᵐᵒᵖ | IsAtom I})
    (x : R) : ∃ u e : R, IsUnit u ∧ e * e = e ∧ x = u + e := by
  classical
  obtain ⟨L₀, hL₀_atom, hx_in_L₀⟩ := mem_sSup_atoms_exists_list (hbool x)
  let L₁ : List (Ideal Rᵐᵒᵖ) := (L₀.map (leftMulIdeal x)).filter (fun I => decide (I ≠ ⊥))
  let L : List (Ideal Rᵐᵒᵖ) := L₀ ++ L₁
  have hL_atom : ∀ I ∈ L, IsAtom I := by
    intro I hI
    rcases List.mem_append.1 hI with h0 | h1
    · exact hL₀_atom I h0
    · rcases List.mem_filter.1 h1 with ⟨hmap, hne⟩
      rcases List.mem_map.1 hmap with ⟨J, hJL₀, rfl⟩
      have hne' : leftMulIdeal x J ≠ ⊥ := of_decide_eq_true hne
      exact (leftMulIdeal_atom_or_bot x (hL₀_atom J hJL₀)).resolve_left hne'
  set B : Ideal Rᵐᵒᵖ := listSum L
  have hxsq_in_B : memR (x * x - x) B := by
    change op (x * x - x) ∈ listSum (L₀ ++ L₁)
    rw [listSum_append]
    exact Submodule.mem_sup_left hx_in_L₀
  have hB_left_x : ∀ y : R, memR y B → memR (x * y) B := by
    intro y hy
    change op y ∈ listSum (L₀ ++ L₁) at hy
    rw [listSum_append] at hy
    rcases Submodule.mem_sup.1 hy with ⟨u, hu, v, hv, huv⟩
    have hy_eq : y = unop u + unop v := by
      have := congrArg unop huv; simpa using this.symm
    have hfilt : listSum L₁ = listSum (L₀.map (leftMulIdeal x)) := listSum_filter_ne_bot _
    have h1 : memR (x * unop u) B := by
      change op (x * unop u) ∈ listSum (L₀ ++ L₁)
      rw [listSum_append]
      refine Submodule.mem_sup_right ?_
      rw [hfilt]
      exact mem_leftMul_listSum x L₀ (by simpa [memR] using hu)
    have h2 : memR (x * unop v) B := by
      have hv' : memR (unop v) (listSum (L₀.map (leftMulIdeal x))) := by
        simpa [memR, hfilt] using hv
      have hstep : ∀ (M : List (Ideal Rᵐᵒᵖ)), listSum M ≤ listSum L₀ →
          ∀ z : R, memR z (listSum (M.map (leftMulIdeal x))) → memR (x * z) B := by
        intro M hMle z hz
        induction M generalizing z with
        | nil =>
          have hz0 : z = 0 := op_injective ((Submodule.mem_bot Rᵐᵒᵖ).1 (by exact hz))
          subst hz0; simp [memR]
        | cons I M ih =>
          change op z ∈ leftMulIdeal x I ⊔ listSum (M.map (leftMulIdeal x)) at hz
          rcases Submodule.mem_sup.1 hz with ⟨p, hp, q, hq, hpq⟩
          have hz_eq : z = unop p + unop q := by
            have := congrArg unop hpq; simpa using this.symm
          rw [hz_eq, mul_add]
          refine B.add_mem ?_ (ih ((le_sup_right : listSum M ≤ I ⊔ listSum M).trans hMle)
            (unop q) (by simpa [memR] using hq))
          rcases Submodule.mem_map.1 hp with ⟨w, hwI, hwp⟩
          have hp_eq : unop p = x * unop w := op_injective (by simpa [leftMulMap] using hwp.symm)
          have hxp : x * unop p = (x * x - x) * unop w + x * unop w := by
            rw [hp_eq]; noncomm_ring
          rw [hxp]
          have hterm1 : memR ((x * x - x) * unop w) B := memR_mul_right hxsq_in_B (unop w)
          have hterm2 : memR (x * unop w) B := by
            change op (x * unop w) ∈ listSum (L₀ ++ L₁)
            rw [listSum_append]
            refine Submodule.mem_sup_right ?_
            rw [hfilt]
            have hwL₀ : memR (unop w) (listSum L₀) :=
              hMle (Submodule.mem_sup_left (by simpa using hwI))
            exact mem_leftMul_listSum x L₀ hwL₀
          exact B.add_mem hterm1 hterm2
      exact hstep L₀ le_rfl (unop v) hv'
    rw [hy_eq, mul_add]
    exact B.add_mem h1 h2
  obtain ⟨e, N, he, hce, hB_eq, hNJ, hNkill⟩ := decomp_atom_list L hL_atom
  set e' : R := 1 - e
  have he' : e' * e' = e' := by
    simp only [e']
    calc (1 - e) * (1 - e) = 1 - 2 * e + e * e := by noncomm_ring
    _ = 1 - e := by rw [he]; noncomm_ring
  have hee' : e * e' = 0 := by simp only [e', mul_sub, mul_one, he, sub_self]
  have he'e : e' * e = 0 := by simp only [e', sub_mul, one_mul, he, sub_self]
  have hB_e'_sq : ∀ y₁ y₂ : R, memR y₁ B → memR y₂ B → (e' * y₁) * (e' * y₂) = 0 := by
    intro y₁ y₂ hy₁ hy₂
    have hsplit : ∀ y : R, memR y B → ∃ n : R, memR n N ∧ e' * y = e' * n := by
      intro y hy
      change op y ∈ listSum L at hy
      rw [hB_eq] at hy
      rcases Submodule.mem_sup.1 hy with ⟨u, hu, v, hv, huv⟩
      have hy_eq : y = unop u + unop v := by
        have := congrArg unop huv; simpa using this.symm
      have hu_eq : e * unop u = unop u := (memR_span_iff e (unop u) he).1 (by simpa [memR] using hu)
      refine ⟨unop v, by simpa [memR] using hv, ?_⟩
      rw [hy_eq, mul_add, ← hu_eq, ← mul_assoc, he'e, zero_mul, zero_add]
    obtain ⟨n₁, hn₁, he1⟩ := hsplit y₁ hy₁
    obtain ⟨n₂, hn₂, he2⟩ := hsplit y₂ hy₂
    rw [he1, he2]
    have hn1e' : memR (n₁ * e') N := memR_mul_right hn₁ e'
    have h0 : (n₁ * e') * n₂ = 0 := hNkill (n₁ * e') n₂ hn1e' (hNJ n₂ hn₂)
    calc (e' * n₁) * (e' * n₂) = e' * ((n₁ * e') * n₂) := by noncomm_ring
    _ = 0 := by rw [h0, mul_zero]
  set a : R := e * x * e
  set b : R := e * x * e'
  set c : R := e' * x * e
  set d : R := e' * x * e'
  have ha_corner : e * a * e = a := by simp only [a, mul_assoc, he]; rw [← mul_assoc e e, he]
  obtain ⟨u, p, hu_c, hp_c, hp_id, ha_eq, u', hu'_c, huu', hu'u⟩ := hce a ha_corner
  set d' : R := d - c * u' * b
  have hd'_corner : e' * d' * e' = d' := by
    have hd_c : e' * d * e' = d := by simp only [d, mul_assoc, he']; rw [← mul_assoc e' e', he']
    have hc_l : e' * c = c := by simp only [c, ← mul_assoc, he']
    have hb_r : b * e' = b := by simp only [b, mul_assoc, he']
    calc e' * (d - c * u' * b) * e'
      = e' * d * e' - (e' * c) * u' * (b * e') := by noncomm_ring
      _ = d - c * u' * b := by rw [hd_c, hc_l, hb_r]
  have he_in_B : memR e B := by
    change op e ∈ listSum L; rw [hB_eq]; exact Submodule.mem_sup_left (memR_span_self e)
  have hxe_in_B : memR (x * e) B := hB_left_x e he_in_B
  have hxe_r_in_B : ∀ r : R, memR (x * e * r) B := fun r => memR_mul_right hxe_in_B r
  have hd'_sq_sub_in : ∃ w : R, memR w B ∧ d' * d' - d' = e' * w := by
    set m : R := x * e * (u' * b)
    have hm_B : memR m B := hxe_r_in_B (u' * b)
    have hd'_eq : d' = d - e' * m := by
      simp only [d', c, m]; noncomm_ring
    have hd_sq_sub : d * d - d = e' * ((x * x - x) * e' - x * e * (x * e')) := by
      have hx_e' : e' * x * e' * (e' * x * e') = e' * x * (e' * x * e') := by
        simp only [mul_assoc]; rw [← mul_assoc e' e', he']
      calc d * d - d = e' * x * e' * (e' * x * e') - e' * x * e' := rfl
        _ = e' * x * ((1 - e) * x * e') - e' * x * e' := by rw [hx_e']
        _ = e' * ((x * x - x) * e' - x * e * (x * e')) := by noncomm_ring
    have hdm : d * (e' * m) = e' * (x * m - x * e * m) := by
      calc d * (e' * m) = e' * x * (e' * e') * m := by simp only [d]; noncomm_ring
        _ = e' * x * (1 - e) * m := by rw [he']
        _ = e' * (x * m - x * e * m) := by noncomm_ring
    have hmd : (e' * m) * d = e' * (m * d) := by noncomm_ring
    have hmm : (e' * m) * (e' * m) = 0 := hB_e'_sq m m hm_B hm_B
    set w : R := (x * x - x) * e' - x * e * (x * e') - (x * m - x * e * m) - m * d + m
    have hw_B : memR w B := by
      have h1 : memR ((x * x - x) * e') B := memR_mul_right hxsq_in_B e'
      have h2 : memR (x * e * (x * e')) B := hxe_r_in_B (x * e')
      have h3 : memR (x * m) B := hB_left_x m hm_B
      have h4 : memR (x * e * m) B := hxe_r_in_B m
      have h5 : memR (m * d) B := memR_mul_right hm_B d
      exact B.add_mem (B.sub_mem (B.sub_mem (B.sub_mem h1 h2) (B.sub_mem h3 h4)) h5) hm_B
    refine ⟨w, hw_B, ?_⟩
    rw [hd'_eq]
    calc (d - e' * m) * (d - e' * m) - (d - e' * m)
      = (d * d - d) - d * (e' * m) - (e' * m) * d + (e' * m) * (e' * m) + e' * m := by
          noncomm_ring
      _ = e' * ((x * x - x) * e' - x * e * (x * e')) - e' * (x * m - x * e * m) -
            e' * (m * d) + 0 + e' * m := by rw [hd_sq_sub, hdm, hmd, hmm]
      _ = e' * w := by simp only [w]; noncomm_ring
  obtain ⟨w, hw_B, hdw⟩ := hd'_sq_sub_in
  have hz_sq : (d' * d' - d') * (d' * d' - d') = 0 := by
    rw [hdw]
    exact hB_e'_sq w w hw_B hw_B
  obtain ⟨v, q, hv_c, hq_c, hq_id, hd'_eq, v', hv'_c, hvv', hv'v⟩ :=
    corner_clean_of_sq_sub_sq_zero he' hd'_corner hz_sq
  have he_add : e + e' = 1 := by simp only [e']; abel
  have huf : u * e = u := by rw [← hu_c, mul_assoc, he]
  have hfu : e * u = u := by rw [← hu_c, ← mul_assoc, ← mul_assoc, he]
  have hu'f : u' * e = u' := by rw [← hu'_c, mul_assoc, he]
  have hfu' : e * u' = u' := by rw [← hu'_c, ← mul_assoc, ← mul_assoc, he]
  have hvh : v * e' = v := by rw [← hv_c, mul_assoc, he']
  have hhv : e' * v = v := by rw [← hv_c, ← mul_assoc, ← mul_assoc, he']
  have hv'h : v' * e' = v' := by rw [← hv'_c, mul_assoc, he']
  have hhv' : e' * v' = v' := by rw [← hv'_c, ← mul_assoc, ← mul_assoc, he']
  have hpf : p * e = p := by rw [← hp_c, mul_assoc, he]
  have hfp : e * p = p := by rw [← hp_c, ← mul_assoc, ← mul_assoc, he]
  have hqh : q * e' = q := by rw [← hq_c, mul_assoc, he']
  have hhq : e' * q = q := by rw [← hq_c, ← mul_assoc, ← mul_assoc, he']
  have hfb : e * b = b := by simp only [b, ← mul_assoc, he]
  have hbh : b * e' = b := by simp only [b, mul_assoc, he']
  have hhc : e' * c = c := by simp only [c, ← mul_assoc, he']
  have hcf_r : c * e = c := by simp only [c, mul_assoc, he]
  have hpq : p * q = 0 := by rw [← hpf, ← hhq, mul_assoc p, ← mul_assoc e, hee', zero_mul, mul_zero]
  have hqp : q * p = 0 := by rw [← hqh, ← hfp, mul_assoc q, ← mul_assoc e', he'e, zero_mul, mul_zero]
  have huv' : u * v' = 0 := by rw [← huf, ← hhv', mul_assoc u, ← mul_assoc e, hee', zero_mul, mul_zero]
  have hv'u : v' * u = 0 := by rw [← hv'h, ← hfu, mul_assoc v', ← mul_assoc e', he'e, zero_mul, mul_zero]
  have hvu' : v * u' = 0 := by rw [← hvh, ← hfu', mul_assoc v, ← mul_assoc e', he'e, zero_mul, mul_zero]
  have hu'v : u' * v = 0 := by rw [← hu'f, ← hhv, mul_assoc u', ← mul_assoc e, hee', zero_mul, mul_zero]
  have hbu' : b * u' = 0 := by rw [← hbh, ← hfu', mul_assoc b, ← mul_assoc e', he'e, zero_mul, mul_zero]
  have hu'c : u' * c = 0 := by rw [← hu'f, ← hhc, mul_assoc u', ← mul_assoc e, hee', zero_mul, mul_zero]
  set E : R := p + q
  set U : R := u + b + c + (v + c * u' * b)
  set U' : R := (1 - u' * b) * (u' + v') * (1 - c * u')
  have hE_id : E * E = E := by
    calc (p + q) * (p + q) = p * p + p * q + q * p + q * q := by noncomm_ring
    _ = p + q := by rw [hp_id, hpq, hqp, hq_id]; abel
  have hx_eq : x = U + E := by
    have hx_decomp : x = a + b + c + d := by
      have : (e + e') * x * (e + e') = a + b + c + d := by simp only [a, b, c, d]; noncomm_ring
      rw [he_add, one_mul, mul_one] at this
      exact this
    have hd_eq : d = v + q + c * u' * b := by
      have : d - c * u' * b = v + q := hd'_eq
      calc d = (d - c * u' * b) + c * u' * b := by abel
      _ = v + q + c * u' * b := by rw [this]
    rw [hx_decomp, ha_eq, hd_eq]
    simp only [U, E]
    abel
  have hU_fac : U = (1 + c * u') * (u + v) * (1 + u' * b) := by
    have h1 : (1 + c * u') * (u + v) = u + v + c := by
      calc (1 + c * u') * (u + v)
        = u + v + c * (u' * u) + c * (u' * v) := by noncomm_ring
        _ = u + v + c * e + c * 0 := by rw [hu'u, hu'v]
        _ = u + v + c := by rw [hcf_r, mul_zero]; abel
    have huf_b : u * (u' * b) = b := by rw [← mul_assoc, huu', hfb]
    rw [h1]
    symm
    calc (u + v + c) * (1 + u' * b)
      = u + v + c + u * (u' * b) + (v * u') * b + c * u' * b := by noncomm_ring
      _ = u + v + c + b + 0 * b + c * u' * b := by rw [huf_b, hvu']
      _ = U := by simp only [U, zero_mul]; abel
  have hu'b_sq : (u' * b) * (u' * b) = 0 := by
    calc (u' * b) * (u' * b) = u' * (b * u') * b := by noncomm_ring
    _ = 0 := by rw [hbu', mul_zero, zero_mul]
  have hcu'_sq : (c * u') * (c * u') = 0 := by
    calc (c * u') * (c * u') = c * (u' * c) * u' := by noncomm_ring
    _ = 0 := by rw [hu'c, mul_zero, zero_mul]
  have hR1 : (1 + u' * b) * (1 - u' * b) = 1 := by
    calc (1 + u' * b) * (1 - u' * b) = 1 - (u' * b) * (u' * b) := by noncomm_ring
    _ = 1 := by rw [hu'b_sq, sub_zero]
  have hR2 : (1 - u' * b) * (1 + u' * b) = 1 := by
    calc (1 - u' * b) * (1 + u' * b) = 1 - (u' * b) * (u' * b) := by noncomm_ring
    _ = 1 := by rw [hu'b_sq, sub_zero]
  have hL1 : (1 + c * u') * (1 - c * u') = 1 := by
    calc (1 + c * u') * (1 - c * u') = 1 - (c * u') * (c * u') := by noncomm_ring
    _ = 1 := by rw [hcu'_sq, sub_zero]
  have hL2 : (1 - c * u') * (1 + c * u') = 1 := by
    calc (1 - c * u') * (1 + c * u') = 1 - (c * u') * (c * u') := by noncomm_ring
    _ = 1 := by rw [hcu'_sq, sub_zero]
  have hM1 : (u + v) * (u' + v') = 1 := by
    calc (u + v) * (u' + v') = u * u' + u * v' + v * u' + v * v' := by noncomm_ring
    _ = e + e' := by rw [huu', huv', hvu', hvv']; abel
    _ = 1 := he_add
  have hM2 : (u' + v') * (u + v) = 1 := by
    calc (u' + v') * (u + v) = u' * u + u' * v + v' * u + v' * v := by noncomm_ring
    _ = e + e' := by rw [hu'u, hu'v, hv'u, hv'v]; abel
    _ = 1 := he_add
  have hUU' : U * U' = 1 := by
    rw [hU_fac]; simp only [U']
    calc ((1 + c * u') * (u + v) * (1 + u' * b)) * ((1 - u' * b) * (u' + v') * (1 - c * u'))
      = (1 + c * u') * ((u + v) * ((1 + u' * b) * (1 - u' * b)) * (u' + v')) * (1 - c * u') := by
          noncomm_ring
      _ = (1 + c * u') * ((u + v) * (u' + v')) * (1 - c * u') := by rw [hR1, mul_one]
      _ = (1 + c * u') * (1 - c * u') := by rw [hM1, mul_one]
      _ = 1 := hL1
  have hU'U : U' * U = 1 := by
    rw [hU_fac]; simp only [U']
    calc ((1 - u' * b) * (u' + v') * (1 - c * u')) * ((1 + c * u') * (u + v) * (1 + u' * b))
      = (1 - u' * b) * ((u' + v') * ((1 - c * u') * (1 + c * u')) * (u + v)) * (1 + u' * b) := by
          noncomm_ring
      _ = (1 - u' * b) * ((u' + v') * (u + v)) * (1 + u' * b) := by rw [hL2, mul_one]
      _ = (1 - u' * b) * (1 + u' * b) := by rw [hM2, mul_one]
      _ = 1 := hR2
  exact ⟨U, E, ⟨⟨U, U', hUU', hU'U⟩, rfl⟩, hE_id, hx_eq⟩

end Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260353.main) := by
  rintro ⟨R, s, _hnoncomm, hnotclean, hbool⟩
  let _ : Ring R := s
  exact hnotclean (clean_of_boolean_mod_socle hbool)
