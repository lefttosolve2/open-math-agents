import OMAStatements.S_mo_506166

namespace OMA.X_mo_506166
open OMA.S_mo_506166

universe w

abbrev G := ℤ × ℤ × ℤ × ℤ

def P (g : G) : Prop :=
  (g.1 = 0 ∧ 0 ≤ g.2.1 ∧ 0 ≤ g.2.2.1 ∧ g.2.2.2 = 0) ∨
  (g.1 = 1 ∧ (g.2.2.2 = 0 ∨ g.2.2.2 = 1) ∧ (1 ≤ g.2.2.1 ∨ 0 ≤ g.2.1)) ∨
  2 ≤ g.1

theorem P_add {g h : G} (hg : P g) (hh : P h) : P (g + h) := by
  obtain ⟨i, j, k, l⟩ := g
  obtain ⟨i', j', k', l'⟩ := h
  simp only [P, Prod.mk_add_mk] at *
  omega

theorem P_zero : P 0 := by
  show P ((0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ))
  left; exact ⟨rfl, le_rfl, le_rfl, rfl⟩

abbrev K := ULift.{w} (ZMod 2)
abbrev Amb := AddMonoidAlgebra K G

example : IsDomain Amb := inferInstance

def Rs : Subring Amb where
  carrier := {f | ∀ g ∈ f.coeff.support, P g}
  mul_mem' := by
    classical
    intro f g hf hg x hx
    have := AddMonoidAlgebra.support_coeff_mul_subset f g hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 this
    exact P_add (hf a ha) (hg b hb)
  one_mem' := by
    intro x hx
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hx
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx)]
    exact P_zero
  add_mem' := by
    classical
    intro f g hf hg x hx
    rw [AddMonoidAlgebra.coeff_add] at hx
    rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
    · exact hf x h
    · exact hg x h
  zero_mem' := by intro x hx; simp at hx
  neg_mem' := by
    intro f hf x hx
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.support_neg] at hx
    exact hf x hx

noncomputable def mono (g : G) (c : K) (h : P g) : Rs := ⟨AddMonoidAlgebra.single g c, by
  intro x hx
  rw [AddMonoidAlgebra.coeff_single] at hx
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx)]
  exact h⟩

theorem mono_mul (g h : G) (c d : K) (hg : P g) (hh : P h) :
    mono g c hg * mono h d hh = mono (g + h) (c * d) (P_add hg hh) := by
  apply Subtype.ext
  show AddMonoidAlgebra.single g c * AddMonoidAlgebra.single h d = AddMonoidAlgebra.single (g + h) (c * d)
  rw [AddMonoidAlgebra.single_mul_single]

abbrev gA : G := (0, 0, 1, 0)
abbrev gB : G := (0, 1, 0, 0)
theorem PA : P gA := by left; exact ⟨rfl, le_rfl, zero_le_one, rfl⟩
theorem PB : P gB := by left; exact ⟨rfl, zero_le_one, le_rfl, rfl⟩

noncomputable def ea : Rs := mono gA 1 PA
noncomputable def eb : Rs := mono gB 1 PB

theorem P_dec (m : G) (hm : P m) (h0 : m ≠ 0) : P (m - gA) ∨ P (m - gB) := by
  obtain ⟨i, j, k, l⟩ := m
  have h0' : ¬ (i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0) := by
    rintro ⟨rfl, rfl, rfl, rfl⟩; exact h0 rfl
  simp only [P, gA, gB, Prod.mk_sub_mk] at *
  omega

theorem coeff_eq_zero_of_not (f : Rs) (m : G) (hm : ¬ P m) : (f : Amb).coeff m = 0 := by
  by_contra h
  exact hm (f.2 m (Finsupp.mem_support_iff.2 h))

theorem coeff_span_ab (z : Rs) (hz : z ∈ Ideal.span {ea * eb}) (m : G) (hm : ¬ P (m - (gA + gB))) :
    (z : Amb).coeff m = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  have e : ((c * (ea * eb) : Rs) : Amb) = (c : Amb) * AddMonoidAlgebra.single (gA + gB) 1 := by
    show (c : Amb) * (AddMonoidAlgebra.single gA 1 * AddMonoidAlgebra.single gB 1) = _
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
  rw [e, AddMonoidAlgebra.coeff_mul_single_apply, coeff_eq_zero_of_not c _ (by simpa [sub_eq_add_neg] using hm), zero_mul]

abbrev x0 : G := (1, 0, 1, 0)
abbrev x1 : G := (1, 0, 1, 1)
theorem Px0 : P x0 := by right; left; refine ⟨rfl, Or.inl rfl, Or.inl le_rfl⟩
theorem Px1 : P x1 := by right; left; refine ⟨rfl, Or.inr rfl, Or.inl le_rfl⟩
theorem nP0 : ¬ P (x0 - (gA + gB)) := by
  simp only [P, x0, gA, gB, Prod.mk_add_mk, Prod.mk_sub_mk]; omega
theorem nP1 : ¬ P (x1 - (gA + gB)) := by
  simp only [P, x1, gA, gB, Prod.mk_add_mk, Prod.mk_sub_mk]; omega

noncomputable def t0 : Rs := mono x0 1 Px0
noncomputable def t1 : Rs := mono x1 1 Px1

theorem t0_mem : t0 ∈ Ideal.span {ea} ⊓ Ideal.span {eb} := by
  refine ⟨Ideal.mem_span_singleton'.2 ⟨mono (1, 0, 0, 0) 1 (by simp only [P]; norm_num), ?_⟩,
    Ideal.mem_span_singleton'.2 ⟨mono (1, -1, 1, 0) 1 (by simp only [P]; norm_num), ?_⟩⟩
  · rw [ea, mono_mul]; apply Subtype.ext; simp [t0, mono]
  · rw [eb, mono_mul]; apply Subtype.ext; simp [t0, mono]

theorem t1_mem : t1 ∈ Ideal.span {ea} ⊓ Ideal.span {eb} := by
  refine ⟨Ideal.mem_span_singleton'.2 ⟨mono (1, 0, 0, 1) 1 (by simp only [P]; norm_num), ?_⟩,
    Ideal.mem_span_singleton'.2 ⟨mono (1, -1, 1, 1) 1 (by simp only [P]; norm_num), ?_⟩⟩
  · rw [ea, mono_mul]; apply Subtype.ext; simp [t1, mono]
  · rw [eb, mono_mul]; apply Subtype.ext; simp [t1, mono]

theorem c00 : (t0 : Amb).coeff x0 = 1 := by
  simp [t0, mono, AddMonoidAlgebra.coeff_single]
theorem c01 : (t0 : Amb).coeff x1 = 0 := by
  simp [t0, mono, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
theorem c10 : (t1 : Amb).coeff x0 = 0 := by
  simp [t1, mono, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
theorem c11 : (t1 : Amb).coeff x1 = 1 := by
  simp [t1, mono, AddMonoidAlgebra.coeff_single]

theorem mono_zero (g : G) (h : P g) : mono g 0 h = 0 := by
  apply Subtype.ext; simp [mono]

theorem mono_add (g : G) (c d : K) (h : P g) : mono g (c + d) h = mono g c h + mono g d h := by
  apply Subtype.ext; simp [mono, AddMonoidAlgebra.single_add]

theorem mono_mem (m : G) (r : K) (hm : P m) :
    mono m r hm - mono 0 ((AddMonoidAlgebra.single m r : Amb).coeff 0) P_zero ∈
      Ideal.span {ea} ⊔ Ideal.span {eb} := by
  classical
  by_cases h0 : m = 0
  · subst h0
    have : (AddMonoidAlgebra.single (0:G) r : Amb).coeff 0 = r := by simp [AddMonoidAlgebra.coeff_single]
    rw [this, sub_self]; exact Submodule.zero_mem _
  · have : (AddMonoidAlgebra.single m r : Amb).coeff 0 = 0 := by
      simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, h0]
    rw [this, mono_zero, sub_zero]
    rcases P_dec m hm h0 with h | h
    · have e : mono m r hm = mono (m - gA) r h * ea := by
        rw [ea, mono_mul]; apply Subtype.ext; simp [mono]
      rw [e]
      exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    · have e : mono m r hm = mono (m - gB) r h * eb := by
        rw [eb, mono_mul]; apply Subtype.ext; simp [mono]
      rw [e]
      exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem reduce (f : Rs.{w}) : f - mono 0 ((f : Amb).coeff 0) P_zero ∈ Ideal.span {ea} ⊔ Ideal.span {eb} := by
  classical
  obtain ⟨x, hx⟩ := f
  induction x using AddMonoidAlgebra.induction with
  | zero =>
    have : (⟨0, hx⟩ : Rs.{w}) = 0 := rfl
    simp only [this, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mono_zero, sub_zero]
    exact Submodule.zero_mem _
  | single_add m r x hm hr ih =>
    have hc : ∀ g, (AddMonoidAlgebra.single m r + x).coeff g = Finsupp.single m r g + x.coeff g := by
      intro g; rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply]
    have hxm : x.coeff m = 0 := Finsupp.notMem_support_iff.1 hm
    have hPm : P m := hx m (Finsupp.mem_support_iff.2 (by rw [hc, hxm, Finsupp.single_eq_same, add_zero]; exact hr))
    have hxx : x ∈ Rs := by
      intro g hg
      have hgm : g ≠ m := fun e => hm (e ▸ hg)
      apply hx g
      rw [Finsupp.mem_support_iff, hc, Finsupp.single_eq_of_ne' hgm.symm, zero_add]
      exact Finsupp.mem_support_iff.1 hg
    have e1 : (⟨AddMonoidAlgebra.single m r + x, hx⟩ : Rs) = mono m r hPm + ⟨x, hxx⟩ := rfl
    have e2 : (AddMonoidAlgebra.single m r + x).coeff 0 = (AddMonoidAlgebra.single m r : Amb).coeff 0 + x.coeff 0 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    show (⟨AddMonoidAlgebra.single m r + x, hx⟩ : Rs) - mono 0 ((AddMonoidAlgebra.single m r + x).coeff 0) P_zero ∈ _
    rw [e1, e2, mono_add]
    have := add_mem (mono_mem m r hPm) (ih hxx)
    convert this using 1
    simp only [Subtype.coe_mk]
    abel

theorem quot_eq {u v : ↥(Ideal.span {ea} ⊓ Ideal.span {eb} : Ideal Rs.{w})}
    (h : Submodule.Quotient.mk (p := Submodule.comap (Ideal.span {ea} ⊓ Ideal.span {eb} : Ideal Rs.{w}).subtype
      (Ideal.span {ea * eb})) u = Submodule.Quotient.mk v) :
    ((u : Rs) : Amb).coeff x0 = ((v : Rs) : Amb).coeff x0 ∧
      ((u : Rs) : Amb).coeff x1 = ((v : Rs) : Amb).coeff x1 := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap] at h
  have h0 := coeff_span_ab _ h x0 nP0
  have h1 := coeff_span_ab _ h x1 nP1
  simp only [Submodule.subtype_apply, Submodule.coe_sub, AddSubgroupClass.coe_sub, AddMonoidAlgebra.coeff_sub,
    Finsupp.coe_sub, Pi.sub_apply] at h0 h1
  exact ⟨sub_eq_zero.1 h0, sub_eq_zero.1 h1⟩

theorem X_main : ¬ (type_of% @OMA.S_mo_506166.main.{w}) := by
  intro h
  have ha : ea ≠ 0 := by
    intro e; have := congrArg (fun z : Rs => (z : Amb).coeff gA) e
    simp [ea, mono, AddMonoidAlgebra.coeff_single] at this
  have hb : eb ≠ 0 := by
    intro e; have := congrArg (fun z : Rs => (z : Amb).coeff gB) e
    simp [eb, mono, AddMonoidAlgebra.coeff_single] at this
  have H := h Rs ea eb ha hb
  dsimp only at H
  rw [Ideal.span_singleton_mul_span_singleton] at H
  let q := fun u : ↥(Ideal.span {ea} ⊓ Ideal.span {eb} : Ideal Rs.{w}) =>
    Submodule.Quotient.mk (p := Submodule.comap (Ideal.span {ea} ⊓ Ideal.span {eb} : Ideal Rs.{w}).subtype
      (Ideal.span {ea * eb})) u
  let v : ULift.{w} (Fin 3) → _ := fun i => ![q 0, q ⟨t0, t0_mem⟩, q ⟨t1, t1_mem⟩] i.down
  have hinj : Function.Injective v := by
    rintro ⟨i⟩ ⟨j⟩ hij
    simp only [v] at hij
    congr 1
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso
         have hq := quot_eq hij
         simp [c00, c01, c10, c11] at hq)
  have h3 := Cardinal.mk_le_of_injective hinj
  let φ : K → Rs ⧸ (Ideal.span {ea} ⊔ Ideal.span {eb}) := fun c => Ideal.Quotient.mk _ (mono 0 c P_zero)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨(f : Amb).coeff 0, ?_⟩
    apply Ideal.Quotient.eq.2
    rw [← neg_sub]
    exact neg_mem (reduce f)
  have h2 := Cardinal.mk_le_of_surjective hsurj
  have := h3.trans (H.trans h2)
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_ulift, Fintype.card_ulift, Fintype.card_fin,
    ZMod.card] at this
  norm_num at this

end OMA.X_mo_506166

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506166.main) := OMA.X_mo_506166.X_main
