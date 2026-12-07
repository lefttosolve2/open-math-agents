import OMAStatements.S_mo_299260

open OMA.S_mo_299260

private lemma twist_apply {H L : Type*} [Group H] [Group L] (a : L) (f : H →* L) (h : H) :
    twist a f h = a * f h * a⁻¹ := by
  show (MulAut.conj a) (f h) = a * f h * a⁻¹
  rw [MulAut.conj_apply]

private lemma twist_eq_iff {H L : Type*} [Group H] [Group L] (a : L) (f : H →* L) :
    twist a f = f ↔ a ∈ Subgroup.centralizer (Set.range f) := by
  constructor
  · intro h
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rcases hy with ⟨x, rfl⟩
    have hx : twist a f x = f x := by rw [h]
    rw [twist_apply] at hx
    have key : a * f x = f x * a := by
      calc a * f x = (a * f x * a⁻¹) * a := by group
        _ = f x * a := by rw [hx]
    first
      | exact key
      | exact key.symm
  · intro h
    apply MonoidHom.ext
    intro x
    rw [twist_apply]
    have hraw := Subgroup.mem_centralizer_iff.mp h (f x) ⟨x, rfl⟩
    have h1 : a * f x = f x * a := by
      first
        | exact hraw
        | exact hraw.symm
    calc a * f x * a⁻¹ = (f x * a) * a⁻¹ := by rw [h1]
      _ = f x := by group

private lemma twist_twist {H L : Type*} [Group H] [Group L] (g a : L) (f : H →* L) :
    twist g (twist a f) = twist (g * a) f := by
  apply MonoidHom.ext
  intro h
  simp only [twist_apply]
  group

private lemma twist_eq_twist_iff {H L : Type*} [Group H] [Group L] (a b : L) (f : H →* L) :
    twist a f = twist b f ↔ b⁻¹ * a ∈ Subgroup.centralizer (Set.range f) := by
  constructor
  · intro h
    have h' : twist (b⁻¹ * a) f = f := by
      calc twist (b⁻¹ * a) f = twist b⁻¹ (twist a f) := by rw [twist_twist]
        _ = twist b⁻¹ (twist b f) := by rw [h]
        _ = f := by
          rw [twist_twist, show b⁻¹ * b = 1 by group]
          ext x
          rw [twist_apply]
          simp
    exact (twist_eq_iff (b⁻¹ * a) f).1 h'
  · intro h
    have h' : twist (b⁻¹ * a) f = f := (twist_eq_iff (b⁻¹ * a) f).2 h
    calc twist a f = twist b (twist (b⁻¹ * a) f) := by
          rw [twist_twist, show b * (b⁻¹ * a) = a by group]
      _ = twist b f := by rw [h']

theorem OMA.solution : type_of% @OMA.S_mo_299260.main := by
  intro H L _ _ _ G f
  constructor
  · apply Set.ext
    intro g
    simp only [Set.mem_setOf_eq]
    exact twist_eq_iff (g : L) f
  · intro a b _ _
    constructor
    · rintro ⟨g, hg⟩
      have hg' : twist ((g : L) * a) f = twist b f := by
        rw [← twist_twist]; exact hg
      have hmem : b⁻¹ * ((g : L) * a) ∈ Subgroup.centralizer (Set.range f) :=
        (twist_eq_twist_iff ((g : L) * a) b f).1 hg'
      refine ⟨g, ⟨(b⁻¹ * ((g : L) * a))⁻¹, Subgroup.inv_mem _ hmem⟩, ?_⟩
      show b = (g : L) * a * (b⁻¹ * ((g : L) * a))⁻¹
      group
    · rintro ⟨g, c, hbc⟩
      refine ⟨g, ?_⟩
      rw [twist_twist]
      refine (twist_eq_twist_iff ((g : L) * a) b f).2 ?_
      have h : b⁻¹ * ((g : L) * a) = (c : L)⁻¹ := by
        rw [hbc]; group
      rw [h]
      exact Subgroup.inv_mem _ c.property
