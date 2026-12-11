import OMAStatements.S_mo_196264

open OMA.S_mo_196264

private lemma coord_spec {G : Type*} [CommGroup G] {T : Type*} [MulAction G T]
    (hT : ∀ y z : T, ∃! g : G, g • y = z) (y z : T) :
    coordinate hT y z • y = z :=
  (Classical.choose_spec (hT y z)).1

private lemma coord_eq {G : Type*} [CommGroup G] {T : Type*} [MulAction G T]
    (hT : ∀ y z : T, ∃! g : G, g • y = z) {y z : T} {g : G} (hg : g • y = z) :
    coordinate hT y z = g :=
  ((Classical.choose_spec (hT y z)).2 g hg).symm

private lemma coord_self {G : Type*} [CommGroup G] {T : Type*} [MulAction G T]
    (hT : ∀ y z : T, ∃! g : G, g • y = z) (y : T) :
    coordinate hT y y = 1 :=
  coord_eq hT (one_smul G y)

theorem OMA.solution : type_of% @OMA.S_mo_196264.main := by
  intro G _ T _ Γ _ _ _ hT
  have h_indep : ∀ y z : T, ∀ σ : Γ,
      coordinate hT y (σ • y) = coordinate hT z (σ • z) := by
    intro y z σ
    let g := coordinate hT y (σ • y)
    let h := coordinate hT y z
    have hg : g • y = σ • y := coord_spec hT y (σ • y)
    have hh : h • y = z := coord_spec hT y z
    symm
    apply coord_eq hT
    calc
      g • z = g • (h • y) := by rw [hh]
      _ = (g * h) • y := by rw [mul_smul]
      _ = (h * g) • y := by rw [mul_comm]
      _ = h • (g • y) := by rw [mul_smul]
      _ = h • (σ • y) := by rw [hg]
      _ = σ • (h • y) := (smul_comm σ h y).symm
      _ = σ • z := by rw [hh]
  refine ⟨?_, h_indep, ?_⟩
  · intro y σ
    rw [coord_self, coord_self, inv_one, mul_one]
  · intro y
    refine ⟨{
      toFun := fun σ => coordinate hT y (σ • y)
      map_one' := by
        rw [one_smul]
        exact coord_self hT y
      map_mul' := fun σ τ => by
        apply coord_eq hT
        rw [mul_smul, mul_smul]
        rw [coord_spec hT y (τ • y)]
        rw [h_indep y (τ • y) σ]
        exact coord_spec hT (τ • y) (σ • (τ • y))
    }, fun σ => rfl⟩
