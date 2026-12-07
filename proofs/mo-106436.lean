import OMAStatements.S_mo_106436

universe u

open OMA.S_mo_106436

private def P (M : CrossedModule.{u}) : Prop :=
  (∀ a b : M.G ⧸ M.d.range, a * b = b * a) ∧
  (∀ (x : M.F), M.d x = 1 → ∀ g : M.G, M.act x g = x)

private lemma ker_comm (M : CrossedModule.{u}) {x : M.F} (hx : M.d x = 1) (f : M.F) :
    x * f = f * x := by
  have h := M.peiffer f x
  rw [hx, M.act_one] at h
  calc
    x * f = x * (x⁻¹ * f * x) := congrArg (fun t => x * t) h
    _ = f * x := by group

private lemma act_dF_ker (M : CrossedModule.{u}) {x : M.F} (hx : M.d x = 1) (f : M.F) :
    M.act x (M.d f) = x := by
  rw [M.peiffer x f]
  have hcomm : x * f = f * x := ker_comm M hx f
  calc
    f⁻¹ * x * f = f⁻¹ * (x * f) := by group
    _ = f⁻¹ * (f * x) := by rw [hcomm]
    _ = x := by group

private lemma quotient_comm {G : Type u} [Group G] {N : Subgroup G} [N.Normal]
    (hG : ∀ a b : G, a * b = b * a) :
    ∀ a b : G ⧸ N, a * b = b * a := by
  intro a b
  refine Quotient.inductionOn a ?_
  intro x
  refine Quotient.inductionOn b ?_
  intro y
  calc
    (QuotientGroup.mk x * QuotientGroup.mk y : G ⧸ N)
        = (QuotientGroup.mk (x * y) : G ⧸ N) := (QuotientGroup.mk_mul N x y).symm
    _ = (QuotientGroup.mk (y * x) : G ⧸ N) := by rw [hG x y]
    _ = (QuotientGroup.mk y * QuotientGroup.mk x : G ⧸ N) := QuotientGroup.mk_mul N y x

private lemma P_of_isQuasiAbelian {M : CrossedModule.{u}} (hM : IsQuasiAbelian M) :
    P M := by
  constructor
  · intro a b
    have hsurj : Function.Surjective (cokerMap (centerIncl M)) := hM.2.2
    rcases hsurj a with ⟨a', ha'⟩
    rcases hsurj b with ⟨b', hb'⟩
    rw [← ha', ← hb']
    have hDom : ∀ x y : (centerCrossedModule M).G ⧸ (centerCrossedModule M).d.range,
        x * y = y * x := by
      apply quotient_comm
      intro x y
      apply Subtype.ext
      exact (x.2.1 y.1).symm
    calc
      cokerMap (centerIncl M) a' * cokerMap (centerIncl M) b'
          = cokerMap (centerIncl M) (a' * b') :=
              (map_mul (cokerMap (centerIncl M)) a' b').symm
      _ = cokerMap (centerIncl M) (b' * a') := by rw [hDom a' b']
      _ = cokerMap (centerIncl M) b' * cokerMap (centerIncl M) a' :=
              map_mul (cokerMap (centerIncl M)) b' a'
  · intro x hx g
    have hsurj : Function.Surjective (kerMap (centerIncl M)) := hM.1.2
    let xk : M.d.ker := ⟨x, hx⟩
    rcases hsurj xk with ⟨y, hy⟩
    have hyval : y.1.1 = x := by
      have h := congrArg (fun z : M.d.ker => z.1) hy
      exact h
    have hyZ : ∀ g : M.G, M.act y.1.1 g = y.1.1 := fun g => y.1.2 g
    rw [← hyval]
    exact hyZ g

private lemma P_push {M₁ M₂ : CrossedModule.{u}} (φ : Hom M₁ M₂) (hφ : IsQuasiIso φ)
    (h₁ : P M₁) : P M₂ := by
  constructor
  · intro a b
    rcases hφ.2.2 a with ⟨a', ha'⟩
    rcases hφ.2.2 b with ⟨b', hb'⟩
    rw [← ha', ← hb']
    calc
      cokerMap φ a' * cokerMap φ b' = cokerMap φ (a' * b') :=
        (map_mul (cokerMap φ) a' b').symm
      _ = cokerMap φ (b' * a') := by rw [h₁.1 a' b']
      _ = cokerMap φ b' * cokerMap φ a' := map_mul (cokerMap φ) b' a'
  · intro y hy h
    rcases hφ.1.2 ⟨y, hy⟩ with ⟨xk, hxk⟩
    have hxval : φ.toFunF xk.1 = y := by
      have h := congrArg (fun z : M₂.d.ker => z.1) hxk
      exact h
    have hxker : M₁.d xk.1 = 1 := xk.2
    rcases hφ.2.2 (QuotientGroup.mk h : M₂.G ⧸ M₂.d.range) with ⟨qg, hqg⟩
    let g : M₁.G := Quotient.out qg
    have hqg_mk : (QuotientGroup.mk g : M₁.G ⧸ M₁.d.range) = qg := Quotient.out_eq qg
    have hc : (QuotientGroup.mk (φ.toFunG g) : M₂.G ⧸ M₂.d.range) =
        QuotientGroup.mk h := by
      calc
        (QuotientGroup.mk (φ.toFunG g) : M₂.G ⧸ M₂.d.range)
            = cokerMap φ (QuotientGroup.mk g) := by simp [cokerMap]
        _ = cokerMap φ qg := by rw [hqg_mk]
        _ = QuotientGroup.mk h := hqg
    have hrel : (φ.toFunG g)⁻¹ * h ∈ M₂.d.range :=
      (QuotientGroup.leftRel_apply).mp (Quotient.exact hc)
    rcases hrel with ⟨f, hf⟩
    have hh : h = φ.toFunG g * M₂.d f := by
      calc
        h = (φ.toFunG g) * ((φ.toFunG g)⁻¹ * h) := by group
        _ = φ.toFunG g * M₂.d f := by rw [hf]
    have hact : M₂.act y (φ.toFunG g) = y := by
      rw [← hxval]
      calc
        M₂.act (φ.toFunF xk.1) (φ.toFunG g) = φ.toFunF (M₁.act xk.1 g) :=
          (φ.equivariant xk.1 g).symm
        _ = φ.toFunF xk.1 := by rw [h₁.2 xk.1 hxker g]
    rw [hh, ← M₂.act_mul, hact]
    exact act_dF_ker M₂ hy f

private lemma P_pull {M₁ M₂ : CrossedModule.{u}} (φ : Hom M₁ M₂) (hφ : IsQuasiIso φ)
    (h₂ : P M₂) : P M₁ := by
  constructor
  · intro a b
    apply hφ.2.1
    calc
      cokerMap φ (a * b) = cokerMap φ a * cokerMap φ b :=
        map_mul (cokerMap φ) a b
      _ = cokerMap φ b * cokerMap φ a := h₂.1 _ _
      _ = cokerMap φ (b * a) := (map_mul (cokerMap φ) b a).symm
  · intro x hx g
    have hy : M₁.d (M₁.act x g) = 1 := by
      rw [M₁.d_act, hx]
      group
    have hker : kerMap φ ⟨M₁.act x g, hy⟩ = kerMap φ ⟨x, hx⟩ := by
      apply Subtype.ext
      change φ.toFunF (M₁.act x g) = φ.toFunF x
      calc
        φ.toFunF (M₁.act x g) = M₂.act (φ.toFunF x) (φ.toFunG g) :=
          φ.equivariant x g
        _ = φ.toFunF x := by
          have hdx : M₂.d (φ.toFunF x) = 1 := by rw [← φ.comm x, hx, map_one]
          exact h₂.2 (φ.toFunF x) hdx (φ.toFunG g)
    exact congrArg Subtype.val (hφ.1.1 hker)

private lemma P_iff_of_eqvGen {M₁ M₂ : CrossedModule.{u}}
    (h : QuasiIsoRelated M₁ M₂) : P M₁ ↔ P M₂ := by
  induction h with
  | rel a b hrel =>
      rcases hrel with ⟨⟨φ, hφ⟩⟩
      exact ⟨P_push φ hφ, P_pull φ hφ⟩
  | refl a => exact Iff.rfl
  | symm a b h ih => exact ih.symm
  | trans a b c h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem OMA.solution : type_of% @OMA.S_mo_106436.main := by
  intro M₁ M₂ hrel hq
  have hP₂ : P M₂ := P_of_isQuasiAbelian hq
  have hP₁ : P M₁ := (P_iff_of_eqvGen hrel).mpr hP₂
  constructor
  · exact hP₁.1
  · intro q x
    refine Quotient.inductionOn q ?_
    intro g
    apply Subtype.ext
    simpa [pi1Act] using hP₁.2 x.1 x.2 g
