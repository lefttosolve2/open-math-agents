import OMAStatements.S_mo_280136

namespace OMA.P_mo_280136

private lemma add_sub_reorder {T : Type} [AddCommGroup T] (a b c d e f : T) :
    (a + b + c) - (d + (e + f)) = (a - d) + (b - e) + (c - f) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add]
  calc
    a + b + c + (-d + (-e + -f))
        = (a + b + c + -d) + (-e + -f) := (add_assoc _ _ _).symm
    _ = (a + -d + b + c) + (-e + -f) := by
        rw [add_assoc (a + b) c (-d), add_comm c (-d), ← add_assoc (a + b) (-d) c,
          add_assoc a b (-d), add_comm b (-d), ← add_assoc a (-d) b]
    _ = ((a + -d + b + c) + -e) + -f := (add_assoc _ _ _).symm
    _ = (a + -d + (b + -e) + c) + -f := by
        rw [add_assoc (a + -d + b) c (-e), add_comm c (-e), ← add_assoc (a + -d + b) (-e) c,
          add_assoc (a + -d) b (-e)]
    _ = (a + -d) + (b + -e) + (c + -f) := by rw [add_assoc]

private lemma part1
    (k M Y : Type) [CommRing k] [AddCommGroup M] [AddCommGroup Y] [Module k M] [Module k Y]
    (dM : M →ₗ[k] M) (dY : Y →ₗ[k] Y)
    (hdM2 : ∀ m, dM (dM m) = 0)
    (hdY2 : ∀ y, dY (dY y) = 0) :
    let D : ℤ → (M →ₗ[k] Y) → (M → Y) :=
      fun σ f m => dY (f m) - σ • f (dM m)
    (∀ (σ : ℤ) (f : M →ₗ[k] Y) (m : M),
      dY (D σ f m) - (-σ) • D σ f (dM m) = 0) ∧
    (∀ f : M →ₗ[k] Y, (∀ m, D 1 f m = 0) ↔ (∀ m, dY (f m) = f (dM m))) ∧
    (∀ f g h : M →ₗ[k] Y,
      (∀ m, f m - g m = D (-1) h m) ↔ (∀ m, f m - g m = dY (h m) + h (dM m))) := by
  intro D
  refine ⟨?_, ?_, ?_⟩
  · intro σ f m
    change dY (dY (f m) - σ • f (dM m)) - (-σ) • (dY (f (dM m)) - σ • f (dM (dM m))) = 0
    rw [map_sub, hdY2, zero_sub, map_zsmul, hdM2, map_zero, zsmul_zero, sub_zero,
      neg_zsmul, sub_neg_eq_add, neg_add_cancel]
  · intro f
    constructor
    · intro h m
      have hm := h m
      change dY (f m) - (1 : ℤ) • f (dM m) = 0 at hm
      rw [one_zsmul] at hm
      exact sub_eq_zero.mp hm
    · intro h m
      change dY (f m) - (1 : ℤ) • f (dM m) = 0
      rw [one_zsmul, h m, sub_self]
  · intro f g h
    constructor
    · intro hh m
      have hm := hh m
      change f m - g m = dY (h m) - (-1 : ℤ) • h (dM m) at hm
      rw [neg_zsmul, one_zsmul, sub_neg_eq_add] at hm
      exact hm
    · intro hh m
      change f m - g m = dY (h m) - (-1 : ℤ) • h (dM m)
      rw [neg_zsmul, one_zsmul, sub_neg_eq_add]
      exact hh m

private lemma part2a
    (X A M T : Type) [AddCommGroup X] [AddCommGroup A] [AddCommGroup M] [AddCommGroup T]
    (dX εX : X →+ X) (dA εA : A →+ A) (dM : M →+ M)
    (actR : X →+ A →+ X) (actL : A →+ M →+ M)
    (ten : X →+ M →+ T)
    (_hεX2 : ∀ x, εX (εX x) = x)
    (hdX2 : ∀ x, dX (dX x) = 0)
    (hdXε : ∀ x, dX (εX x) = -εX (dX x))
    (hdM2 : ∀ m, dM (dM m) = 0)
    (hactR_d : ∀ x a, dX (actR x a) = actR (dX x) a + actR (εX x) (dA a))
    (hactR_ε : ∀ x a, εX (actR x a) = actR (εX x) (εA a))
    (hactL_d : ∀ a m, dM (actL a m) = actL (dA a) m + actL (εA a) (dM m)) :
    let dTen : X → M → T := fun x m => ten (dX x) m + ten (εX x) (dM m)
    (∀ x m, dTen (dX x) m + dTen (εX x) (dM m) = 0) ∧
    (∀ x a m,
      dTen (actR x a) m - dTen x (actL a m) =
        (ten (actR (dX x) a) m - ten (dX x) (actL a m)) +
        (ten (actR (εX x) (dA a)) m - ten (εX x) (actL (dA a) m)) +
        (ten (actR (εX x) (εA a)) (dM m) - ten (εX x) (actL (εA a) (dM m)))) := by
  intro dTen
  constructor
  · intro x m
    change (ten (dX (dX x)) m + ten (εX (dX x)) (dM m)) +
      (ten (dX (εX x)) (dM m) + ten (εX (εX x)) (dM (dM m))) = 0
    rw [hdX2, map_zero, AddMonoidHom.zero_apply, zero_add, hdM2, map_zero, add_zero,
      hdXε, map_neg, AddMonoidHom.neg_apply, add_neg_cancel]
  · intro x a m
    change (ten (dX (actR x a)) m + ten (εX (actR x a)) (dM m)) -
      (ten (dX x) (actL a m) + ten (εX x) (dM (actL a m))) =
      (ten (actR (dX x) a) m - ten (dX x) (actL a m)) +
      (ten (actR (εX x) (dA a)) m - ten (εX x) (actL (dA a) m)) +
      (ten (actR (εX x) (εA a)) (dM m) - ten (εX x) (actL (εA a) (dM m)))
    rw [hactR_d, hactR_ε, hactL_d, map_add, AddMonoidHom.add_apply, map_add]
    exact add_sub_reorder _ _ _ _ _ _

private lemma part2b
    (I J : Type)
    (A : I → I → Type) [∀ a a', AddCommGroup (A a a')]
    (B : J → J → Type) [∀ b b', AddCommGroup (B b b')]
    (X : I → Type) [∀ a, AddCommGroup (X a)]
    (M : I → J → Type) [∀ a b, AddCommGroup (M a b)]
    (Y : J → Type) [∀ b, AddCommGroup (Y b)]
    (dX : ∀ a, X a →+ X a) (εX : ∀ a, X a →+ X a)
    (dM : ∀ a b, M a b →+ M a b) (dY : ∀ b, Y b →+ Y b)
    (actX : ∀ {a a'}, X a' →+ A a a' →+ X a)
    (actML : ∀ {a a' b}, A a a' →+ M a b →+ M a' b)
    (actMR : ∀ {a b b'}, M a b →+ B b' b →+ M a b')
    (actY : ∀ {b b'}, Y b →+ B b' b →+ Y b') :
    let IsBalanced (Φ : ∀ a b, X a →+ M a b →+ Y b) : Prop :=
      (∀ a a' b (x : X a') (α : A a a') (m : M a b),
        Φ a b (actX x α) m = Φ a' b x (actML α m)) ∧
      (∀ a b b' (x : X a) (m : M a b) (β : B b' b),
        Φ a b' x (actMR m β) = actY (Φ a b x m) β) ∧
      (∀ a b (x : X a) (m : M a b),
        dY b (Φ a b x m) = Φ a b (dX a x) m + Φ a b (εX a x) (dM a b m))
    let IsAdjMap (Ψ : ∀ a, X a →+ (∀ b, M a b →+ Y b)) : Prop :=
      (∀ a a' b (x : X a') (α : A a a') (m : M a b),
        Ψ a (actX x α) b m = Ψ a' x b (actML α m)) ∧
      (∀ a b b' (x : X a) (m : M a b) (β : B b' b),
        Ψ a x b' (actMR m β) = actY (Ψ a x b m) β) ∧
      (∀ a b (x : X a) (m : M a b),
        Ψ a (dX a x) b m = dY b (Ψ a x b m) - Ψ a (εX a x) b (dM a b m))
    let curry : (∀ a b, X a →+ M a b →+ Y b) → (∀ a, X a →+ (∀ b, M a b →+ Y b)) :=
      fun Φ a =>
        { toFun := fun x b => Φ a b x
          map_zero' := by funext b; ext m; simp
          map_add' := fun x₁ x₂ => by funext b; ext m; simp }
    let uncurry : (∀ a, X a →+ (∀ b, M a b →+ Y b)) → (∀ a b, X a →+ M a b →+ Y b) :=
      fun Ψ a b =>
        { toFun := fun x => Ψ a x b
          map_zero' := by ext m; simp
          map_add' := fun x₁ x₂ => by ext m; simp }
    (∀ Φ, IsBalanced Φ → IsAdjMap (curry Φ)) ∧
    (∀ Ψ, IsAdjMap Ψ → IsBalanced (uncurry Ψ)) ∧
    (∀ Φ, uncurry (curry Φ) = Φ) ∧
    (∀ Ψ, curry (uncurry Ψ) = Ψ) := by
  intro IsBalanced IsAdjMap curry uncurry
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Φ ⟨hA, hB, hd⟩
    refine ⟨hA, hB, fun a b x m => ?_⟩
    exact eq_sub_of_add_eq (hd a b x m).symm
  · intro Ψ ⟨hA, hB, hd⟩
    refine ⟨hA, hB, fun a b x m => ?_⟩
    exact eq_add_of_sub_eq (hd a b x m).symm
  · intro Φ
    funext a b
    ext x m
    rfl
  · intro Ψ
    funext a
    ext x b m
    rfl

private lemma part3
    (I J : Type) (a₀ : I)
    (A : I → I → Type) [∀ a a', AddCommGroup (A a a')]
    (B : J → J → Type) [∀ b b', AddCommGroup (B b b')]
    (M : I → J → Type) [∀ a b, AddCommGroup (M a b)]
    (Y : J → Type) [∀ b, AddCommGroup (Y b)]
    (idA : ∀ a, A a a)
    (compA : ∀ {a₁ a₂ a₃}, A a₂ a₃ →+ A a₁ a₂ →+ A a₁ a₃)
    (dA : ∀ a a', A a a' →+ A a a') (εA : ∀ a a', A a a' →+ A a a')
    (dM : ∀ a b, M a b →+ M a b) (dY : ∀ b, Y b →+ Y b)
    (actML : ∀ {a a' b}, A a a' →+ M a b →+ M a' b)
    (actMR : ∀ {a b b'}, M a b →+ B b' b →+ M a b')
    (actY : ∀ {b b'}, Y b →+ B b' b →+ Y b')
    (hcomp_id : ∀ a (α : A a a₀), compA (idA a₀) α = α)
    (hact_id : ∀ b (m : M a₀ b), actML (idA a₀) m = m)
    (hact_assoc : ∀ a a' b (α : A a' a₀) (γ : A a a') (m : M a b),
      actML (compA α γ) m = actML α (actML γ m))
    (hact_comm : ∀ a b b' (α : A a a₀) (m : M a b) (β : B b' b),
      actML α (actMR m β) = actMR (actML α m) β)
    (hd_id : dA a₀ a₀ (idA a₀) = 0)
    (hε_id : εA a₀ a₀ (idA a₀) = idA a₀)
    (hd_act : ∀ a b (α : A a a₀) (m : M a b),
      dM a₀ b (actML α m) = actML (dA a a₀ α) m + actML (εA a a₀ α) (dM a b m)) :
    let IsYonedaBalanced (Φ : ∀ a b, A a a₀ →+ M a b →+ Y b) : Prop :=
      (∀ a a' b (α : A a' a₀) (γ : A a a') (m : M a b),
        Φ a b (compA α γ) m = Φ a' b α (actML γ m)) ∧
      (∀ a b b' (α : A a a₀) (m : M a b) (β : B b' b),
        Φ a b' α (actMR m β) = actY (Φ a b α m) β) ∧
      (∀ a b (α : A a a₀) (m : M a b),
        dY b (Φ a b α m) = Φ a b (dA a a₀ α) m + Φ a b (εA a a₀ α) (dM a b m))
    let IsBMor (g : ∀ b, M a₀ b →+ Y b) : Prop :=
      (∀ b b' (m : M a₀ b) (β : B b' b), g b' (actMR m β) = actY (g b m) β) ∧
      (∀ b (m : M a₀ b), dY b (g b m) = g b (dM a₀ b m))
    let toBMor : (∀ a b, A a a₀ →+ M a b →+ Y b) → (∀ b, M a₀ b →+ Y b) :=
      fun Φ b => Φ a₀ b (idA a₀)
    let fromBMor : (∀ b, M a₀ b →+ Y b) → (∀ a b, A a a₀ →+ M a b →+ Y b) :=
      fun g a b =>
        { toFun := fun α => (g b).comp (actML α)
          map_zero' := by ext m; simp
          map_add' := fun α₁ α₂ => by ext m; simp }
    (∀ Φ, IsYonedaBalanced Φ → IsBMor (toBMor Φ)) ∧
    (∀ g, IsBMor g → IsYonedaBalanced (fromBMor g)) ∧
    (∀ Φ, IsYonedaBalanced Φ → fromBMor (toBMor Φ) = Φ) ∧
    (∀ g, toBMor (fromBMor g) = g) := by
  intro IsYonedaBalanced IsBMor toBMor fromBMor
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Φ ⟨_, hB, hd⟩
    refine ⟨fun b b' m β => hB a₀ b b' (idA a₀) m β, fun b m => ?_⟩
    have h := hd a₀ b (idA a₀) m
    rw [hd_id, hε_id, map_zero, AddMonoidHom.zero_apply, zero_add] at h
    exact h
  · intro g ⟨hB, hd⟩
    refine ⟨fun a a' b α γ m => ?_, fun a b b' α m β => ?_, fun a b α m => ?_⟩
    · change g b (actML (compA α γ) m) = g b (actML α (actML γ m))
      rw [hact_assoc]
    · change g b' (actML α (actMR m β)) = actY (g b (actML α m)) β
      rw [hact_comm, hB]
    · change dY b (g b (actML α m)) = g b (actML (dA a a₀ α) m) + g b (actML (εA a a₀ α) (dM a b m))
      rw [hd, hd_act, map_add]
  · intro Φ ⟨hA, _, _⟩
    funext a b
    ext α m
    change Φ a₀ b (idA a₀) (actML α m) = Φ a b α m
    rw [← hA a a₀ b (idA a₀) α m, hcomp_id]
  · intro g
    funext b
    ext m
    change g b (actML (idA a₀) m) = g b m
    rw [hact_id]

private lemma part4a
    (k M Y Z : Type) [CommRing k] [AddCommGroup M] [AddCommGroup Y] [AddCommGroup Z]
    [Module k M] [Module k Y] [Module k Z]
    (dM : M →ₗ[k] M) (dY : Y →ₗ[k] Y) (dZ : Z →ₗ[k] Z) (p : Y →ₗ[k] Z)
    (hp : ∀ y, dZ (p y) = p (dY y)) :
    let D_Y : ℤ → (M →ₗ[k] Y) → (M → Y) := fun σ f m => dY (f m) - σ • f (dM m)
    let D_Z : ℤ → (M →ₗ[k] Z) → (M → Z) := fun σ f m => dZ (f m) - σ • f (dM m)
    ∀ (σ : ℤ) (f : M →ₗ[k] Y) (m : M), D_Z σ (p.comp f) m = p (D_Y σ f m) := by
  intro D_Y D_Z σ f m
  change dZ (p (f m)) - σ • p (f (dM m)) = p (dY (f m) - σ • f (dM m))
  rw [map_sub, map_zsmul, hp]

private lemma part4b
    (E F : Type) [AddCommGroup E] [AddCommGroup F]
    (dE : E →+ E) (dF : F →+ F) (P : E →+ F)
    (hdE2 : ∀ e, dE (dE e) = 0)
    (_hdF2 : ∀ f, dF (dF f) = 0)
    (hP : ∀ e, dF (P e) = P (dE e))
    (hsurj : ∀ f, ∃ e, P e = f)
    (hacyc : ∀ e, dE e = 0 → P e = 0 → ∃ e', P e' = 0 ∧ dE e' = e) :
    (∀ z, dF z = 0 → ∃ e, dE e = 0 ∧ P e = z) ∧
    (∀ e, dE e = 0 → (∃ w, P e = dF w) → ∃ u, e = dE u) := by
  constructor
  · intro z hz
    rcases hsurj z with ⟨e₀, he₀⟩
    have hPde : P (dE e₀) = 0 := by
      rw [← hP, he₀, hz]
    rcases hacyc (dE e₀) (hdE2 e₀) hPde with ⟨e', hPe', hde'⟩
    refine ⟨e₀ - e', ?_, ?_⟩
    · rw [map_sub, hde', sub_self]
    · rw [map_sub, he₀, hPe', sub_zero]
  · intro e he ⟨w, hw⟩
    rcases hsurj w with ⟨u₀, hu₀⟩
    have hker : P (e - dE u₀) = 0 := by
      rw [map_sub, ← hP, hu₀, hw, sub_self]
    have hcyc : dE (e - dE u₀) = 0 := by
      rw [map_sub, he, hdE2, sub_self]
    rcases hacyc (e - dE u₀) hcyc hker with ⟨v, _, hv⟩
    refine ⟨u₀ + v, ?_⟩
    rw [map_add, hv, add_sub_cancel]

end OMA.P_mo_280136

theorem OMA.solution : type_of% @OMA.S_mo_280136.main :=
  ⟨OMA.P_mo_280136.part1, ⟨OMA.P_mo_280136.part2a, OMA.P_mo_280136.part2b⟩,
    OMA.P_mo_280136.part3, ⟨OMA.P_mo_280136.part4a, OMA.P_mo_280136.part4b⟩⟩
