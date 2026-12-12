import OMAStatements.S_mo_346063
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_346063

namespace X346063

variable {K V : Type} {R : PosRingData K}

def toACG (M : InnerModData R V) : AddCommGroup V :=
  letI : Add V := ⟨M.add⟩
  letI : Neg V := ⟨M.neg⟩
  letI : Zero V := ⟨M.zero⟩
  { AddGroup.ofLeftAxioms M.add_assoc M.zero_add
      (fun a => (M.add_comm _ _).trans (M.add_neg a)) with
    add_comm := M.add_comm }

theorem grp_sub (M : InnerModData R V) (a b x : V) (h : M.add a (M.neg b) = x) :
    a = M.add x b := by
  letI := toACG M
  change a + -b = x at h
  change a = x + b
  rw [← h]; abel

theorem grp_sub' (M : InnerModData R V) (a b x : V) (h : a = M.add x b) :
    M.add a (M.neg b) = x := by
  letI := toACG M
  change a = x + b at h
  change a + -b = x
  rw [h]; abel

theorem grp_eq (M : InnerModData R V) (a b : V) (h : M.add a (M.neg b) = M.zero) : a = b := by
  have := grp_sub M a b _ h
  rw [this, M.zero_add]

theorem grp_self (M : InnerModData R V) (a : V) : M.add a (M.neg a) = M.zero := M.add_neg a

theorem grp_add_zero (M : InnerModData R V) (a : V) : M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

theorem grp_trans (M : InnerModData R V) (a b c x y : V) (h1 : M.add a (M.neg b) = x)
    (h2 : M.add c (M.neg b) = y) : M.add a (M.neg c) = M.add x (M.neg y) := by
  letI := toACG M
  change a + -b = x at h1
  change c + -b = y at h2
  change a + -c = x + -y
  rw [← h1, ← h2]; abel

theorem grp_diff (M : InnerModData R V) (a b c d : V) :
    M.add (M.add a b) (M.neg (M.add c d)) = M.add (M.add a (M.neg c)) (M.add b (M.neg d)) := by
  letI := toACG M
  change a + b + -(c + d) = a + -c + (b + -d)
  abel

theorem grp_cancel (M : InnerModData R V) (a b c : V) (h : M.add a b = M.add a c) : b = c := by
  letI := toACG M
  change a + b = a + c at h
  exact add_left_cancel h

/-- additive maps preserve zero and neg -/
theorem map_zero' {W : Type} (M : InnerModData R V) (N : InnerModData R W) (f : V → W)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) : f M.zero = N.zero := by
  have h := hf M.zero M.zero
  rw [M.zero_add] at h
  have h2 : N.add (f M.zero) (f M.zero) = N.add (f M.zero) N.zero := by
    rw [← h, grp_add_zero]
  exact grp_cancel N _ _ _ h2

theorem map_neg' {W : Type} (M : InnerModData R V) (N : InnerModData R W) (f : V → W)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) (x : V) : f (M.neg x) = N.neg (f x) := by
  have h := hf x (M.neg x)
  rw [M.add_neg, map_zero' M N f hf] at h
  have h2 : N.add (f x) (f (M.neg x)) = N.add (f x) (N.neg (f x)) := by
    rw [← h, N.add_neg]
  exact grp_cancel N _ _ _ h2

/-- the ring -/
theorem r_add_zero (a : K) : R.add a R.zero = a := by rw [R.add_comm, R.zero_add]

theorem r_cancel (a b c : K) (h : R.add a b = R.add a c) : b = c := by
  have h' := congrArg (fun t => R.add (R.neg a) t) h

  rw [← R.add_assoc, ← R.add_assoc, R.add_comm (R.neg a) a, R.add_neg, R.zero_add,
    R.zero_add] at h'
  exact h'

theorem ip_zero_left (M : InnerModData R V) (y : V) : M.ip M.zero y = R.zero := by
  have h := M.ip_add_left M.zero M.zero y
  rw [M.zero_add] at h
  have h2 : R.add (M.ip M.zero y) (M.ip M.zero y) = R.add (M.ip M.zero y) R.zero := by
    rw [← h, r_add_zero]
  exact r_cancel _ _ _ h2

theorem ip_zero_right (M : InnerModData R V) (y : V) : M.ip y M.zero = R.zero := by
  rw [M.ip_symm, ip_zero_left]

theorem ip_add_right (M : InnerModData R V) (x y z : V) :
    M.ip x (M.add y z) = R.add (M.ip x y) (M.ip x z) := by
  rw [M.ip_symm, M.ip_add_left, M.ip_symm y, M.ip_symm z]

theorem ip_eq_zero (M : InnerModData R V) (x : V) (h : M.ip x x = R.zero) : x = M.zero :=
  M.ip_self_zero x h


section C
variable {V₀ V₁ V₂ : Type} {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁}
  {M₂ : InnerModData R V₂} (C : DolbeaultComplex M₀ M₁ M₂)

theorem lap_add (x y : V₁) : laplacian C (M₁.add x y) = M₁.add (laplacian C x) (laplacian C y) := by
  unfold laplacian
  rw [C.d₀s_add, C.d₀_add, C.d₁_add, C.d₁s_add]
  letI := toACG M₁
  change C.d₀ (C.d₀s x) + C.d₀ (C.d₀s y) + (C.d₁s (C.d₁ x) + C.d₁s (C.d₁ y)) =
    C.d₀ (C.d₀s x) + C.d₁s (C.d₁ x) + (C.d₀ (C.d₀s y) + C.d₁s (C.d₁ y))
  abel

theorem ip_lap (α β : V₁) : M₁.ip (laplacian C α) β =
    R.add (M₀.ip (C.d₀s α) (C.d₀s β)) (M₂.ip (C.d₁ α) (C.d₁ β)) := by
  unfold laplacian
  rw [M₁.ip_add_left, C.d₀_adj, M₁.ip_symm, ← C.d₁_adj, M₂.ip_symm]

theorem lap_zero_iff (α : V₁) : laplacian C α = M₁.zero ↔ C.d₁ α = M₂.zero ∧ C.d₀s α = M₀.zero := by
  constructor
  · intro h
    have h1 := ip_lap C α α
    rw [h, ip_zero_left] at h1
    obtain ⟨a, b⟩ := R.nonneg_add_eq_zero _ _ (M₀.ip_nonneg _) (M₂.ip_nonneg _) h1.symm
    exact ⟨ip_eq_zero _ _ b, ip_eq_zero _ _ a⟩
  · rintro ⟨h1, h2⟩
    unfold laplacian
    rw [h1, h2, map_zero' M₀ M₁ C.d₀ C.d₀_add, map_zero' M₂ M₁ C.d₁s C.d₁s_add, M₁.zero_add]

theorem lap_neg (x : V₁) : laplacian C (M₁.neg x) = M₁.neg (laplacian C x) :=
  map_neg' M₁ M₁ _ (lap_add C) x

theorem lap_sub_harm (h₁ h₂ : V₁) (e1 : laplacian C h₁ = M₁.zero) (e2 : laplacian C h₂ = M₁.zero) :
    laplacian C (M₁.add h₁ (M₁.neg h₂)) = M₁.zero := by
  rw [lap_add, lap_neg, e1, e2, M₁.add_neg]

theorem orth_d0 (h : V₁) (β : V₀) (e : laplacian C h = M₁.zero) : M₁.ip h (C.d₀ β) = R.zero := by
  rw [M₁.ip_symm, C.d₀_adj, ((lap_zero_iff C h).1 e).2, ip_zero_right]

theorem orth_d1s (h : V₁) (γ : V₂) (e : laplacian C h = M₁.zero) : M₁.ip h (C.d₁s γ) = R.zero := by
  rw [← C.d₁_adj, ((lap_zero_iff C h).1 e).1, ip_zero_left]

theorem orth_d0_d1s (β : V₀) (γ : V₂) : M₁.ip (C.d₀ β) (C.d₁s γ) = R.zero := by
  rw [← C.d₁_adj, C.dd_zero, ip_zero_left]

theorem orth_lap (h : V₁) (α : V₁) (e : laplacian C h = M₁.zero) : M₁.ip h (laplacian C α) = R.zero := by
  rw [M₁.ip_symm, ip_lap, ((lap_zero_iff C h).1 e).1,
    ((lap_zero_iff C h).1 e).2, ip_zero_right, ip_zero_right, R.zero_add]

theorem cohom_harm (h₁ h₂ : V₁) (e1 : laplacian C h₁ = M₁.zero) (e2 : laplacian C h₂ = M₁.zero) :
    CohomEq C h₁ h₂ ↔ h₁ = h₂ := by
  constructor
  · rintro ⟨β, hβ⟩
    apply grp_eq M₁
    apply ip_eq_zero M₁
    have := orth_d0 C _ β (lap_sub_harm C h₁ h₂ e1 e2)
    rw [← hβ] at this
    exact this
  · rintro rfl
    exact ⟨M₀.zero, by rw [M₁.add_neg, map_zero' M₀ M₁ C.d₀ C.d₀_add]⟩

theorem cohom_trans (a b c : V₁) (h1 : CohomEq C a b) (h2 : CohomEq C c b) : CohomEq C a c := by
  obtain ⟨β1, e1⟩ := h1
  obtain ⟨β2, e2⟩ := h2
  refine ⟨M₀.add β1 (M₀.neg β2), ?_⟩
  rw [grp_trans M₁ a b c _ _ e1 e2, C.d₀_add, map_neg' M₀ M₁ C.d₀ C.d₀_add]

theorem cohom_symm (a b : V₁) (h1 : CohomEq C a b) : CohomEq C b a := by
  obtain ⟨β1, e1⟩ := h1
  refine ⟨M₀.neg β1, ?_⟩
  rw [map_neg' M₀ M₁ C.d₀ C.d₀_add, ← e1]
  letI := toACG M₁
  change b + -a = -(a + -b)
  abel

theorem uniq_key (u : V₁) (b : V₀) (c : V₂) (hu : laplacian C u = M₁.zero)
    (hs : M₁.add u (M₁.add (C.d₀ b) (C.d₁s c)) = M₁.zero) :
    u = M₁.zero ∧ C.d₀ b = M₁.zero ∧ C.d₁s c = M₁.zero := by
  have u0 : u = M₁.zero := by
    apply ip_eq_zero
    have := congrArg (M₁.ip u) hs
    rw [ip_add_right, ip_add_right, ip_zero_right, orth_d0 C _ _ hu,
      orth_d1s C _ _ hu, r_add_zero, r_add_zero] at this
    exact this
  rw [u0, M₁.zero_add] at hs
  have v0 : C.d₀ b = M₁.zero := by
    apply ip_eq_zero
    have := congrArg (M₁.ip (C.d₀ b)) hs
    rw [ip_add_right, ip_zero_right, orth_d0_d1s, r_add_zero] at this
    exact this
  rw [v0, M₁.zero_add] at hs
  exact ⟨u0, v0, hs⟩

theorem part1 :
      (∀ α β, M₁.ip (laplacian C α) β = M₁.ip α (laplacian C β)) ∧
      (∀ α, M₁.ip (laplacian C α) α = R.add (M₀.ip (C.d₀s α) (C.d₀s α)) (M₂.ip (C.d₁ α) (C.d₁ α))) ∧
      (∀ α, laplacian C α = M₁.zero ↔ C.d₁ α = M₂.zero ∧ C.d₀s α = M₀.zero) ∧
      (∀ h β γ, laplacian C h = M₁.zero →
        M₁.ip h (C.d₀ β) = R.zero ∧ M₁.ip h (C.d₁s γ) = R.zero ∧ M₁.ip (C.d₀ β) (C.d₁s γ) = R.zero) ∧
      (∀ h₁ h₂ β₁ β₂ γ₁ γ₂,
        laplacian C h₁ = M₁.zero → laplacian C h₂ = M₁.zero →
        M₁.add h₁ (M₁.add (C.d₀ β₁) (C.d₁s γ₁)) = M₁.add h₂ (M₁.add (C.d₀ β₂) (C.d₁s γ₂)) →
        h₁ = h₂ ∧ C.d₀ β₁ = C.d₀ β₂ ∧ C.d₁s γ₁ = C.d₁s γ₂) ∧
      (∀ h₁ h₂, laplacian C h₁ = M₁.zero → laplacian C h₂ = M₁.zero →
        (CohomEq C h₁ h₂ ↔ h₁ = h₂)) ∧
      ((∀ α, ∃ h β γ, laplacian C h = M₁.zero ∧ α = M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ))) →
        ∀ α, C.d₁ α = M₂.zero →
          ∃ h, laplacian C h = M₁.zero ∧ CohomEq C α h ∧
            ∀ h', laplacian C h' = M₁.zero → CohomEq C α h' → h' = h) := by
  refine ⟨?_, fun α => ip_lap C α α, lap_zero_iff C, fun h β γ e =>
    ⟨orth_d0 C h β e, orth_d1s C h γ e, orth_d0_d1s C β γ⟩, ?_, cohom_harm C, ?_⟩
  · intro α β
    rw [ip_lap, M₁.ip_symm, ip_lap, M₀.ip_symm, M₂.ip_symm]
  · intro h₁ h₂ β₁ β₂ γ₁ γ₂ e1 e2 hs
    have hs' := grp_sub' M₁ (M₁.add h₁ (M₁.add (C.d₀ β₁) (C.d₁s γ₁)))
      (M₁.add h₂ (M₁.add (C.d₀ β₂) (C.d₁s γ₂))) M₁.zero (by rw [hs, M₁.zero_add])
    rw [grp_diff, grp_diff] at hs'
    obtain ⟨u0, v0, w0⟩ := uniq_key C _ (M₀.add β₁ (M₀.neg β₂)) (M₂.add γ₁ (M₂.neg γ₂))
      (lap_sub_harm C h₁ h₂ e1 e2) (by
        rw [C.d₀_add, C.d₁s_add, map_neg' M₀ M₁ C.d₀ C.d₀_add, map_neg' M₂ M₁ C.d₁s C.d₁s_add]
        exact hs')
    rw [C.d₀_add, map_neg' M₀ M₁ C.d₀ C.d₀_add] at v0
    rw [C.d₁s_add, map_neg' M₂ M₁ C.d₁s C.d₁s_add] at w0
    exact ⟨grp_eq M₁ _ _ u0, grp_eq M₁ _ _ v0, grp_eq M₁ _ _ w0⟩
  · intro hd α hα
    obtain ⟨h, β, γ, eh, e⟩ := hd α
    have g0 : C.d₁s γ = M₁.zero := by
      have := congrArg C.d₁ e
      rw [C.d₁_add, C.d₁_add, C.dd_zero, ((lap_zero_iff C h).1 eh).1, M₂.zero_add,
        M₂.zero_add, hα] at this
      apply ip_eq_zero
      rw [← C.d₁_adj, ← this, ip_zero_left]
    rw [g0, grp_add_zero] at e
    have hc : CohomEq C α h := ⟨β, grp_sub' M₁ _ _ _ (by rw [e, M₁.add_comm])⟩
    refine ⟨h, eh, hc, fun h' eh' hc' => ?_⟩
    exact (cohom_harm C h' h eh' eh).1 (cohom_trans C _ _ _ (cohom_symm C _ _ hc') (cohom_symm C _ _ hc))

end C


section S
variable {V₀ V₁ V₂ W₀ W₁ W₂ : Type} {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁}
  {M₂ : InnerModData R V₂} {N₀ : InnerModData R W₀} {N₁ : InnerModData R W₁}
  {N₂ : InnerModData R W₂} (C : DolbeaultComplex M₀ M₁ M₂) (D : DolbeaultComplex N₀ N₁ N₂)
  (S : HodgeStarData C D)

theorem star_lap (α : V₁) : S.star1 (laplacian C α) = laplacian D (S.star1 α) := by
  unfold laplacian
  rw [S.star1_add, S.star1_d0, S.star0_d0s, S.star1_d1s, S.star2_d1, D.d₁s_smul, D.d₀_smul,
    ← N₁.smul_mul, ← N₁.smul_mul, S.ε₀_sq, S.ε₁_sq, N₁.smul_one, N₁.smul_one, N₁.add_comm]

theorem part2 :
      (∀ α, S.star1 (laplacian C α) = laplacian D (S.star1 α)) ∧
      (∀ α, laplacian C α = M₁.zero ↔ laplacian D (S.star1 α) = N₁.zero) ∧
      (∀ β, laplacian D β = N₁.zero →
        ∃ α, laplacian C α = M₁.zero ∧ S.star1 α = β ∧
          ∀ α', S.star1 α' = β → α' = α) := by
  have z : S.star1 M₁.zero = N₁.zero := map_zero' M₁ N₁ S.star1 S.star1_add
  have iff : ∀ α, laplacian C α = M₁.zero ↔ laplacian D (S.star1 α) = N₁.zero := by
    intro α
    rw [← star_lap C D S]
    constructor
    · intro h; rw [h, z]
    · intro h
      rw [← z] at h
      have := congrArg S.inv1 h
      rwa [S.inv1_star1, S.inv1_star1] at this
  refine ⟨star_lap C D S, iff, fun β hβ => ⟨S.inv1 β, ?_, S.star1_inv1 β, ?_⟩⟩
  · rw [iff, S.star1_inv1]; exact hβ
  · intro α' h
    rw [← h, S.inv1_star1]

end S

section G
variable {V₀ V₁ V₂ : Type} {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁}
  {M₂ : InnerModData R V₂} (C : DolbeaultComplex M₀ M₁ M₂) (GD : GreenData C)

theorem lap_lap (y : V₁) (h : laplacian C (laplacian C y) = M₁.zero) : laplacian C y = M₁.zero := by
  apply ip_eq_zero
  rw [(part1 C).1, h, ip_zero_right]

theorem H_fix (h : V₁) (e : laplacian C h = M₁.zero) : GD.H h = h := by
  have d := GD.decomp h
  have d2 := congrArg (laplacian C) d
  rw [lap_add, e, GD.lap_H, M₁.zero_add] at d2
  rw [lap_lap C _ d2.symm, grp_add_zero] at d
  exact d.symm

theorem H_kill (z : V₁) (hz : ∀ k, laplacian C k = M₁.zero → M₁.ip k z = R.zero) :
    GD.H z = M₁.zero := by
  apply ip_eq_zero
  have h1 := hz _ (GD.lap_H z)
  have h2 : M₁.ip (GD.H z) (M₁.add (GD.H z) (laplacian C (GD.G z))) = R.zero :=
    (congrArg (M₁.ip (GD.H z)) (GD.decomp z)).symm.trans h1
  rw [ip_add_right, orth_lap C _ _ (GD.lap_H z), r_add_zero] at h2
  exact h2

theorem H_neg (x : V₁) : GD.H (M₁.neg x) = M₁.neg (GD.H x) := map_neg' M₁ M₁ GD.H GD.H_add x

theorem H_cohom (α : V₁) (hα : C.d₁ α = M₂.zero) : CohomEq C α (GD.H α) := by
  have d := GD.decomp α
  have hd := congrArg C.d₁ d
  rw [C.d₁_add, hα, ((lap_zero_iff C _).1 (GD.lap_H α)).1, M₂.zero_add] at hd
  unfold laplacian at hd d
  rw [C.d₁_add, C.dd_zero, M₂.zero_add] at hd
  have w0 : C.d₁s (C.d₁ (GD.G α)) = M₁.zero := by
    apply ip_eq_zero
    rw [M₁.ip_symm, ← C.d₁_adj, ← hd, ip_zero_left]
  rw [w0, grp_add_zero] at d
  exact ⟨C.d₀s (GD.G α), grp_sub' M₁ _ _ _ (by rw [M₁.add_comm]; exact d)⟩

theorem part3 :
      (∀ α, GD.H (GD.H α) = GD.H α) ∧
      (∀ h, laplacian C h = M₁.zero → GD.H h = h) ∧
      (∀ β, GD.H (C.d₀ β) = M₁.zero) ∧
      (∀ γ, GD.H (C.d₁s γ) = M₁.zero) ∧
      (∀ α, GD.H (laplacian C α) = M₁.zero) ∧
      (∀ α, C.d₁ α = M₂.zero → CohomEq C α (GD.H α)) ∧
      (∀ α₁ α₂, C.d₁ α₁ = M₂.zero → C.d₁ α₂ = M₂.zero →
        (CohomEq C α₁ α₂ ↔ GD.H α₁ = GD.H α₂)) := by
  refine ⟨fun α => H_fix C GD _ (GD.lap_H α), H_fix C GD,
    fun β => H_kill C GD _ (fun k e => orth_d0 C k β e),
    fun γ => H_kill C GD _ (fun k e => orth_d1s C k γ e),
    fun α => H_kill C GD _ (fun k e => orth_lap C k α e), H_cohom C GD, ?_⟩
  intro α₁ α₂ h1 h2
  constructor
  · rintro ⟨β, hβ⟩
    have := congrArg GD.H hβ
    rw [GD.H_add, H_neg, H_kill C GD _ (fun k e => orth_d0 C k β e)] at this
    exact grp_eq M₁ _ _ this
  · intro e
    have c1 := H_cohom C GD α₁ h1
    have c2 := H_cohom C GD α₂ h2
    rw [e] at c1
    exact cohom_trans C _ _ _ c1 c2

end G

theorem r_neg_zero : R.neg R.zero = R.zero := by
  have := R.add_neg R.zero
  rwa [R.zero_add] at this

theorem part4 (R : PosRingData K) (hR : R.one ≠ R.zero) :
      (∀ x y, laplacian (witnessComplex R) (x, y) = (x, R.zero)) ∧
      (∀ x y, laplacian (dualWitnessComplex R) (x, y) = (R.zero, y)) ∧
      (∀ x y, (witnessHodgeStar R).star1 (laplacian (witnessComplex R) (x, y)) =
        laplacian (dualWitnessComplex R) ((witnessHodgeStar R).star1 (x, y))) ∧
      laplacian (witnessComplex R) (R.zero, R.one) = (R.zero, R.zero) ∧
      (R.zero, R.one) ≠ (R.zero, R.zero) ∧
      ¬ CohomEq (witnessComplex R) (R.zero, R.one) (R.zero, R.zero) ∧
      (witnessGreen R).H (R.one, R.one) = (R.zero, R.one) := by
  have l1 : ∀ x y, laplacian (witnessComplex R) (x, y) = (x, R.zero) := by
    intro x y
    show (R.add x R.zero, R.add R.zero R.zero) = (x, R.zero)
    rw [r_add_zero, R.zero_add]
  have l2 : ∀ x y, laplacian (dualWitnessComplex R) (x, y) = (R.zero, y) := by
    intro x y
    show (R.add R.zero R.zero, R.add R.zero y) = (R.zero, y)
    rw [R.zero_add, R.zero_add]
  refine ⟨l1, l2, fun x y => ?_, l1 _ _, ?_, ?_, rfl⟩
  · rw [l1]
    show ((x, R.zero).2, (x, R.zero).1) = laplacian (dualWitnessComplex R) (y, x)
    rw [l2]
  · intro h
    exact hR (congrArg Prod.snd h)
  · rintro ⟨β, hβ⟩
    have := congrArg Prod.snd hβ
    change R.add R.one (R.neg R.zero) = R.zero at this
    rw [r_neg_zero, r_add_zero] at this
    exact hR this

end X346063

theorem OMA.solution : type_of% @OMA.S_mo_346063.main :=
  ⟨fun C => X346063.part1 C, fun C D S => X346063.part2 C D S, fun C GD => X346063.part3 C GD,
    fun R hR => X346063.part4 R hR⟩
