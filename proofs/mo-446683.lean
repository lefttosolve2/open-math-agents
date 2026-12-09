import OMAStatements.S_mo_446683

open OMA.S_mo_446683
open TensorProduct

namespace OMA.P_mo_446683

section general

variable {A : Type} [Ring A] [Algebra ℂ A]

lemma b1_tmul (x y : A) : hochschildB1 A (x ⊗ₜ[ℂ] y) = x * y - y * x := by
  simp [hochschildB1]

lemma b2_tmul (x y z : A) :
    hochschildB2 A ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
      (x * y) ⊗ₜ[ℂ] z - x ⊗ₜ[ℂ] (y * z) + (z * x) ⊗ₜ[ℂ] y := by
  simp [hochschildB2]

lemma range_le_ker : LinearMap.range (hochschildB2 A) ≤ LinearMap.ker (hochschildB1 A) := by
  have h : hochschildB1 A ∘ₗ hochschildB2 A = 0 := by
    apply TensorProduct.ext_threefold
    intro x y z
    simp only [LinearMap.comp_apply, b2_tmul, map_add, map_sub, b1_tmul, LinearMap.zero_apply]
    noncomm_ring
  rintro _ ⟨w, rfl⟩
  simp only [LinearMap.mem_ker]
  rw [← LinearMap.comp_apply, h, LinearMap.zero_apply]

end general

section quiver

variable {V : Type} [Quiver.{1} V] {A : Type} [Ring A] [Algebra ℂ A]

/-- The splitting map `θ : A → A ⊗ A`, sending a nontrivial path `p : a → b` to `p ⊗ e_b`
and a trivial path to `0`. -/
noncomputable def theta (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A) :
    A →ₗ[ℂ] A ⊗[ℂ] A :=
  e.constr ℂ (fun i => if i.2.2.length = 0 then 0 else
    e i ⊗ₜ[ℂ] e ⟨i.2.1, i.2.1, Quiver.Path.nil⟩)

lemma theta_apply (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (a b : V) (p : Quiver.Path a b) :
    theta e (e ⟨a, b, p⟩) =
      if p.length = 0 then 0 else e ⟨a, b, p⟩ ⊗ₜ[ℂ] e ⟨b, b, Quiver.Path.nil⟩ := by
  simp [theta, Module.Basis.constr_basis]

/-- The bilinear defect `D(x, y) = x ⊗ y - θ(x y - y x)`. -/
noncomputable def Dmap (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A) :
    A →ₗ[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A :=
  TensorProduct.mk ℂ A A - (LinearMap.mul ℂ A - (LinearMap.mul ℂ A).flip).compr₂ (theta e)

lemma Dmap_apply (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A) (x y : A) :
    Dmap e x y = x ⊗ₜ[ℂ] y - theta e (x * y - y * x) := by
  simp only [Dmap, LinearMap.sub_apply, TensorProduct.mk_apply, LinearMap.compr₂_apply,
    LinearMap.mul_apply', LinearMap.flip_apply]

lemma rel (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A) (x y z : A) :
    Dmap e (x * y) z - Dmap e x (y * z) + Dmap e (z * x) y =
      hochschildB2 A ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) := by
  rw [b2_tmul, Dmap_apply, Dmap_apply, Dmap_apply]
  have h0 : x * y * z - z * (x * y) - (x * (y * z) - y * z * x) + (z * x * y - y * (z * x))
      = 0 := by noncomm_ring
  have h1 : theta e (x * y * z - z * (x * y)) - theta e (x * (y * z) - y * z * x)
      + theta e (z * x * y - y * (z * x)) = 0 := by
    rw [← map_sub, ← map_add, h0, map_zero]
  set T1 := theta e (x * y * z - z * (x * y))
  set T2 := theta e (x * (y * z) - y * z * x)
  set T3 := theta e (z * x * y - y * (z * x))
  calc (x * y) ⊗ₜ[ℂ] z - T1 - (x ⊗ₜ[ℂ] (y * z) - T2) + ((z * x) ⊗ₜ[ℂ] y - T3)
      = (x * y) ⊗ₜ[ℂ] z - x ⊗ₜ[ℂ] (y * z) + (z * x) ⊗ₜ[ℂ] y - (T1 - T2 + T3) := by abel
    _ = _ := by rw [h1, sub_zero]

lemma rel_mem (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A) (x y z : A) :
    Dmap e (x * y) z - Dmap e x (y * z) + Dmap e (z * x) y ∈
      LinearMap.range (hochschildB2 A) :=
  ⟨(x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z, (rel e x y z).symm⟩

/-- Solve the relation for the middle term. -/
lemma mid_mem (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A) (x y z : A)
    (h1 : Dmap e (x * y) z ∈ LinearMap.range (hochschildB2 A))
    (h3 : Dmap e (z * x) y ∈ LinearMap.range (hochschildB2 A)) :
    Dmap e x (y * z) ∈ LinearMap.range (hochschildB2 A) := by
  have h := rel_mem e x y z
  have h' := Submodule.sub_mem _ (Submodule.add_mem _ h1 h3) h
  have hrw : Dmap e (x * y) z + Dmap e (z * x) y -
      (Dmap e (x * y) z - Dmap e x (y * z) + Dmap e (z * x) y) = Dmap e x (y * z) := by abel
  rw [hrw] at h'
  exact h'

lemma Dmap_zero_left (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A) (y : A) :
    Dmap e 0 y = 0 := by
  rw [map_zero, LinearMap.zero_apply]

lemma Dmap_zero_right (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A) (x : A) :
    Dmap e x 0 = 0 :=
  map_zero _

lemma base1 (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (hmul : ∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
      e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩)
    (hzero : ∀ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d),
      b ≠ c → e ⟨a, b, p⟩ * e ⟨c, d, q⟩ = 0)
    (a b v : V) (p : Quiver.Path a b) (hva : v ≠ a) (hvb : v ≠ b) :
    Dmap e (e ⟨a, b, p⟩) (e ⟨v, v, Quiver.Path.nil⟩) ∈ LinearMap.range (hochschildB2 A) := by
  have h := rel_mem e (e ⟨a, b, p⟩) (e ⟨v, v, Quiver.Path.nil⟩) (e ⟨v, v, Quiver.Path.nil⟩)
  rw [hzero a b v v p Quiver.Path.nil (Ne.symm hvb), hmul v v v Quiver.Path.nil Quiver.Path.nil,
    hzero v v a b Quiver.Path.nil p hva, Quiver.Path.comp_nil, Dmap_zero_left, zero_sub,
    add_zero, Submodule.neg_mem_iff] at h
  exact h

lemma base2 (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (hmul : ∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
      e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩)
    (hzero : ∀ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d),
      b ≠ c → e ⟨a, b, p⟩ * e ⟨c, d, q⟩ = 0)
    (a b : V) (p : Quiver.Path a b) (hab : a ≠ b) :
    Dmap e (e ⟨a, b, p⟩) (e ⟨b, b, Quiver.Path.nil⟩) = 0 := by
  rw [Dmap_apply, hmul a b b p Quiver.Path.nil, Quiver.Path.comp_nil,
    hzero b b a b Quiver.Path.nil p (Ne.symm hab), sub_zero, theta_apply]
  have hp : p.length ≠ 0 := fun h => hab (Quiver.Path.eq_of_length_zero p h)
  rw [if_neg hp, sub_self]

lemma base3 (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (hmul : ∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
      e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩)
    (hzero : ∀ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d),
      b ≠ c → e ⟨a, b, p⟩ * e ⟨c, d, q⟩ = 0)
    (a b : V) (p : Quiver.Path a b) (hab : a ≠ b) :
    Dmap e (e ⟨a, b, p⟩) (e ⟨a, a, Quiver.Path.nil⟩) ∈ LinearMap.range (hochschildB2 A) := by
  have h := rel_mem e (e ⟨a, b, p⟩) (e ⟨b, b, Quiver.Path.nil⟩) (e ⟨a, a, Quiver.Path.nil⟩)
  rw [hmul a b b p Quiver.Path.nil, Quiver.Path.comp_nil,
    hzero b b a a Quiver.Path.nil Quiver.Path.nil (Ne.symm hab),
    hmul a a b Quiver.Path.nil p, Quiver.Path.nil_comp, base2 e hmul hzero a b p hab,
    Dmap_zero_right, sub_zero, add_zero] at h
  exact h

lemma base4 (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (hmul : ∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
      e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩)
    (v : V) :
    Dmap e (e ⟨v, v, Quiver.Path.nil⟩) (e ⟨v, v, Quiver.Path.nil⟩) ∈
      LinearMap.range (hochschildB2 A) := by
  have h := rel_mem e (e ⟨v, v, Quiver.Path.nil⟩) (e ⟨v, v, Quiver.Path.nil⟩)
    (e ⟨v, v, Quiver.Path.nil⟩)
  rw [hmul v v v Quiver.Path.nil Quiver.Path.nil, Quiver.Path.comp_nil, sub_self, zero_add] at h
  exact h

lemma base (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (hac : ∀ (v : V) (p : Quiver.Path v v), p.length = 0)
    (hmul : ∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
      e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩)
    (hzero : ∀ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d),
      b ≠ c → e ⟨a, b, p⟩ * e ⟨c, d, q⟩ = 0)
    (a b v : V) (p : Quiver.Path a b) :
    Dmap e (e ⟨a, b, p⟩) (e ⟨v, v, Quiver.Path.nil⟩) ∈ LinearMap.range (hochschildB2 A) := by
  by_cases hvb : v = b
  · subst hvb
    by_cases hab : a = v
    · subst hab
      obtain rfl := Quiver.Path.eq_nil_of_length_zero p (hac a p)
      exact base4 e hmul a
    · rw [base2 e hmul hzero a v p hab]
      exact Submodule.zero_mem _
  · by_cases hva : v = a
    · subst hva
      exact base3 e hmul hzero v b p hvb
    · exact base1 e hmul hzero a b v p hva hvb

lemma arrow (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (hac : ∀ (v : V) (p : Quiver.Path v v), p.length = 0)
    (hmul : ∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
      e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩)
    (hzero : ∀ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d),
      b ≠ c → e ⟨a, b, p⟩ * e ⟨c, d, q⟩ = 0)
    (c d : V) (α : c ⟶ d) (a b : V) (p : Quiver.Path a b) :
    Dmap e (e ⟨a, b, p⟩) (e ⟨c, d, α.toPath⟩) ∈ LinearMap.range (hochschildB2 A) := by
  by_cases hda : d = a
  · subst hda
    have hbc : b ≠ c := by
      rintro rfl
      have h := hac _ ((α.toPath).comp p)
      simp [Quiver.Path.length_comp] at h
    have h := rel_mem e (e ⟨d, b, p⟩) (e ⟨c, c, Quiver.Path.nil⟩) (e ⟨c, d, α.toPath⟩)
    rw [hzero d b c c p Quiver.Path.nil hbc, hmul c c d Quiver.Path.nil α.toPath,
      Quiver.Path.nil_comp, hmul c d b α.toPath p, Dmap_zero_left, zero_sub] at h
    have h2 := base e hac hmul hzero c b c ((α.toPath).comp p)
    have h3 := Submodule.sub_mem _ h h2
    rw [add_sub_cancel_right, Submodule.neg_mem_iff] at h3
    exact h3
  · have h := rel_mem e (e ⟨a, b, p⟩) (e ⟨c, d, α.toPath⟩) (e ⟨d, d, Quiver.Path.nil⟩)
    rw [hmul c d d α.toPath Quiver.Path.nil, Quiver.Path.comp_nil,
      hzero d d a b Quiver.Path.nil p hda, Dmap_zero_left, add_zero] at h
    have h1 : Dmap e (e ⟨a, b, p⟩ * e ⟨c, d, α.toPath⟩) (e ⟨d, d, Quiver.Path.nil⟩) ∈
        LinearMap.range (hochschildB2 A) := by
      by_cases hbc : b = c
      · subst hbc
        rw [hmul a b d p α.toPath]
        exact base e hac hmul hzero a d d _
      · rw [hzero a b c d p α.toPath hbc, Dmap_zero_left]
        exact Submodule.zero_mem _
    have h3 := Submodule.sub_mem _ h1 h
    rw [sub_sub_cancel] at h3
    exact h3

lemma general (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (hac : ∀ (v : V) (p : Quiver.Path v v), p.length = 0)
    (hmul : ∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
      e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩)
    (hzero : ∀ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d),
      b ≠ c → e ⟨a, b, p⟩ * e ⟨c, d, q⟩ = 0)
    (c d : V) (q : Quiver.Path c d) :
    ∀ (a b : V) (p : Quiver.Path a b),
      Dmap e (e ⟨a, b, p⟩) (e ⟨c, d, q⟩) ∈ LinearMap.range (hochschildB2 A) := by
  induction q with
  | nil =>
    intro a b p
    exact base e hac hmul hzero a b c p
  | @cons d' d'' q' β ih =>
    intro a b p
    rw [← Quiver.Path.comp_toPath_eq_cons, ← hmul c d' d'' q' β.toPath]
    apply mid_mem
    · by_cases hbc : b = c
      · subst hbc
        rw [hmul a b d' p q']
        exact arrow e hac hmul hzero d' d'' β a d' _
      · rw [hzero a b c d' p q' hbc, Dmap_zero_left]
        exact Submodule.zero_mem _
    · by_cases hda : d'' = a
      · subst hda
        rw [hmul d' d'' b β.toPath p]
        exact ih d' b _
      · rw [hzero d' d'' a b β.toPath p hda, Dmap_zero_left]
        exact Submodule.zero_mem _

lemma all_mem (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (hac : ∀ (v : V) (p : Quiver.Path v v), p.length = 0)
    (hmul : ∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
      e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩)
    (hzero : ∀ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d),
      b ≠ c → e ⟨a, b, p⟩ * e ⟨c, d, q⟩ = 0)
    (x y : A) : Dmap e x y ∈ LinearMap.range (hochschildB2 A) := by
  have hz : (Dmap e).compr₂ (LinearMap.range (hochschildB2 A)).mkQ = 0 := by
    apply LinearMap.ext_basis e e
    rintro ⟨a, b, p⟩ ⟨c, d, q⟩
    rw [LinearMap.compr₂_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
      LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact general e hac hmul hzero c d q a b p
  have h := LinearMap.congr_fun₂ hz x y
  rw [LinearMap.compr₂_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
    LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at h
  exact h

lemma ker_le (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (hac : ∀ (v : V) (p : Quiver.Path v v), p.length = 0)
    (hmul : ∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
      e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩)
    (hzero : ∀ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d),
      b ≠ c → e ⟨a, b, p⟩ * e ⟨c, d, q⟩ = 0) :
    LinearMap.ker (hochschildB1 A) ≤ LinearMap.range (hochschildB2 A) := by
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have key : ∀ w : A ⊗[ℂ] A, w - theta e (hochschildB1 A w) ∈
      LinearMap.range (hochschildB2 A) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [b1_tmul, ← Dmap_apply]
      exact all_mem e hac hmul hzero x y
    | add w1 w2 h1 h2 =>
      have h := Submodule.add_mem _ h1 h2
      rw [map_add, map_add]
      have hrw : w1 + w2 - (theta e (hochschildB1 A w1) + theta e (hochschildB1 A w2)) =
          w1 - theta e (hochschildB1 A w1) + (w2 - theta e (hochschildB1 A w2)) := by abel
      rw [hrw]
      exact h
  have h := key z
  rw [hz, map_zero, sub_zero] at h
  exact h

/-! ### The converse: an oriented cycle gives a nonzero class in `HH₁` -/

/-- Weight of a pair of basis paths `(p, q)`: the length of `q` when `p q` is a closed path. -/
noncomputable def wt [DecidableEq V] (i j : Σ (a : V) (b : V), Quiver.Path a b) : ℂ :=
  if i.2.1 = j.1 ∧ j.2.1 = i.1 then (j.2.2.length : ℂ) else 0

/-- The bilinear form `B(x, y) = Σ wt(p, q) xₚ y_q`. -/
noncomputable def Bw [DecidableEq V] (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A) :
    A →ₗ[ℂ] A →ₗ[ℂ] ℂ :=
  e.constr ℂ (fun i => e.constr ℂ (fun j => wt i j))

lemma Bw_basis [DecidableEq V] (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (i j : Σ (a : V) (b : V), Quiver.Path a b) : Bw e (e i) (e j) = wt i j := by
  rw [Bw, Module.Basis.constr_basis, Module.Basis.constr_basis]

lemma termT1 [DecidableEq V] (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (hmul : ∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
      e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩)
    (hzero : ∀ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d),
      b ≠ c → e ⟨a, b, p⟩ * e ⟨c, d, q⟩ = 0)
    (a1 a2 a3 a4 a5 a6 : V) (x : Quiver.Path a1 a2) (y : Quiver.Path a3 a4)
    (z : Quiver.Path a5 a6) :
    Bw e (e ⟨a1, a2, x⟩ * e ⟨a3, a4, y⟩) (e ⟨a5, a6, z⟩) =
      if a2 = a3 ∧ a4 = a5 ∧ a6 = a1 then (z.length : ℂ) else 0 := by
  by_cases h1 : a2 = a3
  · subst h1
    rw [hmul, Bw_basis]
    unfold wt
    by_cases h : a4 = a5 ∧ a6 = a1
    · rw [if_pos h, if_pos ⟨rfl, h⟩]
    · rw [if_neg h, if_neg (fun h' => h h'.2)]
  · rw [hzero _ _ _ _ x y h1, map_zero, LinearMap.zero_apply, if_neg (fun h => h1 h.1)]

lemma termT2 [DecidableEq V] (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (hmul : ∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
      e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩)
    (hzero : ∀ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d),
      b ≠ c → e ⟨a, b, p⟩ * e ⟨c, d, q⟩ = 0)
    (a1 a2 a3 a4 a5 a6 : V) (x : Quiver.Path a1 a2) (y : Quiver.Path a3 a4)
    (z : Quiver.Path a5 a6) :
    Bw e (e ⟨a1, a2, x⟩) (e ⟨a3, a4, y⟩ * e ⟨a5, a6, z⟩) =
      if a2 = a3 ∧ a4 = a5 ∧ a6 = a1 then ((y.length + z.length : ℕ) : ℂ) else 0 := by
  by_cases h2 : a4 = a5
  · subst h2
    rw [hmul, Bw_basis]
    unfold wt
    by_cases h : a2 = a3 ∧ a6 = a1
    · rw [if_pos h, if_pos ⟨h.1, rfl, h.2⟩, Quiver.Path.length_comp]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.2⟩)]
  · rw [hzero _ _ _ _ y z h2, map_zero, if_neg (fun h => h2 h.2.1)]

lemma termT3 [DecidableEq V] (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (hmul : ∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
      e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩)
    (hzero : ∀ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d),
      b ≠ c → e ⟨a, b, p⟩ * e ⟨c, d, q⟩ = 0)
    (a1 a2 a3 a4 a5 a6 : V) (x : Quiver.Path a1 a2) (y : Quiver.Path a3 a4)
    (z : Quiver.Path a5 a6) :
    Bw e (e ⟨a5, a6, z⟩ * e ⟨a1, a2, x⟩) (e ⟨a3, a4, y⟩) =
      if a2 = a3 ∧ a4 = a5 ∧ a6 = a1 then (y.length : ℂ) else 0 := by
  by_cases h3 : a6 = a1
  · subst h3
    rw [hmul, Bw_basis]
    unfold wt
    by_cases h : a2 = a3 ∧ a4 = a5
    · rw [if_pos h, if_pos ⟨h.1, h.2, rfl⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
  · rw [hzero _ _ _ _ z x h3, map_zero, LinearMap.zero_apply, if_neg (fun h => h3 h.2.2)]

lemma f_b2 [DecidableEq V] (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (hmul : ∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
      e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩)
    (hzero : ∀ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d),
      b ≠ c → e ⟨a, b, p⟩ * e ⟨c, d, q⟩ = 0) :
    TensorProduct.lift (Bw e) ∘ₗ hochschildB2 A = 0 := by
  have key : TensorProduct.curry (TensorProduct.curry
      (TensorProduct.lift (Bw e) ∘ₗ hochschildB2 A)) = 0 := by
    apply LinearMap.ext_basis e e
    rintro ⟨a1, a2, x⟩ ⟨a3, a4, y⟩
    apply e.ext
    rintro ⟨a5, a6, z⟩
    simp only [TensorProduct.curry_apply, LinearMap.comp_apply, b2_tmul, map_add, map_sub,
      TensorProduct.lift.tmul, LinearMap.zero_apply]
    rw [termT1 e hmul hzero, termT2 e hmul hzero, termT3 e hmul hzero]
    split_ifs
    · push_cast
      ring
    · ring
  apply TensorProduct.ext_threefold
  intro x y z
  have h := LinearMap.congr_fun (LinearMap.congr_fun₂ key x y) z
  simp only [TensorProduct.curry_apply, LinearMap.zero_apply] at h
  rw [h, LinearMap.zero_apply]

lemma cycle_ne (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A)
    (hmul : ∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
      e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩)
    (hzero : ∀ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d),
      b ≠ c → e ⟨a, b, p⟩ * e ⟨c, d, q⟩ = 0)
    (v : V) (p : Quiver.Path v v) (hp : p.length ≠ 0) :
    LinearMap.ker (hochschildB1 A) ≠ LinearMap.range (hochschildB2 A) := by
  classical
  intro heq
  have hz : e ⟨v, v, Quiver.Path.nil⟩ ⊗ₜ[ℂ] e ⟨v, v, p⟩ ∈ LinearMap.ker (hochschildB1 A) := by
    rw [LinearMap.mem_ker, b1_tmul, hmul v v v Quiver.Path.nil p, hmul v v v p Quiver.Path.nil,
      Quiver.Path.nil_comp, Quiver.Path.comp_nil, sub_self]
  rw [heq] at hz
  obtain ⟨w, hw⟩ := hz
  have h0 : TensorProduct.lift (Bw e) (hochschildB2 A w) = 0 := by
    rw [← LinearMap.comp_apply, f_b2 e hmul hzero, LinearMap.zero_apply]
  rw [hw, TensorProduct.lift.tmul, Bw_basis] at h0
  unfold wt at h0
  rw [if_pos ⟨rfl, rfl⟩] at h0
  exact hp (by exact_mod_cast h0)

end quiver

end OMA.P_mo_446683

theorem OMA.solution : type_of% @OMA.S_mo_446683.main := by
  intro V _ _ A _ _ e hmul hzero
  constructor
  · intro hac
    exact le_antisymm (OMA.P_mo_446683.ker_le e hac hmul hzero) OMA.P_mo_446683.range_le_ker
  · intro heq v p
    by_contra hp
    exact OMA.P_mo_446683.cycle_ne e hmul hzero v p hp heq
