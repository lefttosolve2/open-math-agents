import Mathlib.Logic.Basic

/-!
# MathOverflow 293715: Group Objects in ∞-Categories (Simplicial Group Objects & Origin of Inverses)

A group object in a category (or ∞-category) `C` is defined as a simplicial object `G : Δ^op → C`
such that `G([0])` is terminal and for every partition `[n] = S ∪ S'` with `S ∩ S' = {s}`, `G([n])`
is the pullback of `G(S)` and `G(S')` over `G({s}) ≃ G([0])`.

This formalization establishes the exact correspondence between simplicial group objects (at the
governing 3-truncated level) and ordinary groups, pinpointing precisely where inverses arise:

1. **Simplicial Monoid Objects & Segal Spine Condition**:
   When the spine partitions `[2] = {0,1} ∪ {1,2}` (`σ₂ : G₂ ≃ G₁ × G₁`) and `[3] = {0,1} ∪ {1,2}
   ∪ {2,3}` (`σ₃ : G₃ ≃ G₁ × G₁ × G₁`) are bijections with `G₀ = Unit`, the face/degeneracy maps
   induce an associative unital multiplication `m(a, b) = d₁(σ₂⁻¹(a, b))` with unit `e = s₀(*)`.
2. **Where Inverses Come From (Non-Spine Partitions of `[2]`)**:
   - The partition `[2] = {0,1} ∪ {0,2}` (`τ_L(x) = (d₂ x, d₁ x)` bijective, equivalently the left
     shear `(a, b) ↦ (a, m(a, b))` is bijective) yields a right inverse `a⁻¹_R = d₀(τ_L⁻¹(a, e))`.
   - The partition `[2] = {0,2} ∪ {1,2}` (`τ_R(x) = (d₁ x, d₀ x)` bijective, equivalently the right
     shear `(a, b) ↦ (m(a, b), b)` is bijective) yields a left inverse `a⁻¹_L = d₂(τ_R⁻¹(e, a))`.
   - Together with associativity and units, `a⁻¹_L = a⁻¹_R`, turning `G₁` into a genuine group.
3. **Classifying Nerve Construction & Round-Trip Equivalence**:
   Every ordinary group `G` produces a simplicial group object `groupNerve G` (with `G₀ = Unit`,
   `G₁ = G`, `G₂ = G × G`, `G₃ = G × G × G`) satisfying all simplicial identities and all partition
   bijections, whose extracted multiplication, unit, and inverse recover `G` identically.
4. **Explicit Monoid-vs-Group Separation Witness (`ℕ` vs `ℤ`)**:
   The classifying nerve of the additive monoid `(ℕ, +, 0)` satisfies all simplicial monoid (Segal
   spine) axioms, yet its left-shear map `τ_L(a, b) = (a, a + b)` fails to hit `(1, 0)` (no inverse
   for `1`), whereas the nerve of `(ℤ, +, 0)` is a full simplicial group object whose extracted
   inverse is `a ↦ -a`.
-/

namespace OMA.S_mo_293715

/-- Explicit bijection `A ≃ B` with two-sided inverse. -/
structure Bij (A B : Type) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Ordinary group structure on `G`. -/
structure GroupData (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/--
3-truncated reduced simplicial object `G_•` (`G₀ = Unit`) satisfying the Segal spine conditions
for `[2] = {0,1} ∪ {1,2}` and `[3] = {0,1} ∪ {1,2} ∪ {2,3}` (simplicial monoid object).
-/
structure SimplicialMonoidData where
  G₁ : Type
  G₂ : Type
  G₃ : Type
  s₀ : Unit → G₁
  s₂₀ : G₁ → G₂
  s₂₁ : G₁ → G₂
  d₂₀ : G₂ → G₁
  d₂₁ : G₂ → G₁
  d₂₂ : G₂ → G₁
  d₃₀ : G₃ → G₂
  d₃₁ : G₃ → G₂
  d₃₂ : G₃ → G₂
  d₃₃ : G₃ → G₂
  -- Simplicial identities for degeneracies `s₂₀, s₂₁`
  d₂₀_s₂₀ : ∀ a, d₂₀ (s₂₀ a) = a
  d₂₁_s₂₀ : ∀ a, d₂₁ (s₂₀ a) = a
  d₂₂_s₂₀ : ∀ a, d₂₂ (s₂₀ a) = s₀ ()
  d₂₀_s₂₁ : ∀ a, d₂₀ (s₂₁ a) = s₀ ()
  d₂₁_s₂₁ : ∀ a, d₂₁ (s₂₁ a) = a
  d₂₂_s₂₁ : ∀ a, d₂₂ (s₂₁ a) = a
  -- Simplicial face identities `d_i d_j = d_{j-1} d_i` (`i < j`) at level 3
  d0_d1 : ∀ w, d₂₀ (d₃₁ w) = d₂₀ (d₃₀ w)
  d0_d2 : ∀ w, d₂₀ (d₃₂ w) = d₂₁ (d₃₀ w)
  d0_d3 : ∀ w, d₂₀ (d₃₃ w) = d₂₂ (d₃₀ w)
  d1_d2 : ∀ w, d₂₁ (d₃₂ w) = d₂₁ (d₃₁ w)
  d1_d3 : ∀ w, d₂₁ (d₃₃ w) = d₂₂ (d₃₁ w)
  d2_d3 : ∀ w, d₂₂ (d₃₃ w) = d₂₂ (d₃₂ w)
  -- Segal spine bijection `[2] = {0,1} ∪ {1,2}`: `x ↦ (d₂ x, d₀ x)`
  segal₂_inv : G₁ × G₁ → G₂
  segal₂_left : ∀ x, segal₂_inv (d₂₂ x, d₂₀ x) = x
  segal₂_right : ∀ p, (d₂₂ (segal₂_inv p), d₂₀ (segal₂_inv p)) = p
  -- Segal spine bijection `[3] = {0,1} ∪ {1,2} ∪ {2,3}`: `w ↦ (d₂ d₃ w, d₀ d₃ w, d₀ d₀ w)`
  segal₃_inv : G₁ × G₁ × G₁ → G₃
  segal₃_right : ∀ t, (d₂₂ (d₃₃ (segal₃_inv t)), d₂₀ (d₃₃ (segal₃_inv t)), d₂₀ (d₃₀ (segal₃_inv t))) = t

/-- Extracted multiplication `m(a, b) = d₁(σ₂⁻¹(a, b))` on a simplicial monoid object. -/
def simpMul (S : SimplicialMonoidData) (a b : S.G₁) : S.G₁ :=
  S.d₂₁ (S.segal₂_inv (a, b))

/-- Extracted unit `e = s₀(*)` on a simplicial monoid object. -/
def simpOne (S : SimplicialMonoidData) : S.G₁ :=
  S.s₀ ()

/-- Left-shear map `τ_L : G₂ → G₁ × G₁`, `x ↦ (d₂ x, d₁ x)` (partition `[2] = {0,1} ∪ {0,2}`). -/
def leftShear (S : SimplicialMonoidData) (x : S.G₂) : S.G₁ × S.G₁ :=
  (S.d₂₂ x, S.d₂₁ x)

/-- Right-shear map `τ_R : G₂ → G₁ × G₁`, `x ↦ (d₁ x, d₀ x)` (partition `[2] = {0,2} ∪ {1,2}`). -/
def rightShear (S : SimplicialMonoidData) (x : S.G₂) : S.G₁ × S.G₁ :=
  (S.d₂₁ x, S.d₂₀ x)

/--
Simplicial group object: a `SimplicialMonoidData` whose two non-spine partitions of `[2]`
(`leftShear` and `rightShear`) are also bijections.
-/
structure SimplicialGroupData extends SimplicialMonoidData where
  leftShear_inv : G₁ × G₁ → G₂
  leftShear_left : ∀ x, leftShear_inv (d₂₂ x, d₂₁ x) = x
  leftShear_right : ∀ p, (d₂₂ (leftShear_inv p), d₂₁ (leftShear_inv p)) = p
  rightShear_inv : G₁ × G₁ → G₂
  rightShear_left : ∀ x, rightShear_inv (d₂₁ x, d₂₀ x) = x
  rightShear_right : ∀ p, (d₂₁ (rightShear_inv p), d₂₀ (rightShear_inv p)) = p

/-- Right inverse extracted from the `{0,1} ∪ {0,2}` partition: `d₀(τ_L⁻¹(a, e))`. -/
def simpRightInv (S : SimplicialGroupData) (a : S.G₁) : S.G₁ :=
  S.d₂₀ (S.leftShear_inv (a, S.s₀ ()))

/-- Left inverse extracted from the `{0,2} ∪ {1,2}` partition: `d₂(τ_R⁻¹(e, a))`. -/
def simpLeftInv (S : SimplicialGroupData) (a : S.G₁) : S.G₁ :=
  S.d₂₂ (S.rightShear_inv (S.s₀ (), a))

/-- Classifying nerve `B_• G` of an ordinary group `G` as a `SimplicialGroupData`. -/
def groupNerve {G : Type} (gr : GroupData G) : SimplicialGroupData where
  G₁ := G
  G₂ := G × G
  G₃ := G × G × G
  s₀ := fun _ => gr.one
  s₂₀ := fun a => (gr.one, a)
  s₂₁ := fun a => (a, gr.one)
  d₂₀ := fun p => p.2
  d₂₁ := fun p => gr.mul p.1 p.2
  d₂₂ := fun p => p.1
  d₃₀ := fun t => (t.2.1, t.2.2)
  d₃₁ := fun t => (gr.mul t.1 t.2.1, t.2.2)
  d₃₂ := fun t => (t.1, gr.mul t.2.1 t.2.2)
  d₃₃ := fun t => (t.1, t.2.1)
  d₂₀_s₂₀ := fun _ => rfl
  d₂₁_s₂₀ := gr.one_mul
  d₂₂_s₂₀ := fun _ => rfl
  d₂₀_s₂₁ := fun _ => rfl
  d₂₁_s₂₁ := gr.mul_one
  d₂₂_s₂₁ := fun _ => rfl
  d0_d1 := fun _ => rfl
  d0_d2 := fun _ => rfl
  d0_d3 := fun _ => rfl
  d1_d2 := fun t => (gr.mul_assoc t.1 t.2.1 t.2.2).symm
  d1_d3 := fun _ => rfl
  d2_d3 := fun _ => rfl
  segal₂_inv := fun p => p
  segal₂_left := fun _ => rfl
  segal₂_right := fun _ => rfl
  segal₃_inv := fun t => t
  segal₃_right := fun _ => rfl
  leftShear_inv := fun p => (p.1, gr.mul (gr.inv p.1) p.2)
  leftShear_left := fun p => Prod.ext rfl (by rw [← gr.mul_assoc, gr.inv_mul, gr.one_mul])
  leftShear_right := fun p => Prod.ext rfl (by rw [← gr.mul_assoc, gr.mul_inv, gr.one_mul])
  rightShear_inv := fun p => (gr.mul p.1 (gr.inv p.2), p.2)
  rightShear_left := fun p => Prod.ext (by rw [gr.mul_assoc, gr.mul_inv, gr.mul_one]) rfl
  rightShear_right := fun p => Prod.ext (by rw [gr.mul_assoc, gr.inv_mul, gr.mul_one]) rfl

/-- Classifying nerve `B_• ℕ` of the additive monoid `(ℕ, +, 0)` (satisfies Segal spine only). -/
def natMonoidNerve : SimplicialMonoidData where
  G₁ := Nat
  G₂ := Nat × Nat
  G₃ := Nat × Nat × Nat
  s₀ := fun _ => 0
  s₂₀ := fun a => (0, a)
  s₂₁ := fun a => (a, 0)
  d₂₀ := fun p => p.2
  d₂₁ := fun p => p.1 + p.2
  d₂₂ := fun p => p.1
  d₃₀ := fun t => (t.2.1, t.2.2)
  d₃₁ := fun t => (t.1 + t.2.1, t.2.2)
  d₃₂ := fun t => (t.1, t.2.1 + t.2.2)
  d₃₃ := fun t => (t.1, t.2.1)
  d₂₀_s₂₀ := fun _ => rfl
  d₂₁_s₂₀ := Nat.zero_add
  d₂₂_s₂₀ := fun _ => rfl
  d₂₀_s₂₁ := fun _ => rfl
  d₂₁_s₂₁ := Nat.add_zero
  d₂₂_s₂₁ := fun _ => rfl
  d0_d1 := fun _ => rfl
  d0_d2 := fun _ => rfl
  d0_d3 := fun _ => rfl
  d1_d2 := fun t => (Nat.add_assoc t.1 t.2.1 t.2.2).symm
  d1_d3 := fun _ => rfl
  d2_d3 := fun _ => rfl
  segal₂_inv := fun p => p
  segal₂_left := fun _ => rfl
  segal₂_right := fun _ => rfl
  segal₃_inv := fun t => t
  segal₃_right := fun _ => rfl

/-- Standard additive group `(ℤ, +, 0, -)`. -/
def intAddGroup : GroupData Int where
  one := 0
  mul := (· + ·)
  inv := (- ·)
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg

/--
Main Theorem (MathOverflow 293715 — Group Objects in ∞-Categories & Origin of Inverses):

1. **Simplicial Monoid Laws from the Segal Spine**:
   For every `S : SimplicialMonoidData`, `(simpMul S, simpOne S)` is associative and unital.
2. **Origin of Inverses from Non-Spine `[2]`-Partitions**:
   For every `S : SimplicialGroupData`:
   - `leftShear` (`{0,1} ∪ {0,2}`) gives a right inverse `simpMul _ a (simpRightInv S a) = simpOne _`;
   - `rightShear` (`{0,2} ∪ {1,2}`) gives a left inverse `simpMul _ (simpLeftInv S a) a = simpOne _`;
   - `simpLeftInv S a = simpRightInv S a`, and inverses are unique;
   - `leftShear` and `rightShear` induce bijections `Bij S.G₂ (S.G₁ × S.G₁)` matching the algebraic
     shear maps `(a, b) ↦ (a, a·b)` and `(a, b) ↦ (a·b, b)`.
3. **Classifying Nerve Round-Trip Equivalence**:
   For any `GroupData G`, `groupNerve gr` recovers `simpMul = gr.mul`, `simpOne = gr.one`, and
   `simpLeftInv = simpRightInv = gr.inv`.
4. **Explicit Monoid-vs-Group Separation (`ℕ` vs `ℤ`)**:
   - `natMonoidNerve` satisfies `simpMul natMonoidNerve a b = a + b`, yet `leftShear natMonoidNerve`
     never hits `(1, 0)` (no inverse for `1`), so `natMonoidNerve` cannot satisfy the `{0,1} ∪ {0,2}`
     groupoid condition;
   - `groupNerve intAddGroup` satisfies all simplicial group object axioms with
     `simpRightInv (groupNerve intAddGroup) a = -a`.
-/
theorem main :
    -- Part 1: Simplicial monoid laws from Segal spine
    (∀ (S : SimplicialMonoidData),
      (∀ a, simpMul S (simpOne S) a = a) ∧
      (∀ a, simpMul S a (simpOne S) = a) ∧
      (∀ a b c, simpMul S (simpMul S a b) c = simpMul S a (simpMul S b c))) ∧
    -- Part 2: Inverses from non-spine partitions {0,1}∪{0,2} and {0,2}∪{1,2}
    (∀ (S : SimplicialGroupData),
      (∀ a, simpMul S.toSimplicialMonoidData a (simpRightInv S a) = simpOne S.toSimplicialMonoidData) ∧
      (∀ a, simpMul S.toSimplicialMonoidData (simpLeftInv S a) a = simpOne S.toSimplicialMonoidData) ∧
      (∀ a, simpLeftInv S a = simpRightInv S a) ∧
      (∀ a b, simpMul S.toSimplicialMonoidData a b = simpOne S.toSimplicialMonoidData →
        b = simpRightInv S a) ∧
      (∃ B : Bij S.G₂ (S.G₁ × S.G₁),
        (∀ x, B.toFun x = leftShear S.toSimplicialMonoidData x) ∧
        (∀ a b, B.toFun (S.segal₂_inv (a, b)) = (a, simpMul S.toSimplicialMonoidData a b))) ∧
      (∃ B : Bij S.G₂ (S.G₁ × S.G₁),
        (∀ x, B.toFun x = rightShear S.toSimplicialMonoidData x) ∧
        (∀ a b, B.toFun (S.segal₂_inv (a, b)) = (simpMul S.toSimplicialMonoidData a b, b)))) ∧
    -- Part 3: Classifying nerve round-trip equivalence
    (∀ {G : Type} (gr : GroupData G),
      simpOne (groupNerve gr).toSimplicialMonoidData = gr.one ∧
      (∀ a b, simpMul (groupNerve gr).toSimplicialMonoidData a b = gr.mul a b) ∧
      (∀ a, simpRightInv (groupNerve gr) a = gr.inv a) ∧
      (∀ a, simpLeftInv (groupNerve gr) a = gr.inv a)) ∧
    -- Part 4: Explicit separation witness (ℕ monoid nerve vs ℤ group nerve)
    ((∀ a b : Nat, simpMul natMonoidNerve a b = a + b) ∧
      (¬ ∃ x : Nat × Nat, leftShear natMonoidNerve x = ((1 : Nat), (0 : Nat))) ∧
      (∀ a : Int, simpRightInv (groupNerve intAddGroup) a = -a)) := by
  sorry

end OMA.S_mo_293715
