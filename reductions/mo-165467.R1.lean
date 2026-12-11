import OMAStatements.S_mo_165467

-- Reduction mo-165467.R1 of Finitely presented group in which every element is conjugate to its square
-- Credit: @para1lel
-- A single cyclic subgroup meeting every conjugacy class lets one added relation
-- impose the square-conjugacy property on the entire quotient.

namespace OMA.R_mo_165467_R1

/-- Find a finitely presented perfect group with an infinite-order element whose
cyclic subgroup meets every conjugacy class, a restricted form of Kourovka 8.8(b). -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ commutator G = ⊤ ∧
    ∃ a : G, orderOf a = 0 ∧ ∀ g : G, ∃ n : ℤ, IsConj g (a ^ n)

/-- In such a group, find one conjugator for which imposing the doubling relation
does not kill the element that supplies the cyclic conjugacy cover. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.IsFinitelyPresented G], commutator G = ⊤ →
    ∀ a : G, orderOf a = 0 → (∀ g : G, ∃ n : ℤ, IsConj g (a ^ n)) →
      ∃ t : G, a ∉ Subgroup.normalClosure ({t * a * t⁻¹ * (a ^ 2)⁻¹} : Set G)

variable {G Q : Type} [Group G] [Group Q]

/-- A surjective image retains the same cyclic conjugacy cover. -/
theorem cyclicCover_image {a : G} (cover : ∀ g : G, ∃ n : ℤ, IsConj g (a ^ n))
    (f : G →* Q) (hf : Function.Surjective f) (q : Q) :
    ∃ n : ℤ, IsConj q (f a ^ n) := by
  obtain ⟨g, rfl⟩ := hf q
  obtain ⟨n, hn⟩ := cover g
  exact ⟨n, by simpa only [map_zpow] using f.map_isConj hn⟩

/-- Squaring one covering element up to conjugacy suffices for the full group. -/
theorem squareConj_of_cyclicCover {a : G} (cover : ∀ g : G, ∃ n : ℤ, IsConj g (a ^ n))
    (ha : IsConj a (a ^ 2)) (g : G) : IsConj g (g ^ 2) := by
  obtain ⟨n, hn⟩ := cover g
  obtain ⟨t, ht⟩ := isConj_iff.mp ha
  have hpow : (a ^ 2) ^ n = (a ^ n) ^ 2 := by
    simp only [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]
    rw [mul_comm (2 : ℤ) n]
  have hrep : IsConj (a ^ n) ((a ^ n) ^ 2) :=
    isConj_iff.mpr ⟨t, by rw [← conj_zpow, ht, hpow]⟩
  exact hn.trans (hrep.trans ((hn.pow 2).symm))

/-- If any nontrivial square-conjugate quotient exists, a single doubling relator
already gives a quotient in which the covering element survives. -/
theorem survival_of_squareConj_quotient [Nontrivial Q] {a : G}
    (cover : ∀ g : G, ∃ n : ℤ, IsConj g (a ^ n))
    (f : G →* Q) (hf : Function.Surjective f) (sq : ∀ q : Q, IsConj q (q ^ 2)) :
    ∃ t : G, a ∉ Subgroup.normalClosure ({t * a * t⁻¹ * (a ^ 2)⁻¹} : Set G) := by
  have ha : f a ≠ 1 := by
    intro ha
    obtain ⟨q, hq⟩ := exists_ne (1 : Q)
    obtain ⟨n, hn⟩ := cyclicCover_image cover f hf q
    apply hq
    exact isConj_one_left.mp (by simpa only [ha, one_zpow] using hn)
  obtain ⟨u, hu⟩ := isConj_iff.mp (sq (f a))
  obtain ⟨t, rfl⟩ := hf u
  let r := t * a * t⁻¹ * (a ^ 2)⁻¹
  have hr : r ∈ f.ker := by
    change f (t * a * t⁻¹ * (a ^ 2)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, hu, mul_inv_cancel]
  have hker : Subgroup.normalClosure ({r} : Set G) ≤ f.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hr)
  exact ⟨t, fun h => ha (hker h)⟩

/-- Adding the single doubling relation yields a nontrivial finitely presented
square-conjugate quotient whenever the covering element survives. -/
theorem finitelyPresented_squareConj_quotient [Group.IsFinitelyPresented G] {a t : G}
    (cover : ∀ g : G, ∃ n : ℤ, IsConj g (a ^ n))
    (survives : a ∉ Subgroup.normalClosure ({t * a * t⁻¹ * (a ^ 2)⁻¹} : Set G)) :
    ∃ (Q : Type) (_ : Group Q), Nontrivial Q ∧ Group.IsFinitelyPresented Q ∧
      (∃ f : G →* Q, Function.Surjective f) ∧ ∀ q : Q, IsConj q (q ^ 2) := by
  let r := t * a * t⁻¹ * (a ^ 2)⁻¹
  let N := Subgroup.normalClosure ({r} : Set G)
  let f := QuotientGroup.mk' N
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
  have hr : f r = 1 := by
    change r ∈ f.ker
    rw [QuotientGroup.ker_mk']
    exact Subgroup.subset_normalClosure (Set.mem_singleton r)
  have hfa : f a ≠ 1 := by
    intro ha
    apply survives
    change a ∈ N
    rw [← QuotientGroup.ker_mk' N]
    exact ha
  have hsq : IsConj (f a) (f a ^ 2) := by
    apply isConj_iff.mpr
    refine ⟨f t, mul_inv_eq_one.mp ?_⟩
    simpa only [r, map_mul, map_inv, map_pow] using hr
  refine ⟨G ⧸ N, inferInstance, ⟨⟨f a, 1, hfa⟩⟩, ?_, ⟨f, hf⟩, ?_⟩
  · exact Group.IsFinitelyPresented.quotient N ⟨{r}, Set.finite_singleton r, rfl⟩
  · exact squareConj_of_cyclicCover (cyclicCover_image cover f hf) hsq

theorem main : H1 → H2 → type_of% @OMA.S_mo_165467.main := by
  intro h1 h2
  obtain ⟨G, hG, hfp, hperfect, a, ha, cover⟩ := h1
  let _ : Group G := hG
  let _ : Group.IsFinitelyPresented G := hfp
  obtain ⟨t, ht⟩ := h2 G hperfect a ha cover
  obtain ⟨Q, hQ, hnontriv, hQfp, _, hsq⟩ := finitelyPresented_squareConj_quotient cover ht
  exact ⟨Q, hQ, hnontriv, hQfp, hsq⟩

end OMA.R_mo_165467_R1
