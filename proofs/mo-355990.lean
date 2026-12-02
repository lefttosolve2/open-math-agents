import OMAStatements.S_mo_355990
import Mathlib

open DihedralGroup

/-- Finitely generated subgroups of a power of a finite group are finite. -/
theorem OMA.aux_355990_lf {ι H : Type} [Group H] [Finite H] (S : Finset (ι → H)) :
    (Subgroup.closure (S : Set (ι → H)) : Set (ι → H)).Finite := by
  classical
  let T : Subgroup (ι → H) :=
    { carrier := {f | ∀ i j, (∀ s ∈ S, s i = s j) → f i = f j}
      mul_mem' := by
        intro f g hf hg i j h
        simp only [Pi.mul_apply, hf i j h, hg i j h]
      one_mem' := by
        intro i j _
        rfl
      inv_mem' := by
        intro f hf i j h
        simp only [Pi.inv_apply, hf i j h] }
  have hle : Subgroup.closure (S : Set (ι → H)) ≤ T := by
    rw [Subgroup.closure_le]
    intro s hs i j h
    exact h s hs
  have hT : (T : Set (ι → H)).Finite := by
    let Φ : (ι → H) → ((S → H) → H) := fun f v =>
      if h : ∃ i, ∀ s : S, s.1 i = v s then f h.choose else 1
    apply Set.Finite.of_finite_image (f := Φ) (Set.toFinite _)
    intro f hf g hg hfg
    funext i
    have hex : ∃ i', ∀ s : S, s.1 i' = (fun s : S => s.1 i) s := ⟨i, fun _ => rfl⟩
    have h1 := congrFun hfg (fun s : S => s.1 i)
    simp only [Φ, dif_pos hex] at h1
    have hc : ∀ s ∈ S, s hex.choose = s i := fun s hs => hex.choose_spec ⟨s, hs⟩
    rw [← hf _ _ hc, ← hg _ _ hc]
    exact h1
  exact hT.subset hle

/-- The generalized dihedral group of the group of sequences in `ZMod 3`. -/
def OMA.aux_355990_D : Subgroup (ℕ → DihedralGroup 3) where
  carrier := {f | (∀ i, ∃ u, f i = r u) ∨ (∀ i, ∃ u, f i = sr u)}
  mul_mem' := by
    rintro f g (hf | hf) (hg | hg)
    · left; intro i; obtain ⟨u, hu⟩ := hf i; obtain ⟨v, hv⟩ := hg i
      exact ⟨u + v, by simp [hu, hv]⟩
    · right; intro i; obtain ⟨u, hu⟩ := hf i; obtain ⟨v, hv⟩ := hg i
      exact ⟨v - u, by simp [hu, hv]⟩
    · right; intro i; obtain ⟨u, hu⟩ := hf i; obtain ⟨v, hv⟩ := hg i
      exact ⟨u + v, by simp [hu, hv]⟩
    · left; intro i; obtain ⟨u, hu⟩ := hf i; obtain ⟨v, hv⟩ := hg i
      exact ⟨v - u, by simp [hu, hv]⟩
  one_mem' := Or.inl fun i => ⟨0, rfl⟩
  inv_mem' := by
    rintro f (hf | hf)
    · left; intro i; obtain ⟨u, hu⟩ := hf i
      exact ⟨-u, by simp [hu]⟩
    · right; intro i; obtain ⟨u, hu⟩ := hf i
      exact ⟨u, by simp [hu]⟩

theorem OMA.aux_355990_key (x : OMA.aux_355990_D) (hx : ∀ i, ∃ u, x.1 i = sr u)
    (y : OMA.aux_355990_D) (hxy : x * y = y * x) : y = 1 ∨ y = x := by
  have F1 : ∀ u v : ZMod 3, (sr u : DihedralGroup 3) * r v = r v * sr u → v = 0 := by decide
  have F2 : ∀ u v : ZMod 3, (sr u : DihedralGroup 3) * sr v = sr v * sr u → u = v := by decide
  have hi : ∀ i, x.1 i * y.1 i = y.1 i * x.1 i := fun i =>
    congrFun (congrArg Subtype.val hxy) i
  rcases y.2 with hy | hy
  · left
    apply Subtype.ext
    funext i
    obtain ⟨u, hu⟩ := hx i
    obtain ⟨v, hv⟩ := hy i
    have h := hi i
    rw [hu, hv] at h
    have hv0 := F1 u v h
    show y.1 i = 1
    rw [hv, hv0]
    rfl
  · right
    apply Subtype.ext
    funext i
    obtain ⟨u, hu⟩ := hx i
    obtain ⟨v, hv⟩ := hy i
    have h := hi i
    rw [hu, hv] at h
    have huv := F2 u v h
    rw [hu, hv, huv]

theorem OMA.solution : type_of% @OMA.S_mo_355990.main := by
  classical
  refine ⟨OMA.aux_355990_D, inferInstance, ?_, ?_, ⟨6, by norm_num, ?_⟩, ?_⟩
  · -- infinite
    refine Infinite.of_injective (fun n : ℕ =>
      (⟨fun i => r (if i = n then 1 else 0), Or.inl fun i => ⟨_, rfl⟩⟩ : OMA.aux_355990_D)) ?_
    intro n m h
    have h1 := congrFun (congrArg Subtype.val h) n
    simp only [if_true] at h1
    by_contra hne
    rw [if_neg hne] at h1
    revert h1
    decide
  · -- locally finite
    rintro H ⟨S, rfl⟩
    apply Set.finite_coe_iff.mpr
    have hle : Subgroup.closure (S : Set OMA.aux_355990_D) ≤
        (Subgroup.closure ((S.image Subtype.val : Finset (ℕ → DihedralGroup 3)) :
          Set (ℕ → DihedralGroup 3))).comap OMA.aux_355990_D.subtype := by
      rw [Subgroup.closure_le]
      intro s hs
      apply Subgroup.subset_closure
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨s, hs, rfl⟩
    have h1 : Subtype.val '' ((Subgroup.closure (S : Set OMA.aux_355990_D) :
        Subgroup OMA.aux_355990_D) : Set OMA.aux_355990_D) ⊆
        (Subgroup.closure ((S.image Subtype.val : Finset (ℕ → DihedralGroup 3)) :
          Set (ℕ → DihedralGroup 3)) : Set (ℕ → DihedralGroup 3)) := by
      rintro _ ⟨g, hg, rfl⟩
      exact hle hg
    exact ((OMA.aux_355990_lf _).subset h1).of_finite_image Subtype.val_injective.injOn
  · -- exponent 6
    intro g
    apply Subtype.ext
    funext i
    have h6 : ∀ x : DihedralGroup 3, x ^ 6 = 1 := by decide
    exact h6 (g.1 i)
  · -- directly indecomposable
    rintro A B _ _ ⟨e⟩
    have hcomm : ∀ (a : A) (b : B), e.symm (a, 1) * e.symm (1, b) = e.symm (1, b) * e.symm (a, 1) := by
      intro a b
      rw [← map_mul, ← map_mul]
      simp
    by_cases hA : ∃ a : A, ∀ i, ∃ u, (e.symm (a, 1)).1 i = sr u
    · right
      obtain ⟨a0, ha0⟩ := hA
      have hb1 : ∀ b : B, b = 1 := by
        intro b
        rcases OMA.aux_355990_key _ ha0 _ (hcomm a0 b) with h | h
        · have h2 := congrArg e h
          simp only [MulEquiv.apply_symm_apply, map_one, Prod.mk_eq_one] at h2
          exact h2.2
        · have h2 := e.symm.injective h
          simp only [Prod.mk.injEq] at h2
          exact h2.2
      exact ⟨fun b b' => by rw [hb1 b, hb1 b']⟩
    by_cases hB : ∃ b : B, ∀ i, ∃ u, (e.symm (1, b)).1 i = sr u
    · left
      obtain ⟨b0, hb0⟩ := hB
      have ha1 : ∀ a : A, a = 1 := by
        intro a
        rcases OMA.aux_355990_key _ hb0 _ (hcomm a b0).symm with h | h
        · have h2 := congrArg e h
          simp only [MulEquiv.apply_symm_apply, map_one, Prod.mk_eq_one] at h2
          exact h2.1
        · have h2 := e.symm.injective h
          simp only [Prod.mk.injEq] at h2
          exact h2.1
      exact ⟨fun a a' => by rw [ha1 a, ha1 a']⟩
    · exfalso
      -- every element is then a rotation, but there is a reflection
      let s0 : OMA.aux_355990_D := ⟨fun _ => sr 0, Or.inr fun _ => ⟨0, rfl⟩⟩
      have hs : s0 = e.symm ((e s0).1, 1) * e.symm (1, (e s0).2) := by
        rw [← map_mul]
        simp
      have hrA : ∀ i, ∃ u, (e.symm ((e s0).1, 1)).1 i = r u := by
        rcases (e.symm ((e s0).1, 1)).2 with h | h
        · exact h
        · exact absurd ⟨_, h⟩ hA
      have hrB : ∀ i, ∃ u, (e.symm (1, (e s0).2)).1 i = r u := by
        rcases (e.symm (1, (e s0).2)).2 with h | h
        · exact h
        · exact absurd ⟨_, h⟩ hB
      obtain ⟨u, hu⟩ := hrA 0
      obtain ⟨v, hv⟩ := hrB 0
      have h0 : s0.1 0 = (e.symm ((e s0).1, 1)).1 0 * (e.symm (1, (e s0).2)).1 0 :=
        congrFun (congrArg Subtype.val hs) 0
      rw [hu, hv] at h0
      simp [s0] at h0
