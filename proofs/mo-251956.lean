import OMAStatements.S_mo_251956
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by
  intro n hn G hfin hcomm hfix
  classical
  let S : Set (Matrix (Fin n) (Fin n) ℂ) :=
    {A | ∃ g ∈ G, ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = A}
  have hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    have := congrArg (fun u : Matrix.GeneralLinearGroup (Fin n) ℂ => (u : Matrix (Fin n) (Fin n) ℂ))
      (hcomm g hg h hh)
    simpa using this
  let R := Algebra.adjoin ℂ S
  letI : CommRing R := Algebra.adjoinCommRingOfComm ℂ hS
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nontrivial R := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  haveI : FiniteDimensional ℂ R :=
    Module.Finite.of_injective (R.val.toLinearMap) Subtype.val_injective
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  have mem : ∀ g ∈ G,
      ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈ R :=
    fun g hg => Algebra.subset_adjoin ⟨g, hg, rfl⟩
  let f : G →* R ⧸ m :=
    { toFun := fun g => Ideal.Quotient.mk m
        ⟨((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ), mem g g.2⟩
      map_one' := by
        rw [← map_one (Ideal.Quotient.mk m)]
        congr 1
      map_mul' := fun a b => by
        rw [← map_mul]
        congr 1 }
  have key : ∀ c : G, f c = 1 → c = 1 := by
    intro c hc
    by_contra hne
    have hu := hfix c c.2 (fun h => hne (Subtype.ext h))
    let x : R := ⟨((c : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1,
      Subalgebra.sub_mem _ (mem c c.2) (Subalgebra.one_mem _)⟩
    have hxm : x ∈ m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hx : x = (⟨_, mem c c.2⟩ : R) - 1 := Subtype.ext (by simp [x])
      rw [hx, map_sub, map_one]
      exact sub_eq_zero.mpr hc
    have hinj : Function.Injective (LinearMap.mulLeft ℂ x) := by
      intro y z hyz
      have h1 : (x : Matrix (Fin n) (Fin n) ℂ) * (y : Matrix (Fin n) (Fin n) ℂ) =
          (x : Matrix (Fin n) (Fin n) ℂ) * (z : Matrix (Fin n) (Fin n) ℂ) :=
        congrArg Subtype.val hyz
      exact Subtype.ext (hu.mul_left_cancel h1)
    obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
    have hxy : x * y = 1 := by simpa using hy
    have hxu : IsUnit x := ⟨⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hxm hxu)
  have hf : Function.Injective f := by
    intro a b hab
    have h1 : f (a * b⁻¹) = 1 := by rw [map_mul, hab, ← map_mul, mul_inv_cancel, map_one]
    exact mul_inv_eq_one.mp (key _ h1)
  exact isCyclic_of_subgroup_isDomain f hf
