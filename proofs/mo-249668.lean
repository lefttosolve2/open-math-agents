import OMAStatements.S_mo_249668
import Mathlib

namespace OMA.W279

def U (R : Type) [CommRing R] : Multiplicative R →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun x := ⟨!![1, Multiplicative.toAdd x; 0, 1], by simp [Matrix.det_fin_two]⟩
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := Subtype.ext (by
    change !![1, Multiplicative.toAdd (x * y); 0, 1] =
      !![1, Multiplicative.toAdd x; 0, 1] * !![1, Multiplicative.toAdd y; 0, 1]
    simp [add_comm])

lemma U_entry (R : Type) [CommRing R] (x : Multiplicative R) :
    ((U R x : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 =
      Multiplicative.toAdd x := rfl

lemma free_comm_cyclic {G : Type*} [Group G] [IsFreeGroup G] (hc : ∀ a b : G, a * b = b * a) :
    IsCyclic G := by
  classical
  by_cases h : ∃ x y : IsFreeGroup.Generators G, x ≠ y
  · exfalso
    obtain ⟨x, y, hxy⟩ := h
    let f : IsFreeGroup.Generators G → Equiv.Perm (Fin 3) := fun z =>
      if z = x then Equiv.swap 0 1 else if z = y then Equiv.swap 1 2 else 1
    have := congrArg (IsFreeGroup.lift f) (hc (IsFreeGroup.of x) (IsFreeGroup.of y))
    have e1 : f x = Equiv.swap 0 1 := if_pos rfl
    have e2 : f y = Equiv.swap 1 2 := by simp [f, Ne.symm hxy]
    rw [map_mul, map_mul, IsFreeGroup.lift_of, IsFreeGroup.lift_of, e1, e2] at this
    exact absurd this (by decide)
  · push Not at h
    rcases isEmpty_or_nonempty (IsFreeGroup.Generators G) with he | hn
    · have e : MonoidHom.id G = 1 := IsFreeGroup.ext_hom (fun a => he.elim a)
      have : Subsingleton G := ⟨fun a b => by
        have ha := congrArg (fun φ : G →* G => φ a) e
        have hb := congrArg (fun φ : G →* G => φ b) e
        simp at ha hb
        rw [ha, hb]⟩
      infer_instance
    · obtain ⟨x⟩ := hn
      have : Unique (IsFreeGroup.Generators G) := ⟨⟨x⟩, fun z => h z x⟩
      exact isCyclic_of_surjective (IsFreeGroup.toFreeGroup G).symm
        (IsFreeGroup.toFreeGroup G).symm.surjective

lemma not_free {R : Type} [CommRing R] (x y : R)
    (hli : ∀ m n : ℤ, m • x + n • y = 0 → m = 0 ∧ n = 0)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R)) (hH : H.FiniteIndex) :
    ¬ IsFreeGroup H := by
  intro hF
  obtain ⟨p, hp0, -, hp⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero hH.index_ne_zero (U R (Multiplicative.ofAdd x))
  obtain ⟨q, hq0, -, hq⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero hH.index_ne_zero (U R (Multiplicative.ofAdd y))
  let A : Subgroup H := (U R).range.comap H.subtype
  have hA : IsCyclic A := free_comm_cyclic (G := A) (fun a b => by
    obtain ⟨s, hs⟩ := a.2
    obtain ⟨t, ht⟩ := b.2
    apply Subtype.ext; apply Subtype.ext
    simp only [Subgroup.coe_mul]
    change H.subtype a.1 * H.subtype b.1 = H.subtype b.1 * H.subtype a.1
    rw [← hs, ← ht, ← map_mul, ← map_mul, mul_comm])
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A)
  let a : A := ⟨⟨_, hp⟩, ⟨_, map_pow (U R) _ p⟩⟩
  let b : A := ⟨⟨_, hq⟩, ⟨_, map_pow (U R) _ q⟩⟩
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
  have hab : a ^ s = b ^ r := by
    rw [← hr, ← hs, ← zpow_mul, ← zpow_mul, mul_comm]
  have key : ∀ (c : A) (k : ℤ), (((c ^ k : A) : H) : Matrix.SpecialLinearGroup (Fin 2) R) =
      ((c : H) : Matrix.SpecialLinearGroup (Fin 2) R) ^ k := by
    intro c k; simp
  have h2 := congrArg (fun z : A => (((z : H) : Matrix.SpecialLinearGroup (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R) 0 1) hab
  simp only [key] at h2
  change (((U R (Multiplicative.ofAdd x)) ^ p) ^ s : Matrix.SpecialLinearGroup (Fin 2) R) 0 1 =
    (((U R (Multiplicative.ofAdd y)) ^ q) ^ r : Matrix.SpecialLinearGroup (Fin 2) R) 0 1 at h2
  rw [← map_pow (U R), ← map_pow (U R), ← map_zpow (U R), ← map_zpow (U R), U_entry, U_entry] at h2
  simp only [toAdd_zpow, toAdd_pow, toAdd_ofAdd] at h2
  have h3 := hli (s * p) (-(r * q)) (by
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    exact h2)
  have hs0 : s = 0 := by
    rcases mul_eq_zero.mp h3.1 with h | h
    · exact h
    · exact absurd h (by exact_mod_cast hp0.ne')
  have hr0 : r = 0 := by
    have := neg_eq_zero.mp h3.2
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (by exact_mod_cast hq0.ne')
  subst hr0
  have ha1 : a = 1 := by rw [← hr, zpow_zero]
  have h4 := congrArg (fun z : A => (((z : H) : Matrix.SpecialLinearGroup (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R) 0 1) ha1
  change ((U R (Multiplicative.ofAdd x)) ^ p : Matrix.SpecialLinearGroup (Fin 2) R) 0 1 = _ at h4
  rw [← map_pow (U R), U_entry] at h4
  simp at h4
  have h5 := hli p 0 (by rw [zero_smul, add_zero, zsmul_eq_mul]; exact_mod_cast h4)
  omega

end OMA.W279

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249668.main) := by
  rintro (⟨H, hH, hF⟩ | ⟨K, _, _, hK, H, hH, hF⟩)
  · refine OMA.W279.not_free (1 : GaussianInt) ⟨0, 1⟩ ?_ H hH hF
    intro m n h
    have h1 := congrArg Zsqrtd.re h
    have h2 := congrArg Zsqrtd.im h
    simp at h1 h2
    exact ⟨h1, h2⟩
  · let b := NumberField.RingOfIntegers.basis K
    have hc : 1 < Fintype.card (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)) := by
      rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank]
      omega
    obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hc
    have hli : LinearIndependent ℤ ![b i, b j] := by
      have := b.linearIndependent.comp ![i, j] (by
        intro k l hkl; fin_cases k <;> fin_cases l <;> simp_all [Ne.symm hij])
      convert this using 1
      ext k; fin_cases k <;> rfl
    exact OMA.W279.not_free (b i) (b j) (LinearIndependent.pair_iff.mp hli) H hH hF
