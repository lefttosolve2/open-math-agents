import OMAStatements.S_mo_254524

/-!
Lozio. A syzygy class represents every first factor by pushforward.
Positive-degree dimension shifting is bijective, so balance gives
the unique factorization on sets and preserves addition.
-/

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits OMA.S_mo_254524

namespace Lozio

universe w v u z

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

lemma lift_class {S : ShortComplex C} (h : S.ShortExact) [Projective S.X₂] (Y : C)
    (n : ℕ) {m : ℕ} (hm : 1 + n = m) (b : Ext S.X₃ Y m) :
    ∃ a : Ext S.X₁ Y n, h.extClass.comp a hm = b := by
  apply Ext.contravariant_sequence_exact₃ h Y b _ hm
  suffices hh : ∀ a : Ext S.X₂ Y m, a = 0 from hh _
  rw [show m = n+1 by omega]
  exact fun a => Ext.eq_zero_of_projective a

lemma shift_inj {S : ShortComplex C} (h : S.ShortExact) [Projective S.X₂] (Y : C)
    {n m : ℕ} (hn : 0 < n) (hm : 1 + n = m) :
    Function.Injective (h.extClass.precomp Y hm) := by
  intro a b hab
  have hh : h.extClass.comp (a-b) hm = 0 := by
    change (h.extClass.precomp Y hm) (a-b) = 0
    rw [map_sub,hab,sub_self]
  obtain ⟨x,hx⟩ := Ext.contravariant_sequence_exact₁ h Y (a-b) hm hh
  have hz : x = 0 := by
    cases n with
    | zero => omega
    | succ k => exact Ext.eq_zero_of_projective _
  rw [hz,Ext.comp_zero] at hx
  exact sub_eq_zero.mp hx.symm

lemma syzygy [EnoughProjectives C] (X : C) (p : ℕ) :
    ∃ (K : C) (e : Ext X K p),
      (∀ (A : C) (a : Ext X A p), ∃ f : K ⟶ A, e.comp (Ext.mk₀ f) (add_zero p) = a) ∧
      ∀ (Y : C) (q : ℕ), 0 < q → Function.Bijective (e.precomp Y (rfl : p+q = p+q)) := by
  induction p generalizing X with
  | zero =>
    refine ⟨X,Ext.mk₀ (𝟙 X),?_,?_⟩
    · intro A a
      exact ⟨Ext.addEquiv₀ a,by rw [Ext.mk₀_addEquiv₀_apply]; exact Ext.mk₀_id_comp a⟩
    · intro Y q _
      have aux (m : ℕ) (hm : 0+q = m) :
          Function.Bijective ((Ext.mk₀ (𝟙 X)).precomp Y hm) := by
        have hmq : q = m := by omega
        cases hmq
        exact ⟨fun a b h => (Ext.mk₀_id_comp a).symm.trans (h.trans (Ext.mk₀_id_comp b)),
          fun a => ⟨a,Ext.mk₀_id_comp a⟩⟩
      exact aux _ rfl
  | succ p ih =>
    let S := ShortComplex.mk (kernel.ι (Projective.π X)) (Projective.π X) (by simp)
    have h : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (Projective.π X))
        (by dsimp [S]; infer_instance) (by dsimp [S]; infer_instance)
    have : Projective S.X₂ := by dsimp [S]; infer_instance
    obtain ⟨K,e,hl,hiso⟩ := ih S.X₁
    let d := h.extClass.comp e (add_comm 1 p)
    refine ⟨K,d,?_,?_⟩
    · intro A a
      obtain ⟨b,hb⟩ := lift_class h A p (add_comm 1 p) a
      obtain ⟨f,hf⟩ := hl A b
      refine ⟨f,?_⟩
      unfold d
      rw [Ext.comp_assoc_of_third_deg_zero,hf]
      exact hb
    · intro Y q hq
      have hh : 1+(p+q) = p+1+q := by omega
      have eq : ∀ a : Ext K Y q, d.comp a rfl = h.extClass.comp (e.comp a rfl) hh :=
        fun a => Ext.comp_assoc h.extClass e a (add_comm 1 p) rfl (by omega)
      constructor
      · intro a b hab
        change d.comp a rfl = d.comp b rfl at hab
        rw [eq,eq] at hab
        exact (hiso Y q hq).1 (shift_inj h Y (by omega) hh hab)
      · intro x
        obtain ⟨a,ha⟩ := lift_class h Y _ hh x
        obtain ⟨b,hb⟩ := (hiso Y q hq).2 a
        change e.comp b rfl = a at hb
        exact ⟨b,(eq b).trans (by rw [hb]; exact ha)⟩

lemma cowedge [EnoughProjectives C] (X Y : C) (p q : ℕ)
    (D : Type z) (c : ∀ A : C, Ext X A p → Ext A Y q → D)
    (bal : BalancedFamily X Y p q c) :
    ∃! k : Ext X Y (p+q) → D,
      ∀ (A : C) (a : Ext X A p) (b : Ext A Y q), k (a.comp b rfl) = c A a b := by
  by_cases hq : q = 0
  · subst q
    refine ⟨fun a => c Y a (Ext.mk₀ (𝟙 Y)),?_,?_⟩
    · intro A a b
      have hh := bal A Y (Ext.addEquiv₀ b) a (Ext.mk₀ (𝟙 Y))
      rw [Ext.mk₀_addEquiv₀_apply,Ext.comp_mk₀_id] at hh
      exact hh
    · intro k hk
      funext a
      have hh := hk Y a (Ext.mk₀ (𝟙 Y))
      rw [Ext.comp_mk₀_id] at hh
      exact hh
  obtain ⟨K,e,hl,hiso⟩ := syzygy X p
  let L := Equiv.ofBijective _ (hiso Y q (by omega))
  refine ⟨fun z => c K e (L.symm z),?_,?_⟩
  · intro A a b
    obtain ⟨f,rfl⟩ := hl A a
    rw [bal K A f e b,Ext.comp_assoc_of_second_deg_zero]
    exact congrArg (c K e) (L.symm_apply_apply _)
  · intro k hk
    funext y
    obtain ⟨b,rfl⟩ := L.surjective y
    rw [L.symm_apply_apply]
    exact hk K e b

lemma additive [EnoughProjectives C] (X Y : C) (p q : ℕ)
    (D : Type z) [AddCommGroup D] (c : ∀ A : C, Ext X A p →+ Ext A Y q →+ D)
    (bal : BalancedFamily X Y p q (fun A a b => c A a b)) :
    ∃! k : Ext X Y (p+q) →+ D,
      ∀ (A : C) (a : Ext X A p) (b : Ext A Y q), k (a.comp b rfl) = c A a b := by
  obtain ⟨k,hk,huniq⟩ := cowedge X Y p q D (fun A a b => c A a b) bal
  have hadd (x y : Ext X Y (p+q)) : k (x+y) = k x + k y := by
    by_cases hq : q = 0
    · subst q
      have hv (a : Ext X Y p) : k a = c Y a (Ext.mk₀ (𝟙 Y)) := by
        have h := hk Y a (Ext.mk₀ (𝟙 Y))
        rwa [Ext.comp_mk₀_id] at h
      rw [hv,hv,hv,map_add,AddMonoidHom.add_apply]
    obtain ⟨K,e,_,hiso⟩ := syzygy X p
    obtain ⟨a,ha⟩ := (hiso Y q (by omega)).2 x
    obtain ⟨b,hb⟩ := (hiso Y q (by omega)).2 y
    change e.comp a rfl = x at ha
    change e.comp b rfl = y at hb
    rw [← ha,← hb,← Ext.comp_add,hk,hk,hk,map_add]
  refine ⟨AddMonoidHom.mk' k hadd,hk,?_⟩
  intro l hl
  have eq : (fun x => l x) = k := huniq _ hl
  exact AddMonoidHom.ext (fun x => congrFun eq x)

lemma orbit (S : ShortComplex C) (h : S.ShortExact) [Projective S.X₂] (Y : C) :
    let δ := fun f : S.X₁ ⟶ Y => h.extClass.comp (Ext.mk₀ f) (add_zero 1)
    (∀ (f : S.X₁ ⟶ Y) (g : S.X₂ ⟶ Y), δ (f + (S.f ≫ g)) = δ f) ∧
    ∀ (D : Type z) (t : (S.X₁ ⟶ Y) → D),
      (∀ (f : S.X₁ ⟶ Y) (g : S.X₂ ⟶ Y), t (f + (S.f ≫ g)) = t f) →
      ∃! k : Ext S.X₃ Y 1 → D, ∀ f, k (δ f) = t f := by
  intro δ
  constructor
  · intro f g
    unfold δ
    rw [Ext.mk₀_add,Ext.comp_add,← Ext.mk₀_comp_mk₀ S.f g,h.extClass_comp_assoc,add_zero]
  intro D t ht
  have onto : Function.Surjective δ := by
    intro x
    obtain ⟨a,ha⟩ := lift_class h Y 0 (add_zero 1) x
    exact ⟨Ext.addEquiv₀ a,by unfold δ; rw [Ext.mk₀_addEquiv₀_apply]; exact ha⟩
  have compat (a b : S.X₁ ⟶ Y) (he : δ a = δ b) : t a = t b := by
    have hz : h.extClass.comp (Ext.mk₀ a - Ext.mk₀ b) (add_zero 1) = 0 := by
      change h.extClass.precomp Y (add_zero 1) (Ext.mk₀ a - Ext.mk₀ b) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr he
    obtain ⟨x,hx⟩ := Ext.contravariant_sequence_exact₁ h Y _ _ hz
    let g : S.X₂ ⟶ Y := Ext.addEquiv₀ x
    have heq : S.f ≫ g = a - b := by
      apply Ext.addEquiv₀.symm.injective
      rw [map_sub]
      change Ext.mk₀ (S.f ≫ Ext.addEquiv₀ x) = Ext.mk₀ a - Ext.mk₀ b
      rw [← Ext.mk₀_comp_mk₀,Ext.mk₀_addEquiv₀_apply,hx]
    have hh := ht b g
    rwa [heq,add_sub_cancel] at hh
  choose v hv using onto
  refine ⟨fun x => t (v x),fun f => compat _ _ (hv (δ f)),?_⟩
  intro k hk
  funext x
  exact (congrArg k (hv x)).symm.trans (hk (v x))

end Lozio

theorem OMA.solution : type_of% @OMA.S_mo_254524.main := by
  intro C _ _ _ _
  refine ⟨?_,Lozio.orbit⟩
  intro X Y p q
  exact ⟨fun _ _ f a b => Ext.comp_assoc_of_second_deg_zero a (Ext.mk₀ f) b rfl,
    Lozio.cowedge X Y p q,Lozio.additive X Y p q⟩
