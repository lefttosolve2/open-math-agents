import OMAStatements.S_mo_285569

namespace OMA.P_mo_285569

private structure UpperNat where
  val : ℕ
  deriving DecidableEq

private instance : Nontrivial UpperNat := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

private instance : TopologicalSpace UpperNat where
  IsOpen s := ∀ a ∈ s, ∀ b : UpperNat, a.val ≤ b.val → b ∈ s
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hs ht _ h _ hab := ⟨hs _ h.1 _ hab, ht _ h.2 _ hab⟩
  isOpen_sUnion _ hS _ h _ hab := by
    rcases h with ⟨t, ht, hat⟩
    exact ⟨t, ht, hS t ht _ hat _ hab⟩

private lemma upperNat_mono (f : UpperNat ≃ₜ UpperNat) {a b : UpperNat} (hab : a.val ≤ b.val) :
    (f a).val ≤ (f b).val := by
  have hopen : IsOpen {z : UpperNat | (f a).val ≤ z.val} := fun _ hx _ hxy => le_trans hx hxy
  have hpre : IsOpen (f ⁻¹' {z : UpperNat | (f a).val ≤ z.val}) := hopen.preimage f.continuous
  exact hpre a (show (f a).val ≤ (f a).val from le_refl _) b hab

private lemma upperNat_id_le (f : UpperNat ≃ₜ UpperNat) : ∀ n : ℕ, n ≤ (f ⟨n⟩).val
  | 0 => Nat.zero_le _
  | n + 1 => by
    have h1 : n ≤ (f ⟨n⟩).val := upperNat_id_le f n
    have h2 : (f ⟨n⟩).val ≤ (f ⟨n + 1⟩).val := upperNat_mono f (Nat.le_succ n)
    have hne : (f ⟨n⟩).val ≠ (f ⟨n + 1⟩).val := fun h => by
      have h' : f ⟨n⟩ = f ⟨n + 1⟩ := by cases hf1 : f ⟨n⟩; cases hf2 : f ⟨n + 1⟩; simp_all
      have hval := congrArg UpperNat.val (f.injective h')
      dsimp at hval
      omega
    omega

private lemma upperNat_isRigid : OMA.S_mo_285569.IsRigid UpperNat := by
  intro f
  apply Homeomorph.ext
  rintro ⟨n⟩
  have h1 : n ≤ (f ⟨n⟩).val := upperNat_id_le f n
  have h2 : (f ⟨n⟩).val ≤ (f.symm (f ⟨n⟩)).val := upperNat_id_le f.symm (f ⟨n⟩).val
  rw [f.symm_apply_apply] at h2
  have heq : (f ⟨n⟩).val = n := le_antisymm h2 h1
  cases hf : f ⟨n⟩
  rw [hf] at heq
  dsimp at heq
  subst heq
  rfl

private lemma upperNat_locallyHomogeneous : OMA.S_mo_285569.LocallyHomogeneous UpperNat := by
  intro x y
  let Ox : Set UpperNat := {z | x.val ≤ z.val}
  let Oy : Set UpperNat := {z | y.val ≤ z.val}
  refine ⟨Ox, Oy, show x.val ≤ x.val from le_refl _, show y.val ≤ y.val from le_refl _,
    fun _ ha _ hab => le_trans ha hab, fun _ ha _ hab => le_trans ha hab, ?_⟩
  let toFun : Ox → Oy := fun n => ⟨⟨n.1.val - x.val + y.val⟩, by change y.val ≤ n.1.val - x.val + y.val; omega⟩
  let invFun : Oy → Ox := fun m => ⟨⟨m.1.val - y.val + x.val⟩, by change x.val ≤ m.1.val - y.val + x.val; omega⟩
  have hcont : Continuous toFun := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_induced_iff] at hU ⊢
    rcases hU with ⟨V, hV, rfl⟩
    refine ⟨{z : UpperNat | ∃ a, ⟨a + y.val⟩ ∈ V ∧ a + x.val ≤ z.val}, ?_, ?_⟩
    · intro a ⟨c, hc, hca⟩ b hab
      exact ⟨c, hc, le_trans hca hab⟩
    · ext ⟨⟨n⟩, hn⟩
      change (∃ a, ⟨a + y.val⟩ ∈ V ∧ a + x.val ≤ n) ↔ ⟨n - x.val + y.val⟩ ∈ V
      have hxn : x.val ≤ n := hn
      constructor
      · rintro ⟨c, hc, hcn⟩
        exact hV _ hc _ (by dsimp; omega)
      · intro h
        exact ⟨n - x.val, h, by omega⟩
  have hcont_inv : Continuous invFun := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_induced_iff] at hU ⊢
    rcases hU with ⟨V, hV, rfl⟩
    refine ⟨{z : UpperNat | ∃ a, ⟨a + x.val⟩ ∈ V ∧ a + y.val ≤ z.val}, ?_, ?_⟩
    · intro a ⟨c, hc, hca⟩ b hab
      exact ⟨c, hc, le_trans hca hab⟩
    · ext ⟨⟨m⟩, hm⟩
      change (∃ a, ⟨a + x.val⟩ ∈ V ∧ a + y.val ≤ m) ↔ ⟨m - y.val + x.val⟩ ∈ V
      have hym : y.val ≤ m := hm
      constructor
      · rintro ⟨c, hc, hcm⟩
        exact hV _ hc _ (by dsimp; omega)
      · intro h
        exact ⟨m - y.val, h, by omega⟩
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun ⟨⟨n⟩, hn⟩ => by
      have hxn : x.val ≤ n := hn
      apply Subtype.ext
      change UpperNat.mk ((n - x.val + y.val) - y.val + x.val) = UpperNat.mk n
      congr 1; omega
    right_inv := fun ⟨⟨m⟩, hm⟩ => by
      have hym : y.val ≤ m := hm
      apply Subtype.ext
      change UpperNat.mk ((m - y.val + x.val) - x.val + y.val) = UpperNat.mk m
      congr 1; omega
    continuous_toFun := hcont
    continuous_invFun := hcont_inv
  }, by
    apply Subtype.ext
    change UpperNat.mk (x.val - x.val + y.val) = y
    cases y; congr 1; dsimp; omega⟩

end OMA.P_mo_285569

theorem OMA.solution : type_of% @OMA.S_mo_285569.main :=
  ⟨OMA.P_mo_285569.UpperNat, inferInstance, inferInstance, OMA.P_mo_285569.upperNat_isRigid,
    OMA.P_mo_285569.upperNat_locallyHomogeneous⟩
