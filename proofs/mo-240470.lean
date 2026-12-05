import OMAStatements.S_mo_240470
import Mathlib

/-!
# Proof of mo-240470

1. Using a general restriction homomorphism `restrictPerm`, any subgroup of `Equiv.Perm α`
   fixing a subset `U : Set α` pointwise injects into `Equiv.Perm {x : α // x ∉ U}`.
2. By strong induction on `k = Fintype.card α`, every abelian subgroup `H ≤ Equiv.Perm α`
   satisfies `Nat.card H ≤ 2 ^ k`: choosing `x₀ : α`, its `H`-orbit `O` has size
   `d = S.index ≥ 1` where `S ≤ H` is the stabilizer of `x₀`. By commutativity of `H`,
   `S` fixes `O` pointwise, so `Nat.card S ≤ 2 ^ (k - d)` by the induction hypothesis,
   and `Nat.card H = d * Nat.card S ≤ 2 ^ d * 2 ^ (k - d) = 2 ^ k`.
3. For `m < n` and `G ≤ Equiv.Perm (Fin n)` with abelian `m`-point stabilizers,
   take the canonical embedding `a := ⟨Fin.castLE hm.le, Fin.castLE_injective hm.le⟩`
   and its pointwise stabilizer `S ≤ G`. The induced map `G ⧸ S → (Fin m → Fin n)` is
   injective, giving `S.index ≤ n ^ m`, while `S` restricts to an abelian subgroup of
   `Equiv.Perm {x : Fin n // x ∉ Set.range a}` (of cardinality `n - m`), giving
   `Nat.card S ≤ 2 ^ (n - m)`. Multiplying via `S.index_mul_card` finishes the proof.
-/

namespace OMA_mo_240470

private lemma card_subtype_not_mem {β : Type} [Fintype β] [DecidableEq β]
    (s : Finset β) :
    Fintype.card {x : β // x ∉ s} = Fintype.card β - s.card := by
  have h1 : Fintype.card {x : β // x ∉ s} = (Finset.univ \ s).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp
  rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

private lemma card_map_eq {A B : Type} [Group A] [Group B] (S : Subgroup A)
    (f : A →* B) (hf : Function.Injective f) : Nat.card S = Nat.card (S.map f) := by
  refine Nat.card_congr
    (Equiv.ofBijective (fun s : S => (⟨f s.1, s.1, s.2, rfl⟩ : S.map f)) ?_)
  constructor
  · intro s₁ s₂ h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  · rintro ⟨_, s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩

private noncomputable def restrictHom {α : Type} (U : Set α)
    (S : Subgroup (Equiv.Perm α)) (hfix : ∀ g ∈ S, ∀ x ∈ U, g x = x) :
    S →* Equiv.Perm {x : α // x ∉ U} :=
  have hmem : ∀ (g : S) (x : α), x ∉ U → g.1 x ∉ U := by
    intro g x hxU hgxU
    have hinv : (g⁻¹).1 ∈ S := (g⁻¹).2
    have h1 := hfix (g⁻¹).1 hinv (g.1 x) hgxU
    have h2 : (g⁻¹).1 (g.1 x) = x := by
      change (g.1⁻¹ * g.1) x = x
      simp
    rw [h2] at h1
    exact hxU (h1 ▸ hgxU)
  { toFun := fun g =>
      { toFun := fun x => ⟨g.1 x.1, hmem g x.1 x.2⟩
        invFun := fun x => ⟨(g⁻¹).1 x.1, hmem (g⁻¹) x.1 x.2⟩
        left_inv := fun x => by
          ext1
          change (g⁻¹).1 (g.1 x.1) = x.1
          change (g.1⁻¹ * g.1) x.1 = x.1
          simp
        right_inv := fun x => by
          ext1
          change g.1 ((g⁻¹).1 x.1) = x.1
          change (g.1 * g.1⁻¹) x.1 = x.1
          simp }
    map_one' := by
      ext x
      rfl
    map_mul' := fun g₁ g₂ => by
      ext x
      rfl }

private lemma restrictHom_injective {α : Type} (U : Set α)
    (S : Subgroup (Equiv.Perm α)) (hfix : ∀ g ∈ S, ∀ x ∈ U, g x = x) :
    Function.Injective (restrictHom U S hfix) := by
  intro g₁ g₂ heq
  ext x
  by_cases hx : x ∈ U
  · rw [hfix g₁.1 g₁.2 x hx, hfix g₂.1 g₂.2 x hx]
  · exact congrArg Subtype.val (Equiv.ext_iff.mp heq ⟨x, hx⟩)

private lemma abelian_perm_card_le_aux :
    ∀ k : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = k →
      ∀ H : Subgroup (Equiv.Perm α), (∀ g h : H, g * h = h * g) →
        Nat.card H ≤ 2 ^ k := by
  intro k
  induction k using Nat.strong_induction_on with | h k ih =>
  intro α _ _ hk H hcomm
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hk
    have : Subsingleton H := ⟨fun g₁ g₂ => by ext x; exact IsEmpty.elim ‹IsEmpty α› x⟩
    have : Unique H := uniqueOfSubsingleton 1
    rw [Nat.card_unique]
    simp
  · have hne : Nonempty α := Fintype.card_pos_iff.mp (hk ▸ hk_pos)
    let : Fintype H := Fintype.ofFinite H
    let x₀ : α := Classical.arbitrary α
    let O : Finset α := Finset.univ.image fun g : H => g.1 x₀
    let d : ℕ := O.card
    have hx₀_mem : x₀ ∈ O := Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩
    have hd_pos : 1 ≤ d := Finset.card_pos.mpr ⟨x₀, hx₀_mem⟩
    have hd_le : d ≤ k := hk ▸ Finset.card_le_univ O
    let S : Subgroup H :=
      { carrier := {g : H | g.1 x₀ = x₀}
        one_mem' := rfl
        mul_mem' := fun {a b} ha hb => by
          change a.1 (b.1 x₀) = x₀
          rw [hb, ha]
        inv_mem' := fun {a} ha => by
          change a.1⁻¹ x₀ = x₀
          conv_lhs => rw [← ha]
          change (a.1⁻¹ * a.1) x₀ = x₀
          simp }
    let φ : H ⧸ S → O := Quotient.lift (fun g : H => ⟨g.1 x₀, Finset.mem_image_of_mem _ (Finset.mem_univ g)⟩) (by
      intro g₁ g₂ heq
      have hrel : g₁⁻¹ * g₂ ∈ S := (QuotientGroup.leftRel_apply).mp heq
      ext1
      change (g₁⁻¹ * g₂).1 x₀ = x₀ at hrel
      have h1 : g₁.1 ((g₁⁻¹ * g₂).1 x₀) = g₁.1 x₀ := congrArg g₁.1 hrel
      change (g₁.1 * (g₁.1⁻¹ * g₂.1)) x₀ = g₁.1 x₀ at h1
      rw [← mul_assoc, mul_inv_cancel, one_mul] at h1
      exact h1.symm)
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro q₁ q₂ hq
        induction q₁ using Quotient.inductionOn with | _ g₁ =>
        induction q₂ using Quotient.inductionOn with | _ g₂ =>
        apply Quotient.sound
        apply (QuotientGroup.leftRel_apply).mpr
        change (g₁⁻¹ * g₂).1 x₀ = x₀
        have heq : g₁.1 x₀ = g₂.1 x₀ := congrArg Subtype.val hq
        change g₁.1⁻¹ (g₂.1 x₀) = x₀
        rw [← heq]
        change (g₁.1⁻¹ * g₁.1) x₀ = x₀
        simp
      · rintro ⟨y, hy⟩
        rcases Finset.mem_image.mp hy with ⟨g, _, rfl⟩
        exact ⟨Quotient.mk _ g, rfl⟩
    have hidx : S.index = d := by
      rw [Subgroup.index, Nat.card_congr (Equiv.ofBijective φ hφ_bij), Nat.card_eq_fintype_card,
        Fintype.card_coe]
    have hfixO : ∀ g ∈ S.map H.subtype, ∀ y ∈ (O : Set α), g y = y := by
      rintro g ⟨s, hs, rfl⟩ y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨t, _, rfl⟩
      have hst : (s * t).1 x₀ = (t * s).1 x₀ := congrArg (fun u : H => u.1 x₀) (hcomm s t)
      change s.1 (t.1 x₀) = t.1 x₀
      change s.1 (t.1 x₀) = t.1 (s.1 x₀) at hst
      rw [hst]
      have hs0 : s.1 x₀ = x₀ := hs
      rw [hs0]
    let res := restrictHom (O : Set α) (S.map H.subtype) hfixO
    let K : Subgroup (Equiv.Perm {x : α // x ∉ O}) := res.range
    have hK_comm : ∀ u v : K, u * v = v * u := by
      rintro ⟨_, g₁, rfl⟩ ⟨_, g₂, rfl⟩
      ext1
      change res (g₁ * g₂) = res (g₂ * g₁)
      congr 1
      rcases g₁ with ⟨g₁, s₁, hs₁, rfl⟩
      rcases g₂ with ⟨g₂, s₂, hs₂, rfl⟩
      ext1
      change (s₁ * s₂).1 = (s₂ * s₁).1
      rw [hcomm s₁ s₂]
    have hcard_lt : Fintype.card {x : α // x ∉ O} < k := by
      rw [card_subtype_not_mem, hk]
      omega
    have hK_le : Nat.card K ≤ 2 ^ (k - d) := by
      have hc := card_subtype_not_mem O
      rw [hk] at hc
      exact ih (k - d) (by omega) {x : α // x ∉ O} hc K hK_comm
    have hS_eq_K : Nat.card S = Nat.card K := by
      have h1 : Nat.card S = Nat.card (S.map H.subtype) :=
        card_map_eq S H.subtype Subtype.val_injective
      have h2 : Nat.card (S.map H.subtype) = Nat.card K :=
        Nat.card_congr (Equiv.ofBijective res.rangeRestrict
          ⟨fun a b h => restrictHom_injective (O : Set α) (S.map H.subtype) hfixO
            (congrArg Subtype.val h),
           res.rangeRestrict_surjective⟩)
      exact h1.trans h2
    have hmul := S.index_mul_card
    rw [hidx, hS_eq_K] at hmul
    have hd_pow : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
    calc
      Nat.card H = d * Nat.card K := hmul.symm
      _ ≤ 2 ^ d * 2 ^ (k - d) := Nat.mul_le_mul hd_pow hK_le
      _ = 2 ^ (d + (k - d)) := (pow_add 2 d (k - d)).symm
      _ = 2 ^ k := by congr 1; omega

end OMA_mo_240470

theorem OMA.solution : type_of% @OMA.S_mo_240470.main := by
  intro m n hm G hstab
  let a : Fin m ↪ Fin n := ⟨Fin.castLE hm.le, Fin.castLE_injective hm.le⟩
  let S : Subgroup G :=
    { carrier := {g : G | ∀ i : Fin m, g.1 (a i) = a i}
      one_mem' := fun _ => rfl
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ i => by
        change g₁.1 (g₂.1 (a i)) = a i
        rw [hg₂ i, hg₁ i]
      inv_mem' := fun {g} hg i => by
        change g.1⁻¹ (a i) = a i
        conv_lhs => rw [← hg i]
        change (g.1⁻¹ * g.1) (a i) = a i
        simp }
  let ψ : G ⧸ S → (Fin m → Fin n) :=
    Quotient.lift (fun g : G => fun i : Fin m => g.1 (a i)) (by
      intro g₁ g₂ heq
      have hrel : g₁⁻¹ * g₂ ∈ S := (QuotientGroup.leftRel_apply).mp heq
      funext i
      have h1 : g₁.1 ((g₁⁻¹ * g₂).1 (a i)) = g₁.1 (a i) := congrArg g₁.1 (hrel i)
      change (g₁.1 * (g₁.1⁻¹ * g₂.1)) (a i) = g₁.1 (a i) at h1
      rw [← mul_assoc, mul_inv_cancel, one_mul] at h1
      exact h1.symm)
  have hψ_inj : Function.Injective ψ := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with | _ g₁ =>
    induction q₂ using Quotient.inductionOn with | _ g₂ =>
    apply Quotient.sound
    apply (QuotientGroup.leftRel_apply).mpr
    intro i
    have h1 : g₁.1 (a i) = g₂.1 (a i) := congrFun hq i
    change g₁.1⁻¹ (g₂.1 (a i)) = a i
    rw [← h1]
    change (g₁.1⁻¹ * g₁.1) (a i) = a i
    simp
  have hidx_le : S.index ≤ n ^ m := by
    rw [Subgroup.index]
    have hle := Nat.card_le_card_of_injective ψ hψ_inj
    simpa [Nat.card_fun] using hle
  let U_fin : Finset (Fin n) := Finset.univ.image a
  have hU_eq : (U_fin : Set (Fin n)) = Set.range a := by
    ext x
    simp [U_fin]
  have hU_card : U_fin.card = m := by
    rw [Finset.card_image_of_injective _ a.injective, Finset.card_fin]
  have hfixU : ∀ g ∈ S.map G.subtype, ∀ x ∈ (U_fin : Set (Fin n)), g x = x := by
    rintro g ⟨s, hs, rfl⟩ x hx
    rw [hU_eq] at hx
    rcases hx with ⟨i, rfl⟩
    exact hs i
  let res := OMA_mo_240470.restrictHom (U_fin : Set (Fin n)) (S.map G.subtype) hfixU
  let K : Subgroup (Equiv.Perm {x : Fin n // x ∉ U_fin}) := res.range
  have hK_comm : ∀ u v : K, u * v = v * u := by
    rintro ⟨_, g₁, rfl⟩ ⟨_, g₂, rfl⟩
    ext1
    change res (g₁ * g₂) = res (g₂ * g₁)
    congr 1
    rcases g₁ with ⟨g₁, s₁, hs₁, rfl⟩
    rcases g₂ with ⟨g₂, s₂, hs₂, rfl⟩
    ext1
    change (s₁ * s₂).1 = (s₂ * s₁).1
    exact congrArg Subtype.val (hstab a s₁ s₂ hs₁ hs₂)
  have hK_le : Nat.card K ≤ 2 ^ (n - m) := by
    have hc : Fintype.card {x : Fin n // x ∉ U_fin} = n - m := by
      rw [OMA_mo_240470.card_subtype_not_mem, Fintype.card_fin, hU_card]
    exact OMA_mo_240470.abelian_perm_card_le_aux (n - m) {x : Fin n // x ∉ U_fin} hc K hK_comm
  have hS_eq_K : Nat.card S = Nat.card K := by
    have h1 : Nat.card S = Nat.card (S.map G.subtype) :=
      OMA_mo_240470.card_map_eq S G.subtype Subtype.val_injective
    have h2 : Nat.card (S.map G.subtype) = Nat.card K :=
      Nat.card_congr (Equiv.ofBijective res.rangeRestrict
        ⟨fun a b h => OMA_mo_240470.restrictHom_injective (U_fin : Set (Fin n)) (S.map G.subtype)
          hfixU (congrArg Subtype.val h),
         res.rangeRestrict_surjective⟩)
    exact h1.trans h2
  have hmul := S.index_mul_card
  rw [hS_eq_K] at hmul
  calc
    Nat.card G = S.index * Nat.card K := hmul.symm
    _ ≤ n ^ m * 2 ^ (n - m) := Nat.mul_le_mul hidx_le hK_le
