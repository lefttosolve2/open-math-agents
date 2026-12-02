import OMAStatements.S_mo_499801

namespace OMA
namespace S_mo_499801_Disproof

open OMA.S_mo_499801

abbrev G := ZMod 8 × ZMod 4 × ZMod 2
abbrev Q := ZMod 4 × ZMod 2

lemma isFinitePGroup_G : IsFinitePGroup 2 G := by
  refine ⟨inferInstance, ?_⟩
  intro g
  refine ⟨3, ?_⟩
  rcases g with ⟨x, y, z⟩
  have hx : (8 : ℕ) • x = 0 := by
    rw [nsmul_eq_mul]
    have : ((8 : ℕ) : ZMod 8) = 0 := by decide
    rw [this, zero_mul]
  have hy : (8 : ℕ) • y = 0 := by
    rw [nsmul_eq_mul]
    have : ((8 : ℕ) : ZMod 4) = 0 := by decide
    rw [this, zero_mul]
  have hz : (8 : ℕ) • z = 0 := by
    rw [nsmul_eq_mul]
    have : ((8 : ℕ) : ZMod 2) = 0 := by decide
    rw [this, zero_mul]
  exact Prod.ext hx (Prod.ext hy hz)

def cast82 : ZMod 8 →+ ZMod 2 where
  toFun x := (x.val : ZMod 2)
  map_zero' := by decide
  map_add' a b := by fin_cases a <;> fin_cases b <;> decide

def cast84 : ZMod 8 →+ ZMod 4 where
  toFun x := (x.val : ZMod 4)
  map_zero' := by decide
  map_add' a b := by fin_cases a <;> fin_cases b <;> decide

def φ₁ : G →+ Q where
  toFun g := (g.2.1, cast82 g.1)
  map_zero' := by simp
  map_add' a b := by simp

def φ₂ : G →+ Q where
  toFun g := (cast84 g.1 - 2 * g.2.1, g.2.2)
  map_zero' := by simp
  map_add' a b := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring
    · simp

def H₁ : AddSubgroup G := φ₁.ker
def H₂ : AddSubgroup G := φ₂.ker

lemma φ₁_surj : Function.Surjective φ₁ := by
  rintro ⟨a, b⟩
  refine ⟨(b.val, a, 0), ?_⟩
  ext
  · rfl
  · change cast82 (b.val : ZMod 8) = b
    fin_cases b <;> rfl

lemma φ₂_surj : Function.Surjective φ₂ := by
  rintro ⟨a, c⟩
  refine ⟨(a.val, 0, c), ?_⟩
  ext
  · change cast84 (a.val : ZMod 8) - 2 * (0 : ZMod 4) = a
    fin_cases a <;> rfl
  · rfl

lemma quot_equiv : Nonempty ((G ⧸ H₁) ≃+ (G ⧸ H₂)) := by
  let e₁ : (G ⧸ H₁) ≃+ Q := QuotientAddGroup.quotientKerEquivOfSurjective φ₁ φ₁_surj
  let e₂ : (G ⧸ H₂) ≃+ Q := QuotientAddGroup.quotientKerEquivOfSurjective φ₂ φ₂_surj
  exact ⟨e₁.trans e₂.symm⟩

def embed₁Fun (q : Q) : G := ((2 * q.1.val : ℕ), 0, q.2)

lemma embed₁_mem (q : Q) : embed₁Fun q ∈ H₁ := by
  rcases q with ⟨a, c⟩
  change φ₁ ((2 * a.val : ℕ), 0, c) = 0
  fin_cases a <;> fin_cases c <;> rfl

lemma embed₁_add (p q : Q) : embed₁Fun (p + q) = embed₁Fun p + embed₁Fun q := by
  rcases p with ⟨a₁, c₁⟩
  rcases q with ⟨a₂, c₂⟩
  fin_cases a₁ <;> fin_cases c₁ <;> fin_cases a₂ <;> fin_cases c₂ <;> rfl

lemma embed₁_inj : Function.Injective embed₁Fun := by
  rintro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
  fin_cases a₁ <;> fin_cases c₁ <;> fin_cases a₂ <;> fin_cases c₂ <;>
    first | rfl | exact absurd h (by decide)

def embed₁ : Q →+ H₁ where
  toFun q := ⟨embed₁Fun q, embed₁_mem q⟩
  map_zero' := Subtype.ext rfl
  map_add' p q := Subtype.ext (embed₁_add p q)

lemma embed₁_bijective : Function.Bijective embed₁ := by
  have hinj : Function.Injective embed₁ := fun p q h =>
    embed₁_inj (congrArg Subtype.val h)
  have hsurj : Function.Surjective embed₁ := by
    rintro ⟨⟨x, y, z⟩, hmem⟩
    have hmem' : φ₁ (x, y, z) = 0 := hmem
    fin_cases x <;> fin_cases y <;> fin_cases z
    all_goals
      first
      | (exfalso; revert hmem'; decide)
      | exact ⟨(0, 0), Subtype.ext rfl⟩
      | exact ⟨(0, 1), Subtype.ext rfl⟩
      | exact ⟨(1, 0), Subtype.ext rfl⟩
      | exact ⟨(1, 1), Subtype.ext rfl⟩
      | exact ⟨(2, 0), Subtype.ext rfl⟩
      | exact ⟨(2, 1), Subtype.ext rfl⟩
      | exact ⟨(3, 0), Subtype.ext rfl⟩
      | exact ⟨(3, 1), Subtype.ext rfl⟩
  exact ⟨hinj, hsurj⟩

def embed₂Fun (q : Q) : G := ((2 * q.1.val : ℕ), q.1 + (2 * q.2.val : ℕ), 0)

lemma embed₂_mem (q : Q) : embed₂Fun q ∈ H₂ := by
  rcases q with ⟨a, b⟩
  change φ₂ ((2 * a.val : ℕ), a + (2 * b.val : ℕ), 0) = 0
  fin_cases a <;> fin_cases b <;> rfl

lemma embed₂_add (p q : Q) : embed₂Fun (p + q) = embed₂Fun p + embed₂Fun q := by
  rcases p with ⟨a₁, b₁⟩
  rcases q with ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> rfl

lemma embed₂_inj : Function.Injective embed₂Fun := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    first | rfl | exact absurd h (by decide)

def embed₂ : Q →+ H₂ where
  toFun q := ⟨embed₂Fun q, embed₂_mem q⟩
  map_zero' := Subtype.ext rfl
  map_add' p q := Subtype.ext (embed₂_add p q)

lemma embed₂_bijective : Function.Bijective embed₂ := by
  have hinj : Function.Injective embed₂ := fun p q h =>
    embed₂_inj (congrArg Subtype.val h)
  have hsurj : Function.Surjective embed₂ := by
    rintro ⟨⟨x, y, z⟩, hmem⟩
    have hmem' : φ₂ (x, y, z) = 0 := hmem
    fin_cases x <;> fin_cases y <;> fin_cases z
    all_goals
      first
      | (exfalso; revert hmem'; decide)
      | exact ⟨(0, 0), Subtype.ext rfl⟩
      | exact ⟨(0, 1), Subtype.ext rfl⟩
      | exact ⟨(1, 0), Subtype.ext rfl⟩
      | exact ⟨(1, 1), Subtype.ext rfl⟩
      | exact ⟨(2, 0), Subtype.ext rfl⟩
      | exact ⟨(2, 1), Subtype.ext rfl⟩
      | exact ⟨(3, 0), Subtype.ext rfl⟩
      | exact ⟨(3, 1), Subtype.ext rfl⟩
  exact ⟨hinj, hsurj⟩

lemma sub_equiv : Nonempty (H₁ ≃+ H₂) := by
  let e₁ : Q ≃+ H₁ := AddEquiv.ofBijective embed₁ embed₁_bijective
  let e₂ : Q ≃+ H₂ := AddEquiv.ofBijective embed₂ embed₂_bijective
  exact ⟨e₁.symm.trans e₂⟩

def N₀ : AddSubgroup G where
  carrier := {g : G | g.1 = 0 ∧ g.2.2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    rintro a b ⟨hx₁, hz₁⟩ ⟨hx₂, hz₂⟩
    exact ⟨by simp [hx₁, hx₂], by simp [hz₁, hz₂]⟩
  neg_mem' := by
    rintro a ⟨hx, hz⟩
    exact ⟨by simp [hx], by simp [hz]⟩

lemma N₀_disj_H₁ : N₀ ⊓ H₁ = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨x, y, z⟩ ⟨⟨hx, hz⟩, hker⟩
  have hy : y = 0 := congrArg Prod.fst hker
  simp only [AddSubgroup.mem_bot]
  exact Prod.ext hx (Prod.ext hy hz)

lemma card_N₀ : Nat.card N₀ = 2 ^ 2 := by
  let e : ZMod 4 ≃ N₀ :=
    { toFun := fun y => ⟨(0, y, 0), rfl, rfl⟩
      invFun := fun g => g.1.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨x, y, z⟩, hx, hz⟩
        dsimp only at hx hz
        apply Subtype.ext
        exact Prod.ext hx.symm (Prod.ext rfl hz.symm) }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, ZMod.card]
  norm_num

lemma indepCount_H₁_pos : 0 < indepCount H₁ 2 2 := by
  unfold indepCount
  haveI : Nonempty {N : AddSubgroup G // N ⊓ H₁ = ⊥ ∧ Nat.card N = 2 ^ 2} :=
    ⟨⟨N₀, N₀_disj_H₁, card_N₀⟩⟩
  exact Nat.card_pos

lemma exists_mul_in_H₂ (x : ZMod 8) (y : ZMod 4) (hne : (x, y) ≠ (0, 0)) :
    let w : G := (x, y, 0)
    (w ≠ 0 ∧ φ₂ w = 0) ∨
    ((2 : ℕ) • w ≠ 0 ∧ φ₂ ((2 : ℕ) • w) = 0) ∨
    ((4 : ℕ) • w ≠ 0 ∧ φ₂ ((4 : ℕ) • w) = 0) := by
  fin_cases x <;> fin_cases y
  all_goals
    first
    | exact absurd rfl hne
    | exact Or.inl ⟨by decide, rfl⟩
    | exact Or.inr (Or.inl ⟨by decide, rfl⟩)
    | exact Or.inr (Or.inr ⟨by decide, rfl⟩)

lemma indepCount_H₂_zero : indepCount H₂ 2 2 = 0 := by
  unfold indepCount
  haveI : IsEmpty {N : AddSubgroup G // N ⊓ H₂ = ⊥ ∧ Nat.card N = 2 ^ 2} := by
    refine ⟨fun ⟨N, hdisj, hcard⟩ => ?_⟩
    classical
    haveI : Fintype N := Fintype.ofFinite N
    have hcard_fin : Fintype.card N = 4 := by
      rw [← Nat.card_eq_fintype_card, hcard]
      norm_num
    have hlt : Fintype.card (ZMod 2) < Fintype.card N := by
      rw [ZMod.card, hcard_fin]; omega
    obtain ⟨u, v, huv_ne, huv_eq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun g : N => g.1.2.2) hlt
    let w : G := u.1 - v.1
    have hw_mem : w ∈ N := N.sub_mem u.2 v.2
    have hw_ne : w ≠ 0 := fun h => huv_ne (Subtype.ext (sub_eq_zero.1 h))
    have hw_z : w.2.2 = 0 := sub_eq_zero.2 huv_eq
    rcases w with ⟨x, y, z⟩
    dsimp only at hw_z
    subst hw_z
    have hxy_ne : (x, y) ≠ (0, 0) := by
      intro hxy
      apply hw_ne
      exact Prod.ext (Prod.mk.inj hxy).1 (Prod.ext (Prod.mk.inj hxy).2 rfl)
    have hcontra : ∀ m : ℕ, m • (x, y, (0 : ZMod 2)) ≠ 0 →
        φ₂ (m • (x, y, (0 : ZMod 2))) = 0 → False := by
      intro m hne hker
      have hm_mem : m • (x, y, (0 : ZMod 2)) ∈ N ⊓ H₂ := ⟨N.nsmul_mem hw_mem m, hker⟩
      rw [hdisj, AddSubgroup.mem_bot] at hm_mem
      exact hne hm_mem
    rcases exists_mul_in_H₂ x y hxy_ne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcontra 1 (by simpa using h1) (by simpa using h2)
    · exact hcontra 2 h1 h2
    · exact hcontra 4 h1 h2
  simp

end S_mo_499801_Disproof
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499801.main) := by
  intro hmain
  have heq := hmain 2 (by norm_num)
    OMA.S_mo_499801_Disproof.G OMA.S_mo_499801_Disproof.G
    OMA.S_mo_499801_Disproof.H₁ OMA.S_mo_499801_Disproof.H₂
    OMA.S_mo_499801_Disproof.isFinitePGroup_G
    OMA.S_mo_499801_Disproof.isFinitePGroup_G
    ⟨AddEquiv.refl _⟩
    OMA.S_mo_499801_Disproof.sub_equiv
    OMA.S_mo_499801_Disproof.quot_equiv
    2
  have hpos := OMA.S_mo_499801_Disproof.indepCount_H₁_pos
  rw [heq, OMA.S_mo_499801_Disproof.indepCount_H₂_zero] at hpos
  omega
