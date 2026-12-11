import OMAReductions.R_opg_ramsey_properties_of_cayley_graphs_R1

/-!
# Counting monochromatic difference sets with correlated colors

Assign each unordered difference `{d, -d}` a Boolean sign and a slot. One bit per
slot then determines a symmetric connection set. Each slot has at most one
difference of each sign. A vertex set containing both classes of a pair can
never be monochromatic. Among all other sets, each distinct slot halves the
number of assignments of a specified color.
The hypotheses ask for a signed-slot construction whose residual union bound is
strictly below one, for the orders covered by the coprimality condition in
Conlon–Fox–Pham–Yepremyan (arXiv:2412.21194) and for the remaining orders.
-/

namespace OMA.R_opg_ramsey_properties_of_cayley_graphs_R1_H2_R1

open OMA.S_opg_ramsey_properties_of_cayley_graphs

private def key {G : Type*} [Neg G] (d : G) : Sym2 G := s(d, -d)

private theorem key_neg {G : Type*} [AddCommGroup G] (d : G) : key (-d) = key d := by
  simpa only [key, neg_neg] using (Sym2.eq_swap (a := -d) (b := d))

/-- The unordered classes of nonzero differences of two vertices in `t`. -/
private noncomputable def differenceKeys {G : Type*} [AddCommGroup G] (t : Finset G) : Finset (Sym2 G) := by
  classical
  exact ((t ×ˢ t).filter fun p => p.1 ≠ p.2).image fun p => key (p.1 - p.2)

private theorem differenceKeys_spec {G : Type*} [AddCommGroup G] {t : Finset G} {d : Sym2 G} :
    d ∈ differenceKeys t ↔ ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ key (x - y) = d := by
  classical
  constructor
  · intro hd
    obtain ⟨⟨x, y⟩, hp, heq⟩ := Finset.mem_image.mp hd
    obtain ⟨hm, hxy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
    exact ⟨x, hx, y, hy, hxy, heq⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩

/-- A pair of opposite signs using a shared slot rules out a monochromatic assignment. -/
private def HasConflict {G : Type*} {m : ℕ} (D : Finset (Sym2 G)) (slot : Sym2 G → Fin m)
    (sign : Sym2 G → Bool) : Prop :=
  ∃ a ∈ D, ∃ b ∈ D, slot a = slot b ∧ sign a ≠ sign b

/-- Upper bound for the number of bit assignments that make a vertex set monochromatic. -/
private noncomputable def weight {G : Type*} {m : ℕ} (D : Finset (Sym2 G)) (slot : Sym2 G → Fin m)
    (sign : Sym2 G → Bool) : ℕ := by
  classical
  exact if HasConflict D slot sign then 0 else 2 * 2 ^ (m - (D.image slot).card)

/-- A certificate based on the number of slots met by every residual difference set. -/
private def HasCertificate (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) : Prop :=
  ∃ (m : ℕ) (slot : Sym2 G → Fin m) (sign : Sym2 G → Bool),
    Function.Injective (fun d => (slot d, sign d)) ∧
    (∑ t ∈ (Finset.univ : Finset G).powersetCard k, weight (differenceKeys t) slot sign) < 2 ^ m

private def shade {A : Type*} {m : ℕ} (slot : A → Fin m) (sign : A → Bool)
    (f : Fin m → Bool) (a : A) : Bool :=
  if sign a then !(f (slot a)) else f (slot a)

private noncomputable def ofColor {A : Type*} {m : ℕ} (D : Finset A) (slot : A → Fin m)
    (sign : A → Bool) (c : Bool) : Finset (Fin m → Bool) := by
  classical
  exact Finset.univ.filter fun f => ∀ a ∈ D, shade slot sign f a = c

private theorem mem_ofColor {A : Type*} {m : ℕ} {D : Finset A} {slot : A → Fin m}
    {sign : A → Bool} {c : Bool} {f : Fin m → Bool} :
    f ∈ ofColor D slot sign c ↔ ∀ a ∈ D, shade slot sign f a = c := by
  classical
  simp [ofColor]

private theorem card_ofColor_le {A : Type*} {m : ℕ} (D : Finset A) (slot : A → Fin m)
    (sign : A → Bool) (c : Bool) :
    (ofColor D slot sign c).card ≤ 2 ^ (m - (D.image slot).card) := by
  classical
  let free := (Finset.univ : Finset (Fin m)) \ D.image slot
  let restrict (f : ofColor D slot sign c) (i : free) : Bool := f.val i.val
  have injective : Function.Injective restrict := by
    intro f g equal
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ D.image slot
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      have hf := mem_ofColor.mp f.property a ha
      have hg := mem_ofColor.mp g.property a ha
      cases hs : sign a <;> simp_all [shade]
    · exact congrFun equal ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have free_card : free.card = m - (D.image slot).card := by
    dsimp only [free]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have count := Fintype.card_le_of_injective restrict injective
  simpa only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, free_card] using count

private noncomputable def bad {G : Type*} {m : ℕ} (D : Finset (Sym2 G)) (slot : Sym2 G → Fin m)
    (sign : Sym2 G → Bool) : Finset (Fin m → Bool) := by
  classical
  exact ofColor D slot sign true ∪ ofColor D slot sign false

private theorem card_bad_le {G : Type*} {m : ℕ} (D : Finset (Sym2 G)) (slot : Sym2 G → Fin m)
    (sign : Sym2 G → Bool) : (bad D slot sign).card ≤ weight D slot sign := by
  classical
  by_cases conflict : HasConflict D slot sign
  · rw [weight, if_pos conflict]
    suffices empty : bad D slot sign = ∅ by simp [empty]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨a, ha, b, hb, hab, opposite⟩ := conflict
    have ⟨c, hc⟩ : ∃ c, ∀ d ∈ D, shade slot sign f d = c :=
      (Finset.mem_union.mp hf).elim (fun h => ⟨true, mem_ofColor.mp h⟩) (fun h => ⟨false, mem_ofColor.mp h⟩)
    have h : shade slot sign f a = shade slot sign f b := (hc _ ha).trans (hc _ hb).symm
    cases hsa : sign a <;> cases hsb : sign b <;> cases hfb : f (slot b) <;>
      simp_all [shade]
  · simp only [weight, if_neg conflict, two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_ofColor_le D slot sign true) (card_ofColor_le D slot sign false))

private theorem certificate_bound {G : Type} [AddCommGroup G] [Fintype G] {k : ℕ}
    (certificate : HasCertificate G k) :
    ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
      (∀ t : Finset G, (cayley S).IsClique (t : Set G) → t.card < k) ∧
      (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) → t.card < k) := by
  classical
  obtain ⟨m, slot, sign, _, hsum⟩ := certificate
  let candidates := (Finset.univ : Finset G).powersetCard k
  let prohibited := candidates.biUnion fun t => bad (differenceKeys t) slot sign
  have count : prohibited.card < Fintype.card (Fin m → Bool) := by
    rw [Fintype.card_pi_const, Fintype.card_bool]
    exact (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun t _ => card_bad_le (differenceKeys t) slot sign))).trans_lt hsum
  have strict : prohibited.card < (Finset.univ : Finset (Fin m → Bool)).card := by
    simpa only [Finset.card_univ] using count
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card strict
  let S : Set G := {d | shade slot sign f (key d) = true}
  have adj {x y : G} (hne : x ≠ y) :
      (cayley S).Adj x y ↔ shade slot sign f (key (x - y)) = true := by
    have symm : key (y - x) = key (x - y) := by rw [← neg_sub x y, key_neg]
    simp [cayley, SimpleGraph.fromRel_adj, hne, S, symm]
  have excluded (t : Finset G) (ht : t.card = k) (c : Bool) : ¬ f ∈ ofColor (differenceKeys t) slot sign c := by
    intro h
    have hm : t ∈ candidates := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht⟩
    apply hf
    apply Finset.mem_biUnion.mpr
    refine ⟨t, hm, ?_⟩
    cases c
    · exact Finset.mem_union.mpr (Or.inr h)
    · exact Finset.mem_union.mpr (Or.inl h)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro d hd
    simpa only [S, Set.mem_setOf_eq, key_neg] using hd
  · intro t clique
    by_contra! large
    obtain ⟨u, hu, hk⟩ := Finset.exists_subset_card_eq large
    apply excluded u hk true
    apply mem_ofColor.mpr
    intro d hd
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := differenceKeys_spec.mp hd
    exact (adj hxy).mp (clique (hu hx) (hu hy) hxy)
  · intro t indep
    by_contra! large
    obtain ⟨u, hu, hk⟩ := Finset.exists_subset_card_eq large
    apply excluded u hk false
    apply mem_ofColor.mpr
    intro d hd
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := differenceKeys_spec.mp hd
    have h := fun h => indep (hu hx) (hu hy) hxy ((adj hxy).mpr h)
    exact Bool.eq_false_iff.mpr h

/-- Signed-slot certificates for groups whose order is relatively prime to six. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G], 2 ≤ Fintype.card G →
    Nat.Coprime (Fintype.card G) 6 → HasCertificate G (C * Nat.log 2 (Fintype.card G) + 1)

/-- Signed-slot certificates for groups whose order is divisible by two or three. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G], 2 ≤ Fintype.card G →
    ¬ Nat.Coprime (Fintype.card G) 6 → HasCertificate G (C * Nat.log 2 (Fintype.card G) + 1)

theorem main : H1 → H2 → OMA.R_opg_ramsey_properties_of_cayley_graphs_R1.H2 := by
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
  refine ⟨max C₁ C₂, fun G _ _ hG => ?_⟩
  by_cases h : Nat.Coprime (Fintype.card G) 6
  · obtain ⟨S, symmetric, clique, indep⟩ := certificate_bound (h₁ G hG h)
    have mulLe := Nat.mul_le_mul_right (Nat.log 2 (Fintype.card G)) (le_max_left C₁ C₂)
    exact ⟨S, symmetric, fun t ht => (Nat.lt_succ_iff.mp (clique t ht)).trans mulLe,
      fun t ht => (Nat.lt_succ_iff.mp (indep t ht)).trans mulLe⟩
  · obtain ⟨S, symmetric, clique, indep⟩ := certificate_bound (h₂ G hG h)
    have mulLe := Nat.mul_le_mul_right (Nat.log 2 (Fintype.card G)) (le_max_right C₁ C₂)
    exact ⟨S, symmetric, fun t ht => (Nat.lt_succ_iff.mp (clique t ht)).trans mulLe,
      fun t ht => (Nat.lt_succ_iff.mp (indep t ht)).trans mulLe⟩

end OMA.R_opg_ramsey_properties_of_cayley_graphs_R1_H2_R1
