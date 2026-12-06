import OMAStatements.S_mo_291088

-- Finite-field graph partitions and half-set selection.

open Finset
open OMA.S_mo_291088

namespace MO291088

abbrev K := ZMod 2

def Closed {V : Type*} [Add V] (s : Finset V) : Prop :=
  ∀ x y z : V, x ∈ s → y ∈ s → z ∈ s → x + y + z ∈ s

lemma twice {V : Type*} [AddCommGroup V] [Module K V] (v : V) : v + v = 0 := by
  rw [← two_smul K v]
  have h : (2 : K) = 0 := by decide
  rw [h, zero_smul]

lemma subeq {V : Type*} [AddCommGroup V] [Module K V] (a b : V) : a - b = a + b := by
  rw [sub_eq_add_neg, (neg_eq_of_add_eq_zero_left (twice b : b + b = 0))]

noncomputable def direction {V : Type*} [AddCommGroup V] [Module K V]
    (s : Finset V) (a : V) (ha : a ∈ s) (hs : Closed s) : Submodule K V where
  carrier := {v | a + v ∈ s}
  zero_mem' := by simpa using ha
  add_mem' := by
    intro x y hx hy
    change a + x ∈ s at hx
    change a + y ∈ s at hy
    change a + (x + y) ∈ s
    convert hs (a + x) (a + y) a hx hy ha using 1
    calc
      a + (x + y) = (x + y) + (a + a) + a := by rw [twice, add_zero, add_comm]
      _ = _ := by abel
  smul_mem' := by
    intro c x hx
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> first | left; rfl | right; rfl
    change a + c • x ∈ s
    rcases hc with rfl | rfl
    · simpa using ha
    · simpa using hx

noncomputable def directionEquiv {V : Type*} [AddCommGroup V] [Module K V]
    (s : Finset V) (a : V) (ha : a ∈ s) (hs : Closed s) :
    direction s a ha hs ≃ s where
  toFun v := ⟨a + v, v.property⟩
  invFun v := ⟨v - a, by
    change a + ((v : V) - a) ∈ s
    simpa [add_comm] using v.property⟩
  left_inv v := by ext; simp
  right_inv v := by ext; simp

lemma card_direction {V : Type*} [AddCommGroup V] [Module K V] [Finite V]
    (s : Finset V) (a : V) (ha : a ∈ s) (hs : Closed s) :
    s.card = 2 ^ Module.finrank K (direction s a ha hs) := by
  classical
  letI := Fintype.ofFinite (direction s a ha hs)
  calc
    s.card = Fintype.card (direction s a ha hs) := by
      simpa using (Fintype.card_congr (directionEquiv s a ha hs)).symm
    _ = 2 ^ Module.finrank K (direction s a ha hs) := by
      simpa [K, ZMod.card] using (Module.card_eq_pow_finrank (K := K) (V := direction s a ha hs))

-- A point and a basis of the direction determine every affine flat.
noncomputable def decodeFlat {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
    (k : ℕ) (p : V × (Fin k → V)) : Finset V := by
  classical
  exact univ.filter (fun v => v - p.1 ∈ Submodule.span K (Set.range p.2))

lemma exists_decodeFlat {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
    (k : ℕ) (s : Finset V) (hc : s.card = 2 ^ k) (hs : Closed s) :
    ∃ p, decodeFlat k p = s := by
  classical
  obtain ⟨a, ha⟩ : s.Nonempty := Finset.card_pos.mp (by rw [hc]; positivity)
  let W := direction s a ha hs
  have hw : Module.finrank K W = k := by
    apply (Nat.pow_right_injective (by decide : 1 < 2))
    change 2 ^ Module.finrank K (direction s a ha hs) = 2 ^ k
    rw [← card_direction s a ha hs, hc]
  let b := Module.finBasisOfFinrankEq K W hw
  have hspan : Submodule.span K (Set.range fun i => ((b i : W) : V)) = W := by
    change Submodule.span K (Set.range (W.subtype ∘ b)) = W
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  refine ⟨(a, fun i => b i), ?_⟩
  ext v
  simp only [decodeFlat, mem_filter, mem_univ, true_and, hspan]
  change a + (v - a) ∈ s ↔ v ∈ s
  simp

lemma subset_card_count {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
    (k : ℕ) (P : Finset (Finset V))
    (hP : ∀ s ∈ P, s.card = 2 ^ k ∧ Closed s) :
    P.card ≤ Fintype.card V ^ (k + 1) := by
  classical
  have hh : P ⊆ univ.image (decodeFlat (V := V) k) := by
    intro s hs
    obtain ⟨p, hp⟩ := exists_decodeFlat k s (hP s hs).1 (hP s hs).2
    exact mem_image.mpr ⟨p, mem_univ _, hp⟩
  refine (card_le_card hh).trans (card_image_le.trans ?_)
  simp [pow_succ, Nat.mul_comm]


-- Count all forbidden supersets, then use complementation to find a large good set.
lemma balanced_avoid {ι α : Type*} [Fintype α]
    (P : Finset ι) (U : ι → Finset α) {L E M q : ℕ}
    (hP : P.card ≤ 2 ^ L) (hU : ∀ i ∈ P, E ≤ (U i).card)
    (hM : Fintype.card α = M) (hq : 2 * q = M) (hE : E ≤ M) (hL : L + 2 ≤ E) :
    ∃ H : Finset α, H.card = q ∧ ∀ i ∈ P, ¬ U i ⊆ H := by
  classical
  let all := (univ : Finset α).powerset
  let supersets (i : ι) := all.filter (U i ⊆ ·)
  let bad := P.biUnion supersets
  have hcAll : all.card = 2 ^ M := by simp [all, hM]
  have hsupersets (i : ι) (hi : i ∈ P) : (supersets i).card ≤ 2 ^ (M - E) := by
    have hi' : (supersets i).card ≤ ((univ : Finset α) \ U i).powerset.card := by
      apply Finset.card_le_card_of_injOn (fun s => s \ U i)
      · intro s hs
        exact mem_powerset.mpr (by
          intro x hx
          simp at hx ⊢
          exact hx.2)
      · intro s hs t ht he
        have hs' := (mem_filter.mp hs).2
        have ht' := (mem_filter.mp ht).2
        calc
          s = (s \ U i) ∪ U i := (sdiff_union_of_subset hs').symm
          _ = (t \ U i) ∪ U i := congrArg (· ∪ U i) he
          _ = t := sdiff_union_of_subset ht'
    refine hi'.trans ?_
    rw [card_powerset, card_sdiff_of_subset (subset_univ _), card_univ, hM]
    exact Nat.pow_le_pow_right (by decide) (by have := hU i hi; omega)
  have hcBad : bad.card ≤ 2 ^ L * 2 ^ (M - E) := by
    calc
      bad.card ≤ ∑ i ∈ P, (supersets i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ P, 2 ^ (M - E) := sum_le_sum hsupersets
      _ = P.card * 2 ^ (M - E) := by simp
      _ ≤ 2 ^ L * 2 ^ (M - E) := Nat.mul_le_mul_right _ hP
  by_contra hn
  push Not at hn
  have hlarge (s : Finset α) (hs : q ≤ s.card) : s ∈ bad := by
    obtain ⟨t, ht, htc⟩ := exists_subset_card_eq hs
    obtain ⟨i, hi, hti⟩ := hn t htc
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hti.trans ht⟩⟩
  have hcover : all ⊆ bad ∪ bad.image (fun s => (univ : Finset α) \ s) := by
    intro s _
    by_cases hs : q ≤ s.card
    · exact mem_union_left _ (hlarge s hs)
    · refine mem_union_right _ (mem_image.mpr ⟨univ \ s, hlarge _ ?_, ?_⟩)
      · rw [card_sdiff_of_subset (subset_univ _), card_univ, hM]
        omega
      · ext x
        simp
  have hbound : all.card ≤ 2 * (2 ^ L * 2 ^ (M - E)) := by
    calc
      all.card ≤ (bad ∪ bad.image (fun s => (univ : Finset α) \ s)).card := card_le_card hcover
      _ ≤ bad.card + (bad.image (fun s => (univ : Finset α) \ s)).card := card_union_le _ _
      _ ≤ 2 * bad.card := by have := card_image_le (s := bad) (f := fun s => (univ : Finset α) \ s); omega
      _ ≤ _ := Nat.mul_le_mul_left _ hcBad
  rw [hcAll, ← pow_add, ← pow_succ'] at hbound
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show L + (M - E) + 1 < M by omega)).not_ge hbound

section Graph

variable {Y F : Type*} [AddCommGroup Y] [Module K Y] [Fintype Y]
  [Field F] [Algebra K F] [Fintype F]

def tag (L : Y →ₗ[K] F) (w : F) (p : Y × F) : F := p.2 / (w + L p.1)

lemma tag_eq_iff (L : Y →ₗ[K] F) (w : F)
    (hw : ∀ y, w + L y ≠ 0) (p : Y × F) (a : F) :
    tag L w p = a ↔ p.2 = a * (w + L p.1) :=
  div_eq_iff (hw p.1)

noncomputable def fiber {V I : Type*} (tag : V → I) (A : Finset V) (a : I) : Finset V := by
  classical
  exact A.filter (fun v => tag v = a)

lemma mem_fiber {V I : Type*} (tag : V → I) (A : Finset V) (a : I) (v : V) :
    v ∈ fiber tag A a ↔ v ∈ A ∧ tag v = a := by
  classical
  exact mem_filter

lemma whole_fiber (L : Y →ₗ[K] F) (w : F) (hw : ∀ y, w + L y ≠ 0) (a : F) :
    (fiber (tag L w) univ a).card = Fintype.card Y ∧ Closed (fiber (tag L w) univ a) := by
  classical
  have hmem (p : Y × F) :
      p ∈ fiber (tag L w) univ a ↔ p.2 = a * (w + L p.1) := by
    simp only [mem_fiber, mem_univ, true_and, tag_eq_iff L w hw]
  constructor
  · let f : Y ↪ Y × F := ⟨fun y => (y, a * (w + L y)), fun _ _ h => congrArg Prod.fst h⟩
    have hs : fiber (tag L w) univ a = univ.map f := by
      ext p
      rw [hmem, mem_map]
      constructor
      · intro h
        exact ⟨p.1, mem_univ _, Prod.ext rfl h.symm⟩
      · rintro ⟨y, _, rfl⟩
        rfl
    rw [hs, card_map, card_univ]
  · intro x y z hx hy hz
    rw [hmem] at hx hy hz ⊢
    change x.2 + y.2 + z.2 = a * (w + L (x.1 + y.1 + z.1))
    have hw' : w + w = 0 := twice w
    rw [hx, hy, hz, map_add, map_add, ← mul_add, ← mul_add]
    congr 1
    calc
      (w + L x.1) + (w + L y.1) + (w + L z.1) =
          (w + w) + (w + (L x.1 + L y.1 + L z.1)) := by abel
      _ = _ := by rw [hw', zero_add]

-- Different labels give graph directions with trivial intersection.
lemma fiber_mul_bound (L : Y →ₗ[K] F) (hL : Function.Injective L)
    (w : F) (hw : ∀ y, w + L y ≠ 0)
    (A : Finset (Y × F)) (hA : Closed A) (o : Y × F) (ho : o ∈ A)
    {a b : F} (hab : a ≠ b) :
    (fiber (tag L w) A a).card * (fiber (tag L w) A b).card ≤ A.card := by
  classical
  rw [← card_product]
  apply card_le_card_of_injOn (fun (p : (Y × F) × (Y × F)) => p.1 + p.2 + o)
  · rintro ⟨p,q⟩ hpq
    have h := mem_product.mp hpq
    exact hA p q o ((mem_fiber ..).mp h.1).1 ((mem_fiber ..).mp h.2).1 ho
  · rintro ⟨p,q⟩ hpq ⟨p',q'⟩ hpq' h
    have hpq := mem_product.mp hpq
    have hpq' := mem_product.mp hpq'
    have hp := (tag_eq_iff L w hw p a).mp ((mem_fiber ..).mp hpq.1).2
    have hq := (tag_eq_iff L w hw q b).mp ((mem_fiber ..).mp hpq.2).2
    have hp' := (tag_eq_iff L w hw p' a).mp ((mem_fiber ..).mp hpq'.1).2
    have hq' := (tag_eq_iff L w hw q' b).mp ((mem_fiber ..).mp hpq'.2).2
    have he : p + q = p' + q' := add_right_cancel h
    have he₁ : p.1 + q.1 = p'.1 + q'.1 := congrArg Prod.fst he
    have he₂ : p.2 + q.2 = p'.2 + q'.2 := congrArg Prod.snd he
    have hd : p.1 - p'.1 = q'.1 - q.1 := by
      apply (sub_eq_sub_iff_add_eq_add).2
      simpa [add_comm] using he₁
    have hf : p.2 - p'.2 = q'.2 - q.2 := by
      apply (sub_eq_sub_iff_add_eq_add).2
      simpa [add_comm] using he₂
    rw [hp, hp', hq, hq', ← mul_sub, ← mul_sub,
      add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← map_sub, ← map_sub, ← hd,
      ← sub_eq_zero, ← sub_mul] at hf
    have hzero := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hab)
    have hpp : p.1 = p'.1 := sub_eq_zero.mp (hL (hzero.trans L.map_zero.symm))
    have hpp' : p = p' := Prod.ext hpp (by rw [hp, hp', hpp])
    rw [hpp'] at he
    exact Prod.ext hpp' (add_left_cancel he)

end Graph
section Small

variable {Y F : Type*} [AddCommGroup Y] [Module K Y] [Fintype Y]
  [Field F] [Algebra K F] [Fintype F]

-- After removing the largest fiber, each remaining fiber is small.
lemma many_tags [DecidableEq F] (L : Y →ₗ[K] F) (hL : Function.Injective L)
    (w : F) (hw : ∀ y, w + L y ≠ 0)
    (A : Finset (Y × F)) (hA : Closed A) {d b : ℕ}
    (hc : A.card = 2 ^ (d + 1)) (hy : Fintype.card Y = 2 ^ d) (hb : 2 * b < d) :
    2 ^ b ≤ (A.image (tag L w)).card := by
  classical
  let t := tag L w
  let I := A.image t
  obtain ⟨o, ho⟩ : A.Nonempty := card_pos.mp (by rw [hc]; positivity)
  have hI : I.Nonempty := ⟨t o, mem_image_of_mem t ho⟩
  obtain ⟨a, ha, hamax⟩ := exists_max_image I (fun i => (fiber t A i).card) hI
  have hcap : (fiber t A a).card ≤ 2 ^ d := by
    rw [← hy, ← (whole_fiber L w hw a).1]
    exact card_le_card fun x hx => (mem_fiber ..).mpr ⟨mem_univ _, ((mem_fiber ..).mp hx).2⟩
  let T := 2 ^ (d - b)
  have hpower : 2 ^ (d + 1) ≤ T * T := by
    dsimp [T]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hother (i : F) (hi : i ∈ I.erase a) : (fiber t A i).card ≤ T := by
    by_contra! hh
    have hmax := hamax i (mem_of_mem_erase hi)
    have hprod := fiber_mul_bound L hL w hw A hA o ho (ne_of_mem_erase hi)
    change (fiber t A i).card * (fiber t A a).card ≤ A.card at hprod
    have hup : T * T < (fiber t A i).card * (fiber t A a).card :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hh (by dsimp [T]; positivity))
        (Nat.mul_le_mul_left _ (hh.le.trans hmax))
    omega
  have hsub : fiber t A a ⊆ A := fun x hx => ((mem_fiber ..).mp hx).1
  have hremainder : 2 ^ d ≤ (A \ fiber t A a).card := by
    rw [card_sdiff_of_subset hsub, hc, pow_succ]
    omega
  have hcover : A \ fiber t A a ⊆ (I.erase a).biUnion (fiber t A) := by
    intro x hx
    obtain ⟨hxA, hxa⟩ := mem_sdiff.mp hx
    have hne : t x ≠ a := fun h => hxa ((mem_fiber ..).mpr ⟨hxA, h⟩)
    exact mem_biUnion.mpr ⟨t x, mem_erase.mpr ⟨hne, mem_image_of_mem _ hxA⟩,
      (mem_fiber ..).mpr ⟨hxA, rfl⟩⟩
  have hbound : 2 ^ d ≤ I.card * T := by
    calc
      2 ^ d ≤ (A \ fiber t A a).card := hremainder
      _ ≤ ((I.erase a).biUnion (fiber t A)).card := card_le_card hcover
      _ ≤ ∑ i ∈ I.erase a, (fiber t A i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ I.erase a, T := sum_le_sum hother
      _ = (I.erase a).card * T := by simp
      _ ≤ I.card * T := Nat.mul_le_mul_right _ (card_le_card (erase_subset ..))
  have heq : 2 ^ d = 2 ^ b * T := by
    dsimp [T]
    rw [← pow_add, Nat.add_sub_of_le (by omega : b ≤ d)]
  rw [heq] at hbound
  exact Nat.le_of_mul_le_mul_right hbound (show 0 < T from Nat.two_pow_pos _)

end Small
section Large

variable {Y₀ Y₁ F : Type*} [AddCommGroup Y₀] [Module K Y₀]
  [AddCommGroup Y₁] [Module K Y₁] [Fintype Y₁]
  [Field F] [Algebra K F] [Fintype F]

def fieldPair (ℓ : F →ₗ[K] K) (v : F) : Module.Dual K F :=
  ℓ.comp ((LinearMap.mul K F) v)

lemma fieldPair_injective (ℓ : F →ₗ[K] K) (c : F) (hc : ℓ c = 1) :
    Function.Injective (fieldPair ℓ) := by
  intro u v he
  by_contra huv
  let x := (u - v)⁻¹ * c
  have hx : (u - v) * x = c := by
    dsimp [x]
    rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr huv), one_mul]
  have hv : ℓ (u * x) = ℓ (v * x) := congrArg (fun f : Module.Dual K F => f x) he
  have hz : ℓ ((u - v) * x) = 0 := by rw [sub_mul, map_sub, hv, sub_self]
  rw [hx, hc] at hz
  exact one_ne_zero hz

lemma half_kernel (ℓ : F →ₗ[K] K) (c : F) (hc : ℓ c = 1) :
    2 * (fiber ℓ univ (0 : K)).card = Fintype.card F := by
  classical
  letI : Fintype (LinearMap.ker ℓ) := Fintype.ofFinite _
  have hs : Function.Surjective ℓ := fun a => ⟨a • c, by simp [hc]⟩
  have hr := ℓ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self] at hr
  have he : (fiber ℓ univ (0 : K)).card = Fintype.card (LinearMap.ker ℓ) := by
    let e : fiber ℓ univ (0 : K) ≃ LinearMap.ker ℓ :=
      ⟨fun x => ⟨x, LinearMap.mem_ker.mpr ((mem_fiber ..).mp x.property).2⟩,
       fun x => ⟨x, (mem_fiber ..).mpr ⟨mem_univ _, LinearMap.mem_ker.mp x.property⟩⟩,
       fun _ => rfl, fun _ => rfl⟩
    simpa using Fintype.card_congr e
  rw [he, Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker ℓ),
    Module.card_eq_pow_finrank (K := K) (V := F), ← hr, pow_add]
  simp [K, ZMod.card]

-- Nonzero reciprocal denominators leave at least one unused point in their span.
lemma large_bound (L : (Y₀ × Y₁) →ₗ[K] F)
    (hL : ∀ y z, L y = L z → y.2 = z.2 → y = z)
    (w : F) (hw : ∀ y, w + L y ≠ 0)
    (ℓ : F →ₗ[K] K) (c : F) (hc : ℓ c = 1)
    (A : Finset ((Y₀ × Y₁) × F)) (hA : Closed A)
    (hH : ∀ x ∈ A, ℓ (tag L w x) = 0) :
    A.card < Fintype.card F * Fintype.card Y₁ := by
  classical
  let q (x : (Y₀ × Y₁) × F) := w + L x.1
  let I := A.image q
  have hrep (i : I) : ∃ x, x ∈ A ∧ q x = (i : F) := mem_image.mp i.property
  let r (i : I) := (hrep i).choose
  have hr (i : I) : r i ∈ A ∧ q (r i) = (i : F) := (hrep i).choose_spec
  let t (x : A) : I := ⟨q x, mem_image_of_mem _ x.property⟩
  let δ (x : A) : (Y₀ × Y₁) × F := (x : (Y₀ × Y₁) × F) - r (t x)
  have hδ (x : A) : L (δ x).1 = 0 := by
    have he : w + L (r (t x)).1 = w + L x.val.1 := (hr (t x)).2
    change L (x.val.1 - (r (t x)).1) = 0
    rw [map_sub, add_left_cancel he, sub_self]
  let Q := Submodule.span K (Set.range fun i : I => ((i : F)⁻¹))
  letI : Fintype Q := Fintype.ofFinite _
  letI : Finite (Module.Dual K F) :=
    Finite.of_injective (fun f : Module.Dual K F => (f : F → K)) DFunLike.coe_injective
  letI : Fintype Q.dualAnnihilator := Fintype.ofFinite _
  have hone (i : I) : ((i : F)⁻¹) ≠ 0 :=
    inv_ne_zero (by rw [← (hr i).2]; exact hw (r i).1)
  have hiCard : I.card < Fintype.card Q := by
    let f : Option I → Q
      | none => 0
      | some i => ⟨(i : F)⁻¹, Submodule.subset_span (Set.mem_range_self i)⟩
    have hf : Function.Injective f := by
      intro i j h
      cases i with
      | none =>
        cases j with
        | none => rfl
        | some j => exact (hone j (congrArg Subtype.val h).symm).elim
      | some i =>
        cases j with
        | none => exact (hone i (congrArg Subtype.val h)).elim
        | some j =>
          have he : (i : F)⁻¹ = (j : F)⁻¹ := congrArg Subtype.val h
          exact congrArg some (Subtype.ext (inv_injective he))
    have hh := Fintype.card_le_of_injective f hf
    simpa using hh
  have hspan (x : A) : fieldPair ℓ (δ x).2 ∈ Q.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    have hle : Q ≤ LinearMap.ker (fieldPair ℓ (δ x).2) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hmem : r i + δ x ∈ A := by
        dsimp [δ]
        rw [subeq]
        rw [← add_assoc]
        exact hA (r i) x.val (r (t x)) (hr i).1 x.property (hr (t x)).1
      have hqi : q (r i + δ x) = (i : F) := by
        change w + L ((r i).1 + (δ x).1) = (i : F)
        rw [map_add, hδ, add_zero]
        exact (hr i).2
      have h₁ := hH _ hmem
      have h₂ := hH _ (hr i).1
      change ℓ (((r i).2 + (δ x).2) / q (r i + δ x)) = 0 at h₁
      change ℓ ((r i).2 / q (r i)) = 0 at h₂
      rw [hqi, add_div, map_add] at h₁
      rw [(hr i).2] at h₂
      rw [h₂, zero_add] at h₁
      exact LinearMap.mem_ker.mpr (by simpa [fieldPair, div_eq_mul_inv] using h₁)
    exact fun z hz => LinearMap.mem_ker.mp (hle hz)
  let f (x : A) : I × Y₁ × Q.dualAnnihilator :=
    (t x, x.val.1.2, ⟨fieldPair ℓ (δ x).2, hspan x⟩)
  have hf : Function.Injective f := by
    intro x y h
    have ht : t x = t y := congrArg Prod.fst h
    have hq : q x = q y := congrArg Subtype.val ht
    have hpad : x.val.1.2 = y.val.1.2 := congrArg (fun z => z.2.1) h
    have hp : fieldPair ℓ (δ x).2 = fieldPair ℓ (δ y).2 :=
      congrArg (fun z => (z.2.2 : Module.Dual K F)) h
    have hdiff := fieldPair_injective ℓ c hc hp
    change x.val.2 - (r (t x)).2 = y.val.2 - (r (t y)).2 at hdiff
    rw [ht] at hdiff
    exact Subtype.ext (Prod.ext (hL _ _ (add_left_cancel hq) hpad)
      (sub_left_inj.mp hdiff))
  have hbound := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, Fintype.card_prod] at hbound
  have hproduct : Fintype.card Q * Fintype.card Q.dualAnnihilator = Fintype.card F := by
    rw [Module.card_eq_pow_finrank (K := K) (V := Q),
      Module.card_eq_pow_finrank (K := K) (V := Q.dualAnnihilator),
      Module.card_eq_pow_finrank (K := K) (V := F), ← pow_add,
      Subspace.finrank_add_finrank_dualAnnihilator_eq]
  refine hbound.trans_lt ?_
  rw [← hproduct, Nat.mul_right_comm (Fintype.card Q), Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right hiCard (by positivity)

end Large
lemma lift_partition {n d : ℕ} {V F : Type*}
    [AddCommGroup V] [Module K V] [Fintype V] [Fintype F] [DecidableEq F]
    (e : Cube n ≃ₗ[K] V) (t : V → F)
    (hcard : Fintype.card F = 2 ^ (n - d))
    (hblock : ∀ a, (fiber t univ a).card = 2 ^ d ∧ Closed (fiber t univ a))
    (hbad : ∃ H : Finset F, 2 * H.card = Fintype.card F ∧
      ∀ A : Finset V, A.card = 2 ^ (d + 1) → Closed A → ¬ A.image t ⊆ H)
    (good : ∀ B : Finset (Finset (Cube n)), IsPartition d B →
      ∀ J : Finset (Finset (Cube n)), J ⊆ B → 2 * J.card = B.card →
        ∃ s : Finset (Cube n), AffineOfDim (d + 1) s ∧ s ⊆ J.biUnion id) : False := by
  classical
  obtain ⟨H, hH, havoid⟩ := hbad
  let block (a : F) := (fiber t univ a).map e.symm.toEquiv.toEmbedding
  have hmem (a : F) (v : Cube n) : v ∈ block a ↔ t (e v) = a := by
    change v ∈ (fiber t univ a).map e.symm.toEquiv.toEmbedding ↔ _
    rw [mem_map]
    constructor
    · rintro ⟨x, hx, h⟩
      change e.symm x = v at h
      have he : x = e v := by rw [← h, e.apply_symm_apply]
      exact he ▸ ((mem_fiber ..).mp hx).2
    · intro hv
      exact ⟨e v, (mem_fiber ..).mpr ⟨mem_univ _, hv⟩, e.symm_apply_apply _⟩
  have hcl (a : F) : AffineOfDim d (block a) := by
    refine ⟨(card_map _).trans (hblock a).1, ?_⟩
    intro x y z hx hy hz
    have hmem' (v : Cube n) : v ∈ block a ↔ e v ∈ fiber t univ a := by
      rw [hmem, mem_fiber]
      simp
    apply (hmem' _).mpr
    simpa only [map_add] using (hblock a).2 (e x) (e y) (e z)
      ((hmem' _).mp hx) ((hmem' _).mp hy) ((hmem' _).mp hz)
  have hinj : Function.Injective block := by
    intro a b h
    obtain ⟨x, hx⟩ : (block a).Nonempty := card_pos.mp (by rw [(hcl a).1]; positivity)
    exact ((hmem a x).mp hx).symm.trans ((hmem b x).mp (h ▸ hx))
  let f : F ↪ Finset (Cube n) := ⟨block, hinj⟩
  let B := univ.map f
  let J := H.map f
  have hB : IsPartition d B := by
    refine ⟨by simpa [B] using hcard, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨a, _, rfl⟩ := mem_map.mp hs
      exact hcl a
    · intro s hs u hu hne
      obtain ⟨a, _, rfl⟩ := mem_map.mp hs
      obtain ⟨b, _, rfl⟩ := mem_map.mp hu
      rw [Finset.disjoint_left]
      intro x hx hu
      have hab : a = b := ((hmem a x).mp hx).symm.trans ((hmem b x).mp hu)
      exact hne (congrArg f hab)
    · apply eq_univ_of_forall
      intro x
      exact mem_biUnion.mpr ⟨block (t (e x)), mem_map.mpr ⟨_, mem_univ _, rfl⟩,
        (hmem _ x).mpr rfl⟩
  have hJ : J ⊆ B := Finset.map_subset_map.mpr (subset_univ _)
  have hJcard : 2 * J.card = B.card := by simpa [J, B] using hH
  obtain ⟨s, hs, hsub⟩ := good B hB J hJ hJcard
  let A := s.map e.toEquiv.toEmbedding
  have hA (x : V) : x ∈ A ↔ e.symm x ∈ s := by
    change x ∈ s.map e.toEquiv.toEmbedding ↔ _
    rw [mem_map]
    constructor
    · rintro ⟨y, hy, h⟩
      change e y = x at h
      rw [← h, e.symm_apply_apply]
      exact hy
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply _⟩
  have hAc : Closed A := by
    intro x y z hx hy hz
    apply (hA _).mpr
    simpa only [map_add] using hs.2 _ _ _ ((hA _).mp hx) ((hA _).mp hy) ((hA _).mp hz)
  apply havoid A ((card_map _).trans hs.1) hAc
  intro a ha
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp (hsub ((hA _).mp hx))
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hu
  have he : t x = b := by simpa using (hmem b (e.symm x)).mp hxu
  exact he.symm ▸ hb

lemma cubeFintype (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube, ZMod.card]

lemma counter_partition {n d b : ℕ} (hd : d < n) (hb : 2 * b < d)
    (hgrowth : n * (d + 2) + 2 ≤ 2 ^ b)
    (good : ∀ B : Finset (Finset (Cube n)), IsPartition d B →
      ∀ J : Finset (Finset (Cube n)), J ⊆ B → 2 * J.card = B.card →
        ∃ s : Finset (Cube n), AffineOfDim (d + 1) s ∧ s ⊆ J.biUnion id) : False := by
  classical
  let m := n - d
  have hm : 0 < m := by dsimp [m]; omega
  let k := min d (m - 1)
  let F := GaloisField 2 m
  letI : Fintype F := Fintype.ofFinite F
  let Y := Cube k × Cube (d - k)
  have hk : k ≤ d := min_le_left _ _
  have hkm : k ≤ m - 1 := min_le_right _ _
  have hF : Module.finrank K F = m := GaloisField.finrank 2 hm.ne'
  have hFc : Fintype.card F = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m hm.ne'
  have hY : Fintype.card Y = 2 ^ d := by
    change Fintype.card (Cube k × Cube (d - k)) = _
    rw [Fintype.card_prod, cubeFintype, cubeFintype, ← pow_add, Nat.add_sub_of_le hk]
  have hV : Fintype.card (Y × F) = 2 ^ n := by
    rw [Fintype.card_prod, hY, hFc, ← pow_add, Nat.add_sub_of_le hd.le]
  let e : Cube n ≃ₗ[K] Y × F := LinearEquiv.ofFinrankEq _ _ (by
    change Module.finrank K (Cube n) = Module.finrank K ((Cube k × Cube (d - k)) × F)
    simp only [Cube, Module.finrank_fin_fun, Module.finrank_prod, hF]
    omega)
  let g : F ≃ₗ[K] Cube k × Cube (m - k - 1) × K := LinearEquiv.ofFinrankEq _ _ (by
    rw [hF]
    simp only [Cube, Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_self]
    omega)
  let L : Y →ₗ[K] F :=
    g.symm.toLinearMap.comp ((LinearMap.inl K _ _).comp (LinearMap.fst K _ _))
  let w : F := g.symm (0, 0, 1)
  have hcoord (y : Y) : g (L y) = (y.1, 0, 0) := by
    change g (g.symm _) = _
    rw [g.apply_symm_apply]
    rfl
  have hwcoord : g w = (0, 0, 1) := g.apply_symm_apply _
  have hw (y : Y) : w + L y ≠ 0 := by
    intro hz
    have he := congrArg (fun x => (g x).2.2) hz
    change (g (w + L y)).2.2 = (g 0).2.2 at he
    rw [map_add, map_zero, hcoord, hwcoord] at he
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using he)
  have hL (y z : Y) (h : L y = L z) (hpad : y.2 = z.2) : y = z := by
    have he := congrArg g h
    rw [hcoord, hcoord] at he
    have hfst : y.1 = z.1 :=
      congrArg (fun a : Cube k × Cube (m - k - 1) × K => a.1) he
    exact Prod.ext hfst hpad
  have hblock (a : F) : (fiber (tag L w) univ a).card = 2 ^ d ∧
      Closed (fiber (tag L w) univ a) := by simpa [hY] using whole_fiber L w hw a
  apply lift_partition e (tag L w) hFc hblock _ good
  by_cases hsmall : d < m
  · have hkd : k = d := min_eq_left (by omega)
    have hinj : Function.Injective L := by
      intro y z he
      apply hL _ _ he
      funext i
      exact Fin.elim0 (Fin.cast (by omega : d - k = 0) i)
    let P := (univ : Finset (Finset (Y × F))).filter
      (fun A => A.card = 2 ^ (d + 1) ∧ Closed A)
    have hP (A : Finset (Y × F)) : A ∈ P ↔ A.card = 2 ^ (d + 1) ∧ Closed A := by
      simp [P]
    have hcount : P.card ≤ 2 ^ (n * (d + 2)) := by
      have hh := subset_card_count (d + 1) P (fun A hA => (hP A).mp hA)
      rwa [hV, ← pow_mul] at hh
    have hdouble : 2 * 2 ^ (m - 1) = 2 ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    obtain ⟨H, hH, havoid⟩ := balanced_avoid P (fun A => A.image (tag L w)) hcount
      (fun A hA => many_tags L hinj w hw A ((hP A).mp hA).2 ((hP A).mp hA).1 hY hb)
      hFc hdouble
      (Nat.pow_le_pow_right (by decide) (by omega)) hgrowth
    exact ⟨H, by rw [hH, hFc, hdouble], fun A hc hA => havoid A ((hP A).mpr ⟨hc, hA⟩)⟩
  · let ℓ : F →ₗ[K] K := (LinearMap.snd K _ _).comp ((LinearMap.snd K _ _).comp g.toLinearMap)
    have hc : ℓ w = 1 := by
      change (g w).2.2 = 1
      rw [hwcoord]
    let H := fiber ℓ univ (0 : K)
    refine ⟨H, half_kernel ℓ w hc, ?_⟩
    intro A hAc hA hAH
    have htag (x : Y × F) (hx : x ∈ A) : ℓ (tag L w x) = 0 :=
      ((mem_fiber ..).mp (hAH (mem_image_of_mem _ hx))).2
    have hl := large_bound L hL w hw ℓ w hc A hA htag
    rw [hAc, hFc, cubeFintype, ← pow_add] at hl
    have he : m + (d - k) = d + 1 := by
      have : k = m - 1 := min_eq_right (by omega)
      omega
    rw [he] at hl
    exact (Nat.lt_irrefl _) hl
end MO291088

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291088.main) := by
  intro h
  obtain ⟨d, hlog, N, hgood⟩ := h
  obtain ⟨M, hM⟩ := hlog (16 / Real.log 2)
  let n := max 2 (max N M)
  have hn : 2 ≤ n := le_max_left _ _
  have hnN : N ≤ n := (le_max_left N M).trans (le_max_right _ _)
  have hnM : M ≤ n := (le_max_right N M).trans (le_max_right _ _)
  obtain ⟨hd, hgood⟩ := hgood n hnN
  let j := Nat.log 2 n
  have hj₀ : 1 ≤ j := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using hn)
  have hj₁ : (j : ℝ) * Real.log 2 ≤ Real.log n := by
    have he := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast he)
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj₂ : 16 * j ≤ d n := by
    have he := mul_le_mul_of_nonneg_left hj₁ (show 0 ≤ 16 / Real.log 2 by positivity)
    have hf : (16 / Real.log 2) * ((j : ℝ) * Real.log 2) = 16 * (j : ℝ) := by
      field_simp
    rw [hf] at he
    exact_mod_cast he.trans (hM n hnM)
  let b := 2 * j + 4
  have hb : 2 * b < d n := by dsimp [b]; omega
  have hp : n ≤ 2 ^ (j + 1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hestimate : n * (d n + 2) + 2 ≤ 2 ^ b := by
    calc
      n * (d n + 2) + 2 ≤ 4 * (n * n) := by nlinarith
      _ ≤ 4 * (2 ^ (j + 1) * 2 ^ (j + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp)
      _ = 2 ^ b := by
        change 2 ^ 2 * (2 ^ (j + 1) * 2 ^ (j + 1)) = 2 ^ b
        rw [← pow_add, ← pow_add]
        congr 1
        dsimp [b]
        omega
  exact MO291088.counter_partition hd hb hestimate hgood
