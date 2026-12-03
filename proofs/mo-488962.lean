import OMAStatements.S_mo_488962

/-!
Independent structural enumeration of visible voxel sets. Source: Kael Eppcohen,
MO488962; statement/definitions/corrected numeral: @Air-crypto, f2937dfa16.
The proof decomposes fixed points into independent panel-owner fibers.
Generic cardinality ingredients: Mathlib, including Mario Carneiro.
-/

open scoped BigOperators

namespace D8Voxel

abbrev Voxel := Fin 3 → Fin 4
abbrev Filling := Voxel → Bool
abbrev Center := Fin 3 → Bool
abbrev Panel := Center × Fin 3

def cv (c : Center) : Voxel := fun i => if c i then 2 else 1

def flip (c : Center) (i : Fin 3) : Center := Function.update c i (!(c i))

def pv (p : Panel) : Voxel :=
  Function.update (cv p.1) p.2 (if p.1 p.2 then 3 else 0)

abbrev Other := {x : Voxel // (∀ c, cv c ≠ x) ∧ ∀ p, pv p ≠ x}

instance : Fintype Other := inferInstance

def assemble : Center ⊕ Panel ⊕ Other → Voxel
  | .inl c => cv c
  | .inr (.inl p) => pv p
  | .inr (.inr x) => x.val

set_option maxRecDepth 4096 in
lemma assemble_bijective : Function.Bijective assemble := by decide

lemma other_card : Fintype.card Other = 32 := by decide

lemma flip_twice : ∀ c i, flip (flip c i) i = c := by decide

def ray (x : Voxel) (i : Fin 3) (high : Bool) : Finset Voxel :=
  (Finset.univ.filter fun a : Fin 4 => if high then x i < a else a < x i).image
    (Function.update x i)

lemma ray_center : ∀ (c : Center) (i : Fin 3) (high : Bool),
    ray (cv c) i high = if high = c i then {pv (c, i)}
      else {cv (flip c i), pv (flip c i, i)} := by decide

lemma outward : ∀ x : Voxel, (∀ c, cv c ≠ x) →
    ∃ i high, ray x i high = ∅ := by decide

def Clear (f : Filling) (x : Voxel) (i : Fin 3) (high : Bool) : Prop :=
  ∀ a : Fin 4, (if high then x i < a else a < x i) →
    f (Function.update x i a) = false

instance (f : Filling) (x : Voxel) (i : Fin 3) (high : Bool) :
    Decidable (Clear f x i high) := by unfold Clear; infer_instance

def sf (f : Filling) : Filling := fun x => decide (f x = true ∧ ∃ i high, Clear f x i high)

lemma clear_ray (f : Filling) (x : Voxel) (i : Fin 3) (high : Bool) :
    Clear f x i high ↔ ∀ y ∈ ray x i high, f y = false := by
  unfold Clear ray
  constructor
  · intro h y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    exact h a (Finset.mem_filter.mp ha).2
  · intro h a ha
    exact h _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)

lemma sf_true (f : Filling) (x : Voxel) :
    sf f x = true ↔ f x = true ∧ ∃ i high, Clear f x i high := by
  simp [sf]

lemma sf_le (f : Filling) (x : Voxel) (hx : sf f x = true) : f x = true :=
  ((sf_true f x).1 hx).1

lemma clear_shrink (f g : Filling) (hle : ∀ x, g x = true → f x = true)
    (x : Voxel) (i : Fin 3) (high : Bool) (h : Clear f x i high) :
    Clear g x i high := by
  intro a ha
  have hf := h a ha
  cases hg : g (Function.update x i a)
  · rfl
  · have := hle _ hg
    rw [hf] at this
    contradiction

lemma sf_idempotent (f : Filling) : sf (sf f) = sf f := by
  funext x
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact sf_le (sf f) x
  · intro hx
    rcases (sf_true f x).1 hx with ⟨_, i, high, hc⟩
    apply (sf_true (sf f) x).2
    exact ⟨hx, i, high, clear_shrink f (sf f) (sf_le f) x i high hc⟩

def rangeFixedEquiv : Set.range sf ≃ {f : Filling // sf f = f} where
  toFun f := ⟨f.val, by
    rcases f.property with ⟨g, hg⟩
    rw [← hg]
    exact sf_idempotent g⟩
  invFun f := ⟨f.val, ⟨f.val, f.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma sf_outside (f : Filling) (x : Voxel) (hx : ∀ c, cv c ≠ x) : sf f x = f x := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact sf_le f x
  · intro hf
    rcases outward x hx with ⟨i, high, hr⟩
    apply (sf_true f x).2
    refine ⟨hf, i, high, (clear_ray f x i high).2 ?_⟩
    simp [hr]

lemma clear_center_iff (f : Filling) (c : Center) :
    (∃ i high, Clear f (cv c) i high) ↔
      ∃ i, f (pv (c, i)) = false ∨
        (f (cv (flip c i)) = false ∧ f (pv (flip c i, i)) = false) := by
  constructor
  · rintro ⟨i, high, hc⟩
    have h := (clear_ray f (cv c) i high).1 hc
    rw [ray_center] at h
    refine ⟨i, ?_⟩
    by_cases hh : high = c i
    · rw [if_pos hh] at h
      exact Or.inl (h _ (Finset.mem_singleton_self _))
    · rw [if_neg hh] at h
      exact Or.inr ⟨h _ (Finset.mem_insert_self _ _),
        h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  · rintro ⟨i, h | h⟩
    · refine ⟨i, c i, (clear_ray f (cv c) i (c i)).2 ?_⟩
      rw [ray_center, if_pos rfl]
      intro y hy
      have hy' := Finset.mem_singleton.mp hy
      subst y
      exact h
    · refine ⟨i, !(c i), (clear_ray f (cv c) i (!(c i))).2 ?_⟩
      have hi : (!(c i)) ≠ c i := by cases c i <;> decide
      rw [ray_center, if_neg hi]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact h.1
      · have hy' := Finset.mem_singleton.mp hy
        subst y
        exact h.2

lemma fixed_iff (f : Filling) : sf f = f ↔
    ∀ c : Center, f (cv c) = true →
      ∃ i, f (pv (c, i)) = false ∨
        (f (cv (flip c i)) = false ∧ f (pv (flip c i, i)) = false) := by
  constructor
  · intro hf c hc
    apply (clear_center_iff f c).1
    have hsf : sf f (cv c) = true := by rw [hf]; exact hc
    exact ((sf_true f _).1 hsf).2
  · intro H
    funext x
    apply Bool.eq_iff_iff.mpr
    constructor
    · exact sf_le f x
    · intro hx
      by_cases hc : ∃ c, cv c = x
      · rcases hc with ⟨c, rfl⟩
        exact (sf_true f _).2 ⟨hx, (clear_center_iff f c).2 (H c hx)⟩
      · have hne : ∀ c, cv c ≠ x := by simpa using hc
        rw [sf_outside f x hne]
        exact hx

section Fibers

variable {P Y : Type*}

abbrev Fiber (owner : P → Y) (y : Y) := {p : P // owner p = y}

def localEquiv (owner : P → Y) (C : ∀ y, (Fiber owner y → Bool) → Prop) :
    {f : P → Bool // ∀ y, C y (fun p => f p.val)} ≃
      (∀ y, {g : Fiber owner y → Bool // C y g}) where
  toFun f y := ⟨fun p => f.val p.val, f.property y⟩
  invFun g := ⟨fun p => (g (owner p)).val ⟨p, rfl⟩, by
    intro y
    have h : (fun p : Fiber owner y => (g (owner p.val)).val ⟨p.val, rfl⟩) = (g y).val := by
      funext p
      rcases p with ⟨p, hp⟩
      cases hp
      rfl
    rw [h]
    exact (g y).property⟩
  left_inv f := by apply Subtype.ext; funext p; rfl
  right_inv g := by
    funext y
    apply Subtype.ext
    funext p
    rcases p with ⟨p, hp⟩
    cases hp
    rfl

lemma card_local [Fintype P] [Fintype Y] (owner : P → Y)
    (C : ∀ y, (Fiber owner y → Bool) → Prop) :
    Nat.card {f : P → Bool // ∀ y, C y (fun p => f p.val)} =
      ∏ y, Nat.card {g : Fiber owner y → Bool // C y g} := by
  classical
  rw [Nat.card_congr (localEquiv owner C)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi]

lemma exists_false_iff {K : Type*} (f : K → Bool) :
    (∃ k, f k = false) ↔ f ≠ fun _ => true := by
  constructor
  · rintro ⟨k, hk⟩ h
    have hh := congrFun h k
    simp only [hk] at hh
    contradiction
  · intro h
    by_contra! H
    apply h
    funext k
    cases hk : f k <;> simp_all

lemma card_exists_false {K : Type*} [Fintype K] :
    Nat.card {f : K → Bool // ∃ k, f k = false} = 2 ^ Fintype.card K - 1 := by
  classical
  let e : {f : K → Bool // ∃ k, f k = false} ≃
      {f : K → Bool // ¬ f = fun _ => true} :=
    Equiv.subtypeEquivRight (fun f => exists_false_iff f)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp

end Fibers


def owner (b : Center → Bool) (p : Panel) : Option Center :=
  if b p.1 then some p.1 else if b (flip p.1 p.2) then some (flip p.1 p.2) else none

def PanelGood (b : Center → Bool) (p : Panel → Bool) : Prop :=
  ∀ c, b c = true → ∃ i, p (c, i) = false ∨
    (b (flip c i) = false ∧ p (flip c i, i) = false)

def GoodFiber (b : Center → Bool) (y : Option Center)
    (g : Fiber (owner b) y → Bool) : Prop :=
  match y with
  | none => True
  | some c => b c = true → ∃ p, g p = false

lemma owner_conditions (b : Center → Bool) (p : Panel → Bool) :
    PanelGood b p ↔ ∀ y, GoodFiber b y (fun q => p q.val) := by
  constructor
  · intro H y
    cases y with
    | none => trivial
    | some c =>
      intro hc
      rcases H c hc with ⟨i, h | ⟨hn, hp⟩⟩
      · exact ⟨⟨(c, i), by simp [owner, hc]⟩, h⟩
      · exact ⟨⟨(flip c i, i), by simp [owner, hn, flip_twice, hc]⟩, hp⟩
  · intro H c hc
    rcases H (some c) hc with ⟨⟨⟨a, i⟩, ho⟩, hp⟩
    cases hb : b a with
    | true =>
      have heq : a = c := by simpa [owner, hb] using ho
      subst c
      exact ⟨i, Or.inl hp⟩
    | false =>
      cases hn : b (flip a i) with
      | false => simp [owner, hb, hn] at ho
      | true =>
        have heq : flip a i = c := by simpa [owner, hb, hn] using ho
        have hflip : flip c i = a := by rw [← heq, flip_twice]
        refine ⟨i, Or.inr ?_⟩
        rw [hflip]
        exact ⟨hb, hp⟩

def countFactor (b : Center → Bool) (y : Option Center) : ℕ :=
  match y with
  | none => 2 ^ Fintype.card (Fiber (owner b) none)
  | some c => if b c then 2 ^ Fintype.card (Fiber (owner b) (some c)) - 1
      else 2 ^ Fintype.card (Fiber (owner b) (some c))

lemma card_fiber_good (b : Center → Bool) (y : Option Center) :
    Nat.card {g : Fiber (owner b) y → Bool // GoodFiber b y g} = countFactor b y := by
  classical
  cases y with
  | none => simp [GoodFiber, countFactor, Nat.card_eq_fintype_card]
  | some c =>
    cases hb : b c with
    | false => simp [GoodFiber, countFactor, hb, Nat.card_eq_fintype_card]
    | true => simpa [GoodFiber, countFactor, hb] using (card_exists_false (K := Fiber (owner b) (some c)))

lemma card_panel_good (b : Center → Bool) :
    Nat.card {p : Panel → Bool // PanelGood b p} = ∏ y, countFactor b y := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun p => owner_conditions b p))]
  rw [card_local]
  exact Finset.prod_congr rfl (fun y _ => card_fiber_good b y)

def coreCount : ℕ := ∑ b : Center → Bool, ∏ y, countFactor b y


lemma centerIndex_bound : ∀ c : Center,
    (c 0).toNat + 2 * (c 1).toNat + 4 * (c 2).toNat < 8 := by decide

def centerIndex (c : Center) : Fin 8 :=
  ⟨(c 0).toNat + 2 * (c 1).toNat + 4 * (c 2).toNat, centerIndex_bound c⟩

lemma centerIndex_surjective : Function.Surjective centerIndex := by decide

def maskFn (m : Fin 256) (c : Center) : Bool := m.val.testBit (centerIndex c).val

lemma maskFn_injective : Function.Injective maskFn := by
  intro m n h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · rcases centerIndex_surjective ⟨i, hi⟩ with ⟨c, hc⟩
    have hh := congrFun h c
    change m.val.testBit (centerIndex c).val = n.val.testBit (centerIndex c).val at hh
    simpa only [hc] using hh
  · have hpow : (2 : ℕ) ^ 8 ≤ 2 ^ i := by gcongr <;> omega
    have hm : m.val < 2 ^ i := lt_of_lt_of_le m.isLt hpow
    have hn : n.val < 2 ^ i := lt_of_lt_of_le n.isLt hpow
    rw [Nat.testBit_eq_false_of_lt hm, Nat.testBit_eq_false_of_lt hn]

noncomputable def maskEquiv : Fin 256 ≃ (Center → Bool) :=
  Equiv.ofBijective maskFn ((Fintype.bijective_iff_injective_and_card maskFn).2
    ⟨maskFn_injective, by simp [Center]⟩)

def fastFiberSize (b : Center → Bool) (y : Option Center) : ℕ :=
  (Finset.univ.filter fun p : Panel => owner b p = y).card

def fastFactor (b : Center → Bool) (y : Option Center) : ℕ :=
  match y with
  | none => 2 ^ fastFiberSize b none
  | some c => if b c then 2 ^ fastFiberSize b (some c) - 1
      else 2 ^ fastFiberSize b (some c)

lemma countFactor_fast (b : Center → Bool) (y : Option Center) :
    countFactor b y = fastFactor b y := by
  cases y <;> simp only [countFactor, fastFactor, fastFiberSize, Fintype.card_subtype]

def fastCoreCount : ℕ := ∑ m : Fin 256, ∏ y, fastFactor (maskFn m) y

lemma coreCount_fast : coreCount = fastCoreCount := by
  have he : coreCount = ∑ m : Fin 256, ∏ y, countFactor (maskFn m) y := by
    exact (maskEquiv.sum_comp (fun b => ∏ y, countFactor b y)).symm
  rw [he]
  apply Finset.sum_congr rfl
  intro m hm
  exact Finset.prod_congr rfl (fun y _ => countFactor_fast _ _)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma fastCoreCount_value : fastCoreCount = 3497821171 := by decide +kernel

lemma coreCount_value : coreCount = 3497821171 :=
  coreCount_fast.trans fastCoreCount_value


noncomputable def voxelEquiv : (Center ⊕ Panel ⊕ Other) ≃ Voxel :=
  Equiv.ofBijective assemble assemble_bijective

def splitFunctions : ((Center ⊕ Panel ⊕ Other) → Bool) ≃
    (Center → Bool) × (Panel → Bool) × (Other → Bool) where
  toFun f := (fun c => f (.inl c), fun p => f (.inr (.inl p)), fun o => f (.inr (.inr o)))
  invFun z := Sum.elim z.1 (Sum.elim z.2.1 z.2.2)
  left_inv f := by
    funext x
    rcases x with c | p | o <;> rfl
  right_inv z := rfl

noncomputable def coords : Filling ≃ (Center → Bool) × (Panel → Bool) × (Other → Bool) :=
  ((Equiv.arrowCongr voxelEquiv (Equiv.refl Bool)).symm).trans splitFunctions

lemma coords_apply (f : Filling) :
    coords f = (fun c => f (cv c), fun p => f (pv p), fun o => f o.val) := rfl

lemma coords_cv (z : (Center → Bool) × (Panel → Bool) × (Other → Bool)) (c : Center) :
    coords.symm z (cv c) = z.1 c := by
  exact congrArg (fun u => u.1 c) (coords.apply_symm_apply z)

lemma coords_pv (z : (Center → Bool) × (Panel → Bool) × (Other → Bool)) (p : Panel) :
    coords.symm z (pv p) = z.2.1 p := by
  exact congrArg (fun u => u.2.1 p) (coords.apply_symm_apply z)

lemma fixed_coords (f : Filling) : sf f = f ↔ PanelGood (coords f).1 (coords f).2.1 := by
  exact fixed_iff f

def pack :
    {z : (Center → Bool) × (Panel → Bool) × (Other → Bool) // PanelGood z.1 z.2.1} ≃
    (Σ b : Center → Bool, {p : Panel → Bool // PanelGood b p} × (Other → Bool)) where
  toFun z := ⟨z.val.1, ⟨z.val.2.1, z.property⟩, z.val.2.2⟩
  invFun z := ⟨(z.1, z.2.1.val, z.2.2), z.2.1.property⟩
  left_inv z := rfl
  right_inv z := rfl

noncomputable def fixedPackedEquiv : {f : Filling // sf f = f} ≃
    (Σ b : Center → Bool, {p : Panel → Bool // PanelGood b p} × (Other → Bool)) :=
  (Equiv.subtypeEquiv coords fixed_coords).trans pack

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma whole_count : Nat.card (Set.range sf) = 15023027536701423616 := by
  classical
  rw [Nat.card_congr rangeFixedEquiv, Nat.card_congr fixedPackedEquiv, Nat.card_sigma]
  simp only [Nat.card_prod, card_panel_good]
  have hother : Nat.card (Other → Bool) = 2 ^ 32 := by
    simp [Nat.card_eq_fintype_card, other_card]
  rw [hother, ← Finset.sum_mul]
  change coreCount * 2 ^ 32 = _
  rw [coreCount_value]
  norm_num


end D8Voxel

lemma D8Voxel.count_bit_bounds :
    2 ^ 63 < (15023027536701423616 : ℕ) ∧
      (15023027536701423616 : ℕ) < 2 ^ 64 := by norm_num

theorem OMA.solution : type_of% @OMA.S_mo_488962.main := by
  have hs : OMA.S_mo_488962.surface = D8Voxel.sf := by
    funext f x
    apply Bool.eq_iff_iff.mpr
    simp [OMA.S_mo_488962.surface, D8Voxel.sf,
      OMA.S_mo_488962.Clear, D8Voxel.Clear]
  change Nat.card (Set.range OMA.S_mo_488962.surface) = 15023027536701423616
  rw [hs]
  exact D8Voxel.whole_count
