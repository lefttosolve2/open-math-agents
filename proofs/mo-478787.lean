import OMAStatements.S_mo_478787
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.ModelTheory.Semantics

/-!
# Consistency of all sets being Dedekind-finite in ZF with weak infinity and unbounded cardinality

We construct a nonempty first-order `{∈}`-structure satisfying the modified `ZF` theory of
MathOverflow 478787 together with the axiom that every set is Dedekind-finite, as a symmetric
permutation model over `Equiv.Perm ℕ` built above countably many disjoint descending singleton
chains `a(i, 0) ∋ a(i, 1) ∋ ⋯` (so `a(i, k) = {a(i, k + 1)}`), admitting at each finite tier
precisely the subsets with finite support and finitely many orbits under the pointwise stabilizer
of that support.
-/

open Classical FirstOrder OMA.S_mo_478787

namespace MO478787


/-! ### Permutations of `ℕ` fixing a finite support -/

def Fixes (S : Finset ℕ) (σ : Equiv.Perm ℕ) : Prop :=
  ∀ i ∈ S, σ i = i

lemma fixes_one (S : Finset ℕ) : Fixes S 1 := fun _ _ => rfl

lemma fixes_mul {S : Finset ℕ} {σ τ : Equiv.Perm ℕ} (hσ : Fixes S σ) (hτ : Fixes S τ) :
    Fixes S (σ * τ) := fun i hi => by simp [Equiv.Perm.mul_apply, hτ i hi, hσ i hi]

lemma fixes_inv {S : Finset ℕ} {σ : Equiv.Perm ℕ} (hσ : Fixes S σ) :
    Fixes S σ⁻¹ := fun i hi => σ.injective (by simp [hσ i hi])

lemma fixes_mono {S S' : Finset ℕ} (h : S ⊆ S') {σ : Equiv.Perm ℕ} (hσ : Fixes S' σ) :
    Fixes S σ := fun i hi => hσ i (h hi)

/-- Extend any partial injection on a finite set `A` respecting `S` to a permutation fixing `S`. -/
lemma exists_perm_extending (S A : Finset ℕ) (f : ℕ → ℕ)
    (hinj : Set.InjOn f (A : Set ℕ))
    (hS_in : ∀ i ∈ A, i ∈ S → f i = i)
    (hS_out : ∀ i ∈ A, i ∉ S → f i ∉ S) :
    ∃ τ : Equiv.Perm ℕ, Fixes S τ ∧ ∀ i ∈ A, τ i = f i := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1, fixes_one S, by simp⟩
  | @insert a A ha ih =>
    have hinj' : Set.InjOn f (A : Set ℕ) := hinj.mono (by simp)
    obtain ⟨τ, hτS, hτA⟩ := ih hinj'
      (fun i hi => hS_in i (Finset.mem_insert_of_mem hi))
      (fun i hi => hS_out i (Finset.mem_insert_of_mem hi))
    refine ⟨Equiv.swap (τ a) (f a) * τ, ?_, ?_⟩
    · intro s hs
      simp only [Equiv.Perm.mul_apply, hτS s hs]
      by_cases haS : a ∈ S
      · rw [hτS a haS, hS_in a (Finset.mem_insert_self a A) haS, Equiv.swap_self, Equiv.refl_apply]
      · have h1 : s ≠ τ a := fun h => haS (τ.injective ((hτS s hs).trans h) ▸ hs)
        have h2 : s ≠ f a := fun h => hS_out a (Finset.mem_insert_self a A) haS (h ▸ hs)
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiA
      · simp [Equiv.Perm.mul_apply]
      · have hne : i ≠ a := fun h => ha (h ▸ hiA)
        have h1 : τ i ≠ τ a := τ.injective.ne hne
        have h2 : τ i ≠ f a := by
          rw [hτA i hiA]
          exact fun h => hne (hinj (Finset.mem_insert_of_mem hiA) (Finset.mem_insert_self a A) h)
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, hτA i hiA]

/-- Choose a `Finset ℕ` of given cardinality disjoint from `B`. -/
lemma exists_disjoint_finset (B : Finset ℕ) (n : ℕ) :
    ∃ C : Finset ℕ, C.card = n ∧ Disjoint C B := by
  refine ⟨(Finset.range n).map ⟨fun k => B.sup id + 1 + k, fun _ _ h => by dsimp at h; omega⟩,
    by simp, ?_⟩
  rw [Finset.disjoint_left]
  intro x hx hxB
  rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩
  have hle : B.sup id + 1 + k ≤ B.sup id := Finset.le_sup (f := id) hxB
  omega

lemma exists_fresh_injection (A B : Finset ℕ) :
    ∃ g : ℕ → ℕ, Set.InjOn g (A : Set ℕ) ∧ Disjoint (A.image g) B := by
  obtain ⟨C, hcard, hdisj⟩ := exists_disjoint_finset B A.card
  have he : Nonempty (↥A ≃ ↥C) :=
    ⟨Fintype.equivOfCardEq (by simp [hcard])⟩
  obtain ⟨e⟩ := he
  let g : ℕ → ℕ := fun i => if h : i ∈ A then (e ⟨i, h⟩).1 else 0
  refine ⟨g, ?_, ?_⟩
  · intro i hi j hj hij
    have hi' : i ∈ A := hi
    have hj' : j ∈ A := hj
    simp only [g, dif_pos hi', dif_pos hj'] at hij
    exact congrArg Subtype.val (e.injective (Subtype.ext hij))
  · refine Finset.disjoint_of_subset_left ?_ hdisj
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    simp only [g, dif_pos hi]
    exact (e ⟨i, hi⟩).2

/-- The subgroups `Fixes S₁` and `Fixes S₂` generate `Fixes (S₁ ∩ S₂)`. -/
lemma fixes_inter_action {α : Type} [MulAction (Equiv.Perm ℕ) α] {x : α} {S₁ S₂ : Finset ℕ}
    (h₁ : ∀ σ, Fixes S₁ σ → σ • x = x) (h₂ : ∀ σ, Fixes S₂ σ → σ • x = x) :
    ∀ σ, Fixes (S₁ ∩ S₂) σ → σ • x = x := by
  intro σ hσ
  let A : Finset ℕ := S₁ \ S₂
  let A₀ : Finset ℕ := A.filter (fun a => σ a ∉ A)
  let A₁ : Finset ℕ := A.filter (fun a => σ a ∈ A)
  let U : Finset ℕ := S₁ ∪ S₂ ∪ A.image σ
  obtain ⟨f, hfinj, hfdisj⟩ := exists_fresh_injection A U
  obtain ⟨g, hginj, hgdisj⟩ := exists_fresh_injection A₁ (U ∪ A.image f)
  have hf_not : ∀ a ∈ A, f a ∉ U := fun a ha h =>
    Finset.disjoint_left.mp hfdisj (Finset.mem_image_of_mem f ha) h
  have hg_not : ∀ a ∈ A₁, g a ∉ U ∪ A.image f := fun a ha h =>
    Finset.disjoint_left.mp hgdisj (Finset.mem_image_of_mem g ha) h
  -- Step 1: ρ₁ ∈ Fixes S₂ maps a ↦ f a for a ∈ A.
  obtain ⟨ρ₁, hρ₁S, hρ₁A⟩ := exists_perm_extending S₂ A f hfinj
    (fun a ha haS => ((Finset.mem_sdiff.mp ha).2 haS).elim)
    (fun a ha _ h => hf_not a ha (by simp [U, h]))
  -- Step 2: ρ₂ ∈ Fixes S₁ maps f a ↦ σ a for a ∈ A₀, and f a ↦ g a for a ∈ A₁.
  let F := A.image f
  have hρ₂_def : ∀ c ∈ F, ∃ a ∈ A, f a = c := fun c hc => by
    rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  let h2 : ℕ → ℕ := fun c =>
    if hc : c ∈ F then
      let a := (hρ₂_def c hc).choose
      if σ a ∈ A then g a else σ a
    else c
  have hh2_val : ∀ a ∈ A, h2 (f a) = if σ a ∈ A then g a else σ a := by
    intro a ha
    have hc : f a ∈ F := Finset.mem_image_of_mem f ha
    simp only [h2, dif_pos hc]
    have ha' := (hρ₂_def (f a) hc).choose_spec
    have heq : (hρ₂_def (f a) hc).choose = a := hfinj ha'.1 ha ha'.2
    rw [heq]
  have hσA₀_not_S₁ : ∀ a ∈ A, σ a ∉ A → σ a ∉ S₁ := by
    intro a ha hnotA hS₁
    by_cases hS₂ : σ a ∈ S₂
    · have hs : σ (σ a) = σ a := hσ (σ a) (Finset.mem_inter.mpr ⟨hS₁, hS₂⟩)
      have heq : σ a = a := σ.injective hs
      exact (Finset.mem_sdiff.mp ha).2 (heq ▸ hS₂)
    · exact hnotA (Finset.mem_sdiff.mpr ⟨hS₁, hS₂⟩)
  have hh2_inj : Set.InjOn h2 (F : Set ℕ) := by
    intro c₁ hc₁ c₂ hc₂ heq
    rcases Finset.mem_image.mp hc₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨a₂, ha₂, rfl⟩
    rw [hh2_val a₁ ha₁, hh2_val a₂ ha₂] at heq
    by_cases h1 : σ a₁ ∈ A <;> by_cases h2' : σ a₂ ∈ A <;> simp only [h1, h2', ite_true, ite_false] at heq
    · have ha₁' : a₁ ∈ A₁ := Finset.mem_filter.mpr ⟨ha₁, h1⟩
      have ha₂' : a₂ ∈ A₁ := Finset.mem_filter.mpr ⟨ha₂, h2'⟩
      rw [hginj ha₁' ha₂' heq]
    · exfalso
      exact hg_not a₁ (Finset.mem_filter.mpr ⟨ha₁, h1⟩)
        (Finset.mem_union_left _ (by rw [heq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ ha₂)))
    · exfalso
      exact hg_not a₂ (Finset.mem_filter.mpr ⟨ha₂, h2'⟩)
        (Finset.mem_union_left _ (by rw [← heq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ ha₁)))
    · rw [σ.injective heq]
  obtain ⟨ρ₂, hρ₂S, hρ₂F⟩ := exists_perm_extending S₁ F h2 hh2_inj
    (fun c hc hcS => by
      rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
      exact (hf_not a ha (by simp [U, hcS])).elim)
    (fun c hc _ hS₁ => by
      rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
      rw [hh2_val a ha] at hS₁
      by_cases hA : σ a ∈ A
      · simp only [hA, ite_true] at hS₁
        exact hg_not a (Finset.mem_filter.mpr ⟨ha, hA⟩) (by simp [U, hS₁])
      · simp only [hA, ite_false] at hS₁
        exact hσA₀_not_S₁ a ha hA hS₁)
  -- Step 3: ρ₃ ∈ Fixes (S₂ ∪ A₀.image σ) maps g a ↦ σ a for a ∈ A₁.
  let G₁ := A₁.image g
  let S₃ := S₂ ∪ A₀.image σ
  have hρ₃_def : ∀ d ∈ G₁, ∃ a ∈ A₁, g a = d := fun d hd => by
    rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  let h3 : ℕ → ℕ := fun d => if hd : d ∈ G₁ then σ (hρ₃_def d hd).choose else d
  have hh3_val : ∀ a ∈ A₁, h3 (g a) = σ a := by
    intro a ha
    have hd : g a ∈ G₁ := Finset.mem_image_of_mem g ha
    simp only [h3, dif_pos hd]
    have ha' := (hρ₃_def (g a) hd).choose_spec
    rw [hginj ha'.1 ha ha'.2]
  have hh3_inj : Set.InjOn h3 (G₁ : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    rcases Finset.mem_image.mp hd₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hd₂ with ⟨a₂, ha₂, rfl⟩
    rw [hh3_val a₁ ha₁, hh3_val a₂ ha₂] at heq
    rw [σ.injective heq]
  obtain ⟨ρ₃, hρ₃S, hρ₃G⟩ := exists_perm_extending S₃ G₁ h3 hh3_inj
    (fun d hd hdS => by
      rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
      exfalso
      rcases Finset.mem_union.mp hdS with hS₂ | hA₀
      · exact hg_not a ha (by simp [U, hS₂])
      · rcases Finset.mem_image.mp hA₀ with ⟨b, hb, hgb⟩
        exact hg_not a ha (Finset.mem_union_left _
          (Finset.mem_union_right _ (hgb ▸ Finset.mem_image_of_mem σ (Finset.mem_filter.mp hb).1))))
    (fun d hd _ hdS => by
      rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
      rw [hh3_val a ha] at hdS
      have hσA : σ a ∈ A := (Finset.mem_filter.mp ha).2
      rcases Finset.mem_union.mp hdS with hS₂ | hA₀
      · exact (Finset.mem_sdiff.mp hσA).2 hS₂
      · rcases Finset.mem_image.mp hA₀ with ⟨b, hb, hgb⟩
        exact (Finset.mem_filter.mp hb).2 (hgb ▸ hσA))
  let π : Equiv.Perm ℕ := ρ₃ * (ρ₂ * ρ₁)
  have hπ_eq : ∀ i ∈ S₁, π i = σ i := by
    intro i hi
    by_cases hiS₂ : i ∈ S₂
    · have hiS : i ∈ S₁ ∩ S₂ := Finset.mem_inter.mpr ⟨hi, hiS₂⟩
      simp [π, Equiv.Perm.mul_apply, hρ₁S i hiS₂, hρ₂S i hi,
        hρ₃S i (Finset.mem_union_left _ hiS₂), hσ i hiS]
    · have hiA : i ∈ A := Finset.mem_sdiff.mpr ⟨hi, hiS₂⟩
      have h1 : ρ₁ i = f i := hρ₁A i hiA
      have h2' : ρ₂ (f i) = if σ i ∈ A then g i else σ i := by
        rw [hρ₂F (f i) (Finset.mem_image_of_mem f hiA), hh2_val i hiA]
      simp only [π, Equiv.Perm.mul_apply, h1, h2']
      by_cases hA : σ i ∈ A
      · have hiA₁ : i ∈ A₁ := Finset.mem_filter.mpr ⟨hiA, hA⟩
        simp only [hA, ite_true]
        rw [hρ₃G (g i) (Finset.mem_image_of_mem g hiA₁), hh3_val i hiA₁]
      · have hiA₀ : i ∈ A₀ := Finset.mem_filter.mpr ⟨hiA, hA⟩
        simp only [hA, ite_false]
        exact hρ₃S (σ i) (Finset.mem_union_right _ (Finset.mem_image_of_mem σ hiA₀))
  have hinv : Fixes S₁ (π⁻¹ * σ) := fun i hi =>
    π.injective (by simp [Equiv.Perm.mul_apply, hπ_eq i hi])
  have hπx : π • x = x := by
    simp only [π, mul_smul]
    rw [h₂ ρ₁ hρ₁S, h₁ ρ₂ hρ₂S, h₂ ρ₃ (fixes_mono Finset.subset_union_left hρ₃S)]
  calc
    σ • x = (π * (π⁻¹ * σ)) • x := by simp
    _ = π • ((π⁻¹ * σ) • x) := mul_smul _ _ _
    _ = π • x := by rw [h₁ _ hinv]
    _ = x := hπx

/-! ### Construction of the permutation model `M` -/

def Cum : ℕ → Type
  | 0 => ℕ × ℕ
  | r + 1 => Cum r ⊕ Set (Cum r)

abbrev Pre : ℕ → Type
  | 0 => ℕ × ℕ
  | r + 1 => Set (Cum r)

abbrev Raw : Type := Σ r : ℕ, Pre r

lemma smul_cancel {α : Type} [MulAction (Equiv.Perm ℕ) α] (σ : Equiv.Perm ℕ) :
    Function.Injective (fun x : α => σ • x) :=
  fun x y h => by simpa using congrArg (fun z : α => σ⁻¹ • z) h

def actCum (σ : Equiv.Perm ℕ) : ∀ {r : ℕ}, Cum r → Cum r
  | 0, (i, k) => (σ i, k)
  | _ + 1, .inl c => .inl (actCum σ c)
  | _ + 1, .inr s => .inr (actCum σ '' s)

lemma actCum_one : ∀ {r : ℕ} (c : Cum r), actCum 1 c = c
  | 0, (_, _) => rfl
  | _ + 1, .inl c => congrArg Sum.inl (actCum_one c)
  | _ + 1, .inr s => congrArg Sum.inr (by ext d; simp [actCum_one])

lemma actCum_mul (σ τ : Equiv.Perm ℕ) :
    ∀ {r : ℕ} (c : Cum r), actCum (σ * τ) c = actCum σ (actCum τ c)
  | 0, (_, _) => rfl
  | _ + 1, .inl c => congrArg Sum.inl (actCum_mul σ τ c)
  | _ + 1, .inr s => congrArg Sum.inr (by ext d; simp [Set.mem_image, actCum_mul])

def actPre (σ : Equiv.Perm ℕ) : ∀ {r : ℕ}, Pre r → Pre r
  | 0, (i, k) => (σ i, k)
  | _ + 1, s => actCum σ '' s

lemma actPre_one : ∀ {r : ℕ} (x : Pre r), actPre 1 x = x
  | 0, (_, _) => rfl
  | _ + 1, s => by ext c; simp [actPre, actCum_one]

lemma actPre_mul (σ τ : Equiv.Perm ℕ) :
    ∀ {r : ℕ} (x : Pre r), actPre (σ * τ) x = actPre σ (actPre τ x)
  | 0, (_, _) => rfl
  | _ + 1, s => by ext c; simp [actPre, Set.mem_image, actCum_mul]

instance : MulAction (Equiv.Perm ℕ) Raw where
  smul σ x := ⟨x.1, actPre σ x.2⟩
  one_smul x := Sigma.ext rfl (heq_of_eq (actPre_one x.2))
  mul_smul σ τ x := Sigma.ext rfl (heq_of_eq (actPre_mul σ τ x.2))

def toRaw : ∀ {r : ℕ}, Cum r → Raw
  | 0, p => ⟨0, p⟩
  | _ + 1, .inl c => toRaw c
  | r + 1, .inr s => ⟨r + 1, s⟩

lemma toRaw_tier : ∀ {r : ℕ} (c : Cum r), (toRaw c).1 ≤ r
  | 0, _ => le_rfl
  | _ + 1, .inl c => Nat.le_succ_of_le (toRaw_tier c)
  | _ + 1, .inr _ => le_rfl

lemma toRaw_injective : ∀ {r : ℕ}, Function.Injective (toRaw (r := r))
  | 0, _, _, h => eq_of_heq (Sigma.mk.inj h).2
  | _ + 1, .inl c₁, .inl c₂, h => congrArg Sum.inl (toRaw_injective h)
  | r + 1, .inl c, .inr s, h => by
    have h1 : (toRaw c).1 = r + 1 := congrArg Sigma.fst h
    have h2 := toRaw_tier c; omega
  | r + 1, .inr s, .inl c, h => by
    have h1 : r + 1 = (toRaw c).1 := congrArg Sigma.fst h
    have h2 := toRaw_tier c; omega
  | _ + 1, .inr _, .inr _, h => congrArg Sum.inr (eq_of_heq (Sigma.mk.inj h).2)

lemma toRaw_surj : ∀ {r : ℕ} (w : Raw), w.1 ≤ r → ∃ c : Cum r, toRaw c = w
  | 0, ⟨0, p⟩, _ => ⟨p, rfl⟩
  | 0, ⟨n + 1, _⟩, h => absurd (show n + 1 ≤ 0 from h) (by omega)
  | r + 1, w, h => by
    rcases Nat.of_le_succ h with hle | heq
    · obtain ⟨c, rfl⟩ := toRaw_surj w hle
      exact ⟨.inl c, rfl⟩
    · rcases w with ⟨rw, sw⟩
      dsimp at heq; subst heq
      exact ⟨.inr sw, rfl⟩

lemma toRaw_actCum (σ : Equiv.Perm ℕ) : ∀ {r : ℕ} (c : Cum r), toRaw (actCum σ c) = σ • toRaw c
  | 0, (_, _) => rfl
  | _ + 1, .inl c => toRaw_actCum σ c
  | _ + 1, .inr _ => rfl

def rawMem (y : Raw) : Raw → Prop
  | ⟨0, (i, k)⟩ => y = ⟨0, (i, k + 1)⟩
  | ⟨_ + 1, s⟩ => ∃ c ∈ s, toRaw c = y

lemma rawMem_smul (σ : Equiv.Perm ℕ) (y x : Raw) : rawMem (σ • y) (σ • x) ↔ rawMem y x := by
  rcases x with ⟨_ | r, x⟩
  · rcases x with ⟨i, k⟩
    exact (smul_cancel (α := Raw) σ).eq_iff (a := y) (b := ⟨0, (i, k + 1)⟩)
  · constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, heq⟩
      rw [toRaw_actCum] at heq
      exact ⟨c, hc, smul_cancel σ heq⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨actCum σ c, ⟨c, hc, rfl⟩, toRaw_actCum σ c⟩

def rawExt (x : Raw) : Set Raw := {y | rawMem y x}

def IsAtomSuccSet (B : Set Raw) : Prop :=
  ∃ i k : ℕ, B = {⟨0, (i, k + 1)⟩}

def FinOrbRaw (B : Set Raw) : Prop :=
  ∃ (S : Finset ℕ) (F : Finset Raw),
    (∀ σ : Equiv.Perm ℕ, Fixes S σ → ∀ y : Raw, y ∈ B ↔ σ • y ∈ B) ∧
    (∀ y ∈ B, ∃ σ : Equiv.Perm ℕ, Fixes S σ ∧ σ • y ∈ (F : Set Raw))

lemma isAtomSuccSet_smul (σ : Equiv.Perm ℕ) (B : Set Raw) :
    IsAtomSuccSet ((σ • ·) '' B) ↔ IsAtomSuccSet B := by
  have hsub : ∀ (τ : Equiv.Perm ℕ) (C : Set Raw),
      IsAtomSuccSet C → IsAtomSuccSet ((τ • ·) '' C) := by
    rintro τ _ ⟨i, k, rfl⟩
    exact ⟨τ i, k, Set.image_singleton⟩
  refine ⟨fun h => ?_, hsub σ B⟩
  have h' := hsub σ⁻¹ _ h
  rwa [Set.image_image, show (fun x : Raw => σ⁻¹ • σ • x) = id from funext (inv_smul_smul σ),
    Set.image_id] at h'

lemma finOrbRaw_smul (σ : Equiv.Perm ℕ) {B : Set Raw} (hB : FinOrbRaw B) :
    FinOrbRaw ((σ • ·) '' B) := by
  rcases hB with ⟨S, F, hinv, horb⟩
  refine ⟨S.image σ, F.image (σ • ·), ?_, ?_⟩
  · intro τ hτ y
    have hτ' : Fixes S (σ⁻¹ * τ * σ) := fun i hi =>
      σ.injective (by simp [Equiv.Perm.mul_apply, hτ (σ i) (Finset.mem_image_of_mem σ hi)])
    have h1 : σ⁻¹ • τ • y = (σ⁻¹ * τ * σ) • (σ⁻¹ • y) := by simp [mul_smul]
    simp only [show ∀ z : Raw, z ∈ (σ • ·) '' B ↔ σ⁻¹ • z ∈ B from fun z =>
      ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hz => ⟨σ⁻¹ • z, hz, by simp⟩⟩]
    rw [h1]
    exact hinv _ hτ' (σ⁻¹ • y)
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨ρ, hρ, hρw⟩ := horb w hw
    refine ⟨σ * ρ * σ⁻¹, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      simp [Equiv.Perm.mul_apply, hρ i hi]
    · have : (σ * ρ * σ⁻¹) • σ • w = σ • ρ • w := by simp [mul_smul]
      rw [this]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem (σ • ·) hρw)

def GoodSet {r : ℕ} (P : Cum r → Prop) (s : Set (Cum r)) : Prop :=
  (∀ c ∈ s, P c) ∧
  FinOrbRaw (rawExt ⟨r + 1, s⟩) ∧
  ¬ IsAtomSuccSet (rawExt ⟨r + 1, s⟩) ∧
  (∀ r' : ℕ, r' < r → ∃ c ∈ s, r' < (toRaw c).1)

def GoodCum : ∀ {r : ℕ}, Cum r → Prop
  | 0, _ => True
  | _ + 1, .inl c => GoodCum c
  | _ + 1, .inr s => GoodSet GoodCum s

abbrev GoodAt : ∀ (r : ℕ), Pre r → Prop
  | 0, _ => True
  | _ + 1, s => GoodSet GoodCum s

lemma goodCum_iff : ∀ {r : ℕ} (c : Cum r), GoodCum c ↔ GoodAt (toRaw c).1 (toRaw c).2
  | 0, _ => Iff.rfl
  | _ + 1, .inl c => goodCum_iff c
  | _ + 1, .inr _ => Iff.rfl

lemma rawExt_smul (σ : Equiv.Perm ℕ) (x : Raw) : rawExt (σ • x) = (σ • ·) '' rawExt x := by
  ext y
  constructor
  · intro hy
    refine ⟨σ⁻¹ • y, ?_, by simp⟩
    change rawMem (σ⁻¹ • y) x
    rw [← rawMem_smul σ, smul_inv_smul]
    exact hy
  · rintro ⟨z, hz, rfl⟩
    exact (rawMem_smul σ z x).mpr hz

lemma goodSet_smul {r : ℕ} {P : Cum r → Prop} (σ : Equiv.Perm ℕ)
    (hP : ∀ c : Cum r, P c → P (actCum σ c)) {s : Set (Cum r)} (hs : GoodSet P s) :
    GoodSet P (actCum σ '' s) := by
  rcases hs with ⟨hgood, horb, hnotA, hmin⟩
  have hext : rawExt ⟨r + 1, actCum σ '' s⟩ = (σ • ·) '' rawExt ⟨r + 1, s⟩ :=
    rawExt_smul σ ⟨r + 1, s⟩
  refine ⟨?_, hext ▸ finOrbRaw_smul σ horb, hext ▸ mt (isAtomSuccSet_smul σ _).mp hnotA, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact hP c (hgood c hc)
  · intro r' hr'
    obtain ⟨c, hc, hrc⟩ := hmin r' hr'
    refine ⟨actCum σ c, ⟨c, hc, rfl⟩, ?_⟩
    rw [toRaw_actCum]; exact hrc

lemma goodCum_smul (σ : Equiv.Perm ℕ) : ∀ {r : ℕ} (c : Cum r), GoodCum c → GoodCum (actCum σ c)
  | 0, _, _ => trivial
  | _ + 1, .inl c, h => goodCum_smul σ c h
  | _ + 1, .inr _, h => goodSet_smul σ (goodCum_smul σ) h

lemma goodAt_smul (σ : Equiv.Perm ℕ) : ∀ {r : ℕ} (x : Pre r), GoodAt r x → GoodAt r (actPre σ x)
  | 0, _, _ => trivial
  | _ + 1, _, h => goodSet_smul σ (goodCum_smul σ) h

/-- The underlying type of the model. -/
def M : Type := {x : Raw // GoodAt x.1 x.2}

def atomM (i k : ℕ) : M := ⟨⟨0, (i, k)⟩, trivial⟩

lemma atomM_injective {i₁ k₁ i₂ k₂ : ℕ} (h : atomM i₁ k₁ = atomM i₂ k₂) :
    i₁ = i₂ ∧ k₁ = k₂ :=
  Prod.mk.inj (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)

instance : Nonempty M := ⟨atomM 0 0⟩

instance : MulAction (Equiv.Perm ℕ) M where
  smul σ x := ⟨σ • x.1, goodAt_smul σ x.1.2 x.2⟩
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ x.1)

@[simp] lemma smul_M_val (σ : Equiv.Perm ℕ) (x : M) : (σ • x).1 = σ • x.1 := rfl
@[simp] lemma smul_M_tier (σ : Equiv.Perm ℕ) (x : M) : (σ • x).1.1 = x.1.1 := rfl
@[simp] lemma smul_atomM (σ : Equiv.Perm ℕ) (i k : ℕ) : σ • atomM i k = atomM (σ i) k := rfl

instance instMStructure : membershipLanguage.Structure M where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {_} r => match r with
    | MembershipSymbol.mem => fun xs => rawMem (xs 0).1 (xs 1).1

lemma mem_iff (y x : M) : IsMem M y x ↔ rawMem y.1 x.1 := Iff.rfl

@[simp] lemma mem_smul (σ : Equiv.Perm ℕ) (y x : M) : IsMem M (σ • y) (σ • x) ↔ IsMem M y x :=
  rawMem_smul σ y.1 x.1

@[simp] lemma mem_atomM (y : M) (i k : ℕ) : IsMem M y (atomM i k) ↔ y = atomM i (k + 1) :=
  ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

lemma tier_lt_of_mem {y x : M} (hx0 : x.1.1 ≠ 0) (hy : IsMem M y x) : y.1.1 < x.1.1 := by
  rcases x with ⟨⟨_ | r, s⟩, _⟩
  · exact (hx0 rfl).elim
  · rcases hy with ⟨c, _, heq⟩
    have := toRaw_tier c
    rw [heq] at this
    exact Nat.lt_succ_of_le this

lemma goodAt_of_rawMem {w x : Raw} (hx : GoodAt x.1 x.2) (hw : rawMem w x) : GoodAt w.1 w.2 := by
  rcases x with ⟨_ | r, x⟩
  · rcases x with ⟨i, k⟩
    change w = ⟨0, (i, k + 1)⟩ at hw; subst hw; trivial
  · rcases hw with ⟨c, hc, rfl⟩
    exact (goodCum_iff c).mp (hx.1 c hc)

/-! ### Extensionality, comprehension, and minimum supports -/

lemma models_extensionality : ModelsExtensionality M := by
  intro x y hxy
  apply Subtype.ext
  have hext : rawExt x.1 = rawExt y.1 := by
    ext w
    exact ⟨fun hw => hxy ⟨w, goodAt_of_rawMem x.2 hw⟩ |>.mp hw,
      fun hw => hxy ⟨w, goodAt_of_rawMem y.2 hw⟩ |>.mpr hw⟩
  rcases x with ⟨⟨_ | r₁, x₂⟩, hx⟩ <;> rcases y with ⟨⟨_ | r₂, y₂⟩, hy⟩
  · rcases x₂ with ⟨i₁, k₁⟩; rcases y₂ with ⟨i₂, k₂⟩
    have hmem : rawMem ⟨0, (i₁, k₁ + 1)⟩ ⟨0, (i₂, k₂)⟩ := by
      have : (⟨0, (i₁, k₁ + 1)⟩ : Raw) ∈ rawExt ⟨0, (i₁, k₁)⟩ := rfl
      rwa [hext] at this
    rcases Prod.mk.inj (eq_of_heq (Sigma.mk.inj hmem).2) with ⟨rfl, hk⟩
    cases Nat.succ.inj hk; rfl
  · rcases x₂ with ⟨i, k⟩
    exact (hy.2.2.1 ⟨i, k, hext.symm⟩).elim
  · rcases y₂ with ⟨i, k⟩
    exact (hx.2.2.1 ⟨i, k, hext⟩).elim
  · have hle₁ : ¬ r₁ < r₂ := by
      intro hlt
      obtain ⟨c, hc, hrc⟩ := hy.2.2.2 r₁ hlt
      have hw : toRaw c ∈ rawExt ⟨r₂ + 1, y₂⟩ := ⟨c, hc, rfl⟩
      rw [← hext] at hw
      rcases hw with ⟨c', _, hc'⟩
      have := hc' ▸ toRaw_tier c'
      omega
    have hle₂ : ¬ r₂ < r₁ := by
      intro hlt
      obtain ⟨c, hc, hrc⟩ := hx.2.2.2 r₂ hlt
      have hw : toRaw c ∈ rawExt ⟨r₁ + 1, x₂⟩ := ⟨c, hc, rfl⟩
      rw [hext] at hw
      rcases hw with ⟨c', _, hc'⟩
      have := hc' ▸ toRaw_tier c'
      omega
    have hr : r₁ = r₂ := by omega
    subst hr
    have hs : x₂ = y₂ := by
      refine Set.ext fun c => ?_
      have h1 : c ∈ x₂ ↔ toRaw c ∈ rawExt ⟨r₁ + 1, x₂⟩ :=
        ⟨fun h => ⟨c, h, rfl⟩, fun ⟨c', hc', heq⟩ => toRaw_injective heq ▸ hc'⟩
      have h2 : c ∈ y₂ ↔ toRaw c ∈ rawExt ⟨r₁ + 1, y₂⟩ :=
        ⟨fun h => ⟨c, h, rfl⟩, fun ⟨c', hc', heq⟩ => toRaw_injective heq ▸ hc'⟩
      rw [h1, h2, hext]
    subst hs; rfl

def IsOrbWitness (A : Set M) (S : Finset ℕ) (F : Finset M) : Prop :=
  (∀ σ : Equiv.Perm ℕ, Fixes S σ → ∀ z : M, z ∈ A ↔ σ • z ∈ A) ∧
  (∀ z ∈ A, ∃ σ : Equiv.Perm ℕ, Fixes S σ ∧ σ • z ∈ (F : Set M))

/-- Comprehension principle in `M`: every bounded-tier set with a finite support and finitely many
orbits is the extension of an element of `M`. -/
lemma exists_set (A : Set M) (hR : ∃ R : ℕ, ∀ z ∈ A, z.1.1 ≤ R)
    (horb : ∃ S F, IsOrbWitness A S F) :
    ∃ u : M, ∀ z : M, IsMem M z u ↔ z ∈ A := by
  let B : Set Raw := Subtype.val '' A
  have hmemB : ∀ z : M, z.1 ∈ B ↔ z ∈ A := fun z => Subtype.val_injective.mem_set_image
  by_cases hA : IsAtomSuccSet B
  · rcases hA with ⟨i, k, hB⟩
    refine ⟨atomM i k, fun z => ?_⟩
    rw [mem_atomM, ← hmemB, hB, Set.mem_singleton_iff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · have hBR : ∃ n : ℕ, ∀ w ∈ B, w.1 ≤ n := by
      rcases hR with ⟨R, hR⟩
      exact ⟨R, by rintro _ ⟨z, hz, rfl⟩; exact hR z hz⟩
    let r : ℕ := Nat.find hBR
    let s : Set (Cum r) := {c | toRaw c ∈ B}
    have hext : rawExt ⟨r + 1, s⟩ = B := by
      ext w
      refine ⟨fun ⟨c, hc, heq⟩ => heq ▸ hc, fun hw => ?_⟩
      obtain ⟨c, rfl⟩ := toRaw_surj w (Nat.find_spec hBR w hw)
      exact ⟨c, hw, rfl⟩
    have hforb : FinOrbRaw B := by
      rcases horb with ⟨S, F, hinv, hF⟩
      refine ⟨S, F.image Subtype.val, ?_, ?_⟩
      · intro σ hσ w
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨@HSMul.hSMul _ M M _ σ z, (hinv σ hσ z).mp hz, rfl⟩
        · rintro ⟨z, hz, hzw⟩
          let z' : M := @HSMul.hSMul _ M M _ σ⁻¹ z
          have hzz : @HSMul.hSMul _ M M _ σ z' = z := smul_inv_smul (α := M) σ z
          have hw : z'.1 = w := by
            have h1 : σ⁻¹ • z.1 = w := by
              have := congrArg (σ⁻¹ • ·) hzw; simpa using this
            exact h1
          exact ⟨z', (hinv σ hσ z').mpr (hzz.symm ▸ hz), hw⟩
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨σ, hσ, hσz⟩ := hF z hz
        exact ⟨σ, hσ, Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hσz)⟩
    have hgood : GoodAt (r + 1) s := by
      refine ⟨?_, hext ▸ hforb, hext ▸ hA, ?_⟩
      · rintro c ⟨z, _, hz⟩
        rw [goodCum_iff, ← hz]
        exact z.2
      · intro r' hr'
        have hnot := Nat.find_min hBR hr'
        push Not at hnot
        rcases hnot with ⟨w, hw, hrw⟩
        obtain ⟨c, rfl⟩ := toRaw_surj w (Nat.find_spec hBR w hw)
        exact ⟨c, hw, hrw⟩
    refine ⟨⟨⟨r + 1, s⟩, hgood⟩, fun z => ?_⟩
    show z.1 ∈ rawExt ⟨r + 1, s⟩ ↔ z ∈ A
    rw [hext, hmemB]

def extM (x : M) : Set M := {z | IsMem M z x}

lemma extM_props (x : M) :
    (∃ R : ℕ, ∀ z ∈ extM x, z.1.1 ≤ R) ∧ (∃ S F, IsOrbWitness (extM x) S F) := by
  rcases x with ⟨⟨_ | r, x₂⟩, hx⟩
  · rcases x₂ with ⟨i, k⟩
    refine ⟨⟨0, fun z hz => by
      have : z = atomM i (k + 1) := (mem_atomM z i k).mp hz
      subst this; exact le_rfl⟩, ⟨{i}, {atomM i (k + 1)}, ?_, ?_⟩⟩
    · intro σ hσ z
      have hi : σ i = i := hσ i (Finset.mem_singleton_self i)
      show IsMem M z (atomM i k) ↔ IsMem M (σ • z) (atomM i k)
      rw [← mem_smul σ z (atomM i k), smul_atomM, hi]
    · intro z hz
      have : z = atomM i (k + 1) := (mem_atomM z i k).mp hz
      subst this
      exact ⟨1, fixes_one _, by simp⟩
  · refine ⟨⟨r, fun z ⟨c, _, hc⟩ => hc ▸ toRaw_tier c⟩, ?_⟩
    rcases hx.2.1 with ⟨S, F, hinv, horb⟩
    let F' : Finset M := (F.subtype (fun w => GoodAt w.1 w.2)).map
      ⟨fun w => ⟨w.1, w.2⟩, fun _ _ h => Subtype.ext (congrArg Subtype.val h)⟩
    refine ⟨S, F', ?_, ?_⟩
    · intro σ hσ z
      exact hinv σ hσ z.1
    · intro z hz
      obtain ⟨σ, hσ, hσz⟩ := horb z.1 hz
      refine ⟨σ, hσ, ?_⟩
      simp only [F', Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_subtype]
      exact ⟨⟨(σ • z).1, (σ • z).2⟩, hσz, rfl⟩

def Supports (S : Finset ℕ) (x : M) : Prop :=
  ∀ σ : Equiv.Perm ℕ, Fixes S σ → σ • x = x

lemma exists_support (x : M) : ∃ S : Finset ℕ, Supports S x := by
  obtain ⟨_, S, _, hinv, _⟩ := extM_props x
  refine ⟨S, fun σ hσ => models_extensionality _ _ fun z => ?_⟩
  have h1 : IsMem M z (σ • x) ↔ IsMem M (σ⁻¹ • z) x := by
    rw [← mem_smul σ (σ⁻¹ • z) x, smul_inv_smul]
  rw [h1]
  exact (hinv σ⁻¹ (fixes_inv hσ) z).symm

lemma exists_support_card (x : M) : ∃ n : ℕ, ∃ S : Finset ℕ, S.card = n ∧ Supports S x := by
  obtain ⟨S, hS⟩ := exists_support x
  exact ⟨S.card, S, rfl, hS⟩

noncomputable def minSupp (x : M) : Finset ℕ :=
  (Nat.find_spec (exists_support_card x)).choose

lemma supports_minSupp (x : M) : Supports (minSupp x) x :=
  (Nat.find_spec (exists_support_card x)).choose_spec.2

lemma minSupp_subset {x : M} {S : Finset ℕ} (hS : Supports S x) : minSupp x ⊆ S := by
  by_contra hnot
  have hcard : (minSupp x ∩ S).card < (minSupp x).card :=
    Finset.card_lt_card ⟨Finset.inter_subset_left, fun h => hnot (Finset.Subset.trans h Finset.inter_subset_right)⟩
  have heq : (minSupp x).card = Nat.find (exists_support_card x) :=
    (Nat.find_spec (exists_support_card x)).choose_spec.1
  have hinter : Supports (minSupp x ∩ S) x :=
    fixes_inter_action (supports_minSupp x) hS
  exact Nat.find_min (exists_support_card x) (heq ▸ hcard) ⟨minSupp x ∩ S, rfl, hinter⟩

lemma minSupp_smul (σ : Equiv.Perm ℕ) (x : M) : minSupp (σ • x) = (minSupp x).image σ := by
  have hsub : ∀ (τ : Equiv.Perm ℕ) (y : M), minSupp (τ • y) ⊆ (minSupp y).image τ := by
    intro τ y
    apply minSupp_subset
    intro ρ hρ
    have hfix : Fixes (minSupp y) (τ⁻¹ * ρ * τ) := fun i hi =>
      τ.injective (by simp [Equiv.Perm.mul_apply, hρ (τ i) (Finset.mem_image_of_mem τ hi)])
    calc
      ρ • τ • y = τ • (τ⁻¹ * ρ * τ) • y := by simp [mul_smul]
      _ = τ • y := by rw [supports_minSupp y _ hfix]
  refine Finset.Subset.antisymm (hsub σ x) ?_
  intro j hj
  rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
  have hi' : i ∈ (minSupp (σ • x)).image (σ⁻¹ : Equiv.Perm ℕ) := by
    have := hsub σ⁻¹ (σ • x)
    rw [inv_smul_smul] at this
    exact this hi
  rcases Finset.mem_image.mp hi' with ⟨k, hk, hik⟩
  have : σ i = k := by rw [← hik]; simp
  rwa [this]

/-- Orbit refinement: enlarging a finite support splits each orbit into finitely many sub-orbits. -/
lemma single_orbit_refine (w : M) (S S' : Finset ℕ) :
    ∃ Fw : Finset M, ∀ σ : Equiv.Perm ℕ, Fixes S σ →
      ∃ τ : Equiv.Perm ℕ, Fixes S' τ ∧ τ • σ • w ∈ (Fw : Set M) := by
  let T : Finset ℕ := minSupp w
  let G_S := {σ : Equiv.Perm ℕ // Fixes S σ}
  let code : G_S → (↥T → Option ↥S') := fun σ i =>
    if h : σ.1 i.1 ∈ S' then some ⟨σ.1 i.1, h⟩ else none
  let rep : Set.range code → M := fun c => c.2.choose.1 • w
  have hfin : (Set.range rep).Finite := Set.finite_range rep
  refine ⟨hfin.toFinset, fun σ hσ => ?_⟩
  let c : Set.range code := ⟨code ⟨σ, hσ⟩, ⟨σ, hσ⟩, rfl⟩
  let σ₀ : G_S := c.2.choose
  have hcode : code σ₀ = code ⟨σ, hσ⟩ := c.2.choose_spec
  have hci : ∀ i : ↥T, code σ₀ i = code ⟨σ, hσ⟩ i := congrFun hcode
  let A : Finset ℕ := T.image σ
  let f : ℕ → ℕ := fun u => σ₀.1 (σ⁻¹ u)
  have hfinj : Set.InjOn f (A : Set ℕ) :=
    (σ₀.1.injective.comp σ⁻¹.injective).injOn
  obtain ⟨τ, hτS', hτA⟩ := exists_perm_extending S' A f hfinj
    (fun u hu huS' => by
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      have h1 := hci ⟨i, hi⟩
      simp only [code, dif_pos huS'] at h1
      split_ifs at h1 with h0
      · change σ₀.1 ((σ⁻¹ * σ) i) = σ i
        rw [inv_mul_cancel, Equiv.Perm.one_apply]
        exact congrArg Subtype.val (Option.some.inj h1))
    (fun u hu huS' h0 => by
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      have h1 := hci ⟨i, hi⟩
      have h0' : σ₀.1 i ∈ S' := by
        change σ₀.1 ((σ⁻¹ * σ) i) ∈ S' at h0
        rwa [inv_mul_cancel, Equiv.Perm.one_apply] at h0
      simp only [code, dif_neg huS', dif_pos h0'] at h1
      cases h1)
  have hfix : Fixes T (σ₀.1⁻¹ * τ * σ) := fun i hi => by
    have h1 : τ (σ i) = σ₀.1 i := by
      have := hτA (σ i) (Finset.mem_image_of_mem σ hi)
      simpa [f] using this
    exact σ₀.1.injective (by simp [Equiv.Perm.mul_apply, h1])
  have heq : τ • σ • w = σ₀.1 • w := by
    calc
      τ • σ • w = σ₀.1 • (σ₀.1⁻¹ * τ * σ) • w := by simp [mul_smul]
      _ = σ₀.1 • w := by rw [supports_minSupp w _ hfix]
  refine ⟨τ, hτS', ?_⟩
  rw [heq, Set.Finite.coe_toFinset]
  exact ⟨c, rfl⟩

lemma orb_refine {A : Set M} (horb : ∃ S F, IsOrbWitness A S F) (S₀ : Finset ℕ) :
    ∃ S' F', S₀ ⊆ S' ∧ IsOrbWitness A S' F' := by
  rcases horb with ⟨S, F, hinv, hF⟩
  let S' : Finset ℕ := S ∪ S₀
  have hSS' : S ⊆ S' := Finset.subset_union_left
  choose Fw hFw using fun w : M => single_orbit_refine w S S'
  refine ⟨S', F.biUnion Fw, Finset.subset_union_right, ?_, ?_⟩
  · intro σ hσ z
    exact hinv σ (fixes_mono hSS' hσ) z
  · intro z hz
    obtain ⟨σ, hσ, hσz⟩ := hF z hz
    obtain ⟨ρ, hρ, hρz⟩ := hFw (σ • z) σ⁻¹ (fixes_inv hσ)
    rw [inv_smul_smul] at hρz
    exact ⟨ρ, hρ, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨σ • z, hσz, hρz⟩)⟩

/-! ### Equivariance of first-order `{∈}`-formulas -/

lemma realize_term_smul (σ : Equiv.Perm ℕ) {l : ℕ}
    (t : membershipLanguage.Term (Empty ⊕ Fin l)) (xs : Fin l → M) :
    t.realize (Sum.elim Empty.elim (fun i => σ • xs i)) =
      σ • t.realize (Sum.elim Empty.elim xs) := by
  cases t with
  | var v =>
    cases v with
    | inl e => exact Empty.elim e
    | inr i => rfl
  | func f _ => exact Empty.elim f

lemma realize_smul (σ : Equiv.Perm ℕ) : ∀ {l : ℕ}
    (φ : membershipLanguage.BoundedFormula Empty l) (xs : Fin l → M),
    φ.Realize Empty.elim (fun i => σ • xs i) ↔ φ.Realize Empty.elim xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
    simp only [Language.BoundedFormula.Realize, realize_term_smul]
    exact (smul_cancel σ).eq_iff
  | _, .rel r ts, xs => by
    cases r
    simp only [Language.BoundedFormula.Realize, realize_term_smul]
    exact rawMem_smul σ _ _
  | _, .imp f₁ f₂, xs => by
    simp only [Language.BoundedFormula.Realize, realize_smul σ f₁ xs, realize_smul σ f₂ xs]
  | _, .all f, xs => by
    simp only [Language.BoundedFormula.Realize]
    have hsnoc : ∀ x : M,
        Fin.snoc (fun i => σ • xs i) (σ • x) = (fun i => σ • (Fin.snoc xs x : Fin _ → M) i) := by
      intro x; funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
    constructor
    · intro h x
      have hx := h (σ • x)
      rwa [hsnoc, realize_smul σ f] at hx
    · intro h y
      have hy := h (σ⁻¹ • y)
      rw [← realize_smul σ f, ← hsnoc, smul_inv_smul] at hy
      exact hy

lemma snoc_fix {k : ℕ} {p : Fin k → M} {σ : Equiv.Perm ℕ} (hp : ∀ i, σ • p i = p i) (x : M) :
    (fun j => σ • Fin.snoc p x j) = Fin.snoc p (σ • x) := by
  ext j; refine Fin.lastCases ?_ ?_ j <;> simp [hp]

lemma snoc2_fix {k : ℕ} {p : Fin k → M} {σ : Equiv.Perm ℕ} (hp : ∀ i, σ • p i = p i) (x y : M) :
    (fun j => σ • Fin.snoc (Fin.snoc p x) y j) = Fin.snoc (Fin.snoc p (σ • x)) (σ • y) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simp only [Fin.snoc_castSucc]
    refine Fin.lastCases ?_ ?_ i <;> simp [hp]

/-! ### Basic ZF axioms, Separation, and Replacement -/

lemma models_emptySet : ModelsEmptySet M := by
  obtain ⟨e, he⟩ := exists_set ∅ ⟨0, by simp⟩ ⟨∅, ∅, by simp [IsOrbWitness]⟩
  exact ⟨e, fun z => by simp [he]⟩

lemma models_pairing : ModelsPairing M := by
  intro a b
  let S : Finset ℕ := minSupp a ∪ minSupp b
  have ha : ∀ σ, Fixes S σ → σ • a = a := fun σ hσ =>
    supports_minSupp a σ (fixes_mono Finset.subset_union_left hσ)
  have hb : ∀ σ, Fixes S σ → σ • b = b := fun σ hσ =>
    supports_minSupp b σ (fixes_mono Finset.subset_union_right hσ)
  refine exists_set ({a, b} : Set M) ⟨max a.1.1 b.1.1, ?_⟩ ⟨S, {a, b}, ?_, ?_⟩
  · intro z hz
    rcases hz with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro σ hσ z
    constructor
    · rintro (rfl | rfl)
      · rw [ha σ hσ]; exact Or.inl rfl
      · rw [hb σ hσ]; exact Or.inr rfl
    · intro h
      rcases h with h | h
      · left; exact smul_cancel σ (h.trans (ha σ hσ).symm)
      · right; exact smul_cancel σ (h.trans (hb σ hσ).symm)
  · intro z hz
    exact ⟨1, fixes_one S, by simpa using hz⟩

noncomputable def upair (a b : M) : M := (models_pairing a b).choose

@[simp] lemma mem_upair (z a b : M) : IsMem M z (upair a b) ↔ z = a ∨ z = b :=
  (models_pairing a b).choose_spec z

lemma smul_upair (σ : Equiv.Perm ℕ) (a b : M) : σ • upair a b = upair (σ • a) (σ • b) := by
  apply models_extensionality
  intro z
  have h : IsMem M z (σ • upair a b) ↔ IsMem M (σ⁻¹ • z) (upair a b) := by
    rw [← mem_smul σ (σ⁻¹ • z), smul_inv_smul]
  rw [h, mem_upair, mem_upair]
  constructor
  · rintro (h1 | h1)
    · left; rw [← h1, smul_inv_smul]
    · right; rw [← h1, smul_inv_smul]
  · rintro (rfl | rfl)
    · left; simp
    · right; simp

lemma upair_tier (a b : M) : (upair a b).1.1 ≤ max a.1.1 b.1.1 + 1 := by
  rcases h : upair a b with ⟨⟨_ | r, s⟩, hgood⟩
  · exact Nat.zero_le _
  · change r + 1 ≤ max a.1.1 b.1.1 + 1
    by_cases hr : r ≤ max a.1.1 b.1.1
    · omega
    · have hlt : max a.1.1 b.1.1 < r := by omega
      obtain ⟨c, hc, hrc⟩ := hgood.2.2.2 _ hlt
      have hcw : GoodAt (toRaw c).1 (toRaw c).2 := (goodCum_iff c).mp (hgood.1 c hc)
      have hmem : IsMem M ⟨toRaw c, hcw⟩ (upair a b) := by
        change rawMem (toRaw c) (upair a b).1
        rw [h]; exact ⟨c, hc, rfl⟩
      rcases (mem_upair _ a b).mp hmem with heq | heq
      · have : (toRaw c).1 = a.1.1 := congrArg (fun u : M => u.1.1) heq
        have := le_max_left a.1.1 b.1.1; omega
      · have : (toRaw c).1 = b.1.1 := congrArg (fun u : M => u.1.1) heq
        have := le_max_right a.1.1 b.1.1; omega

noncomputable def kpair (a b : M) : M := upair (upair a a) (upair a b)

lemma isOrderedPair_kpair (a b : M) : IsOrderedPair M (kpair a b) a b :=
  ⟨upair a a, upair a b, fun z => mem_upair z a a, fun z => mem_upair z a b,
    fun z => mem_upair z _ _⟩

lemma isOrderedPair_iff (q a b : M) : IsOrderedPair M q a b ↔ q = kpair a b := by
  refine ⟨?_, fun h => h ▸ isOrderedPair_kpair a b⟩
  rintro ⟨s, p, hs, hp, hq⟩
  have hs' : s = upair a a := models_extensionality _ _ fun z => (hs z).trans (mem_upair z a a).symm
  have hp' : p = upair a b := models_extensionality _ _ fun z => (hp z).trans (mem_upair z a b).symm
  subst hs'; subst hp'
  exact models_extensionality _ _ fun z => (hq z).trans (mem_upair z _ _).symm

lemma kpair_injective {a₁ b₁ a₂ b₂ : M} (h : kpair a₁ b₁ = kpair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hpair : ∀ u v : M, IsMem M u (kpair a₂ b₂) → u = upair a₂ a₂ ∨ u = upair a₂ b₂ :=
    fun u _ hu => (mem_upair u _ _).mp hu
  have h1 : upair a₁ a₁ = upair a₂ a₂ ∨ upair a₁ a₁ = upair a₂ b₂ := by
    have : IsMem M (upair a₁ a₁) (kpair a₂ b₂) := h ▸ (mem_upair _ _ _).mpr (Or.inl rfl)
    exact (mem_upair _ _ _).mp this
  have ha : a₁ = a₂ := by
    rcases h1 with h1 | h1
    · have : IsMem M a₁ (upair a₂ a₂) := h1 ▸ (mem_upair _ _ _).mpr (Or.inl rfl)
      rcases (mem_upair _ _ _).mp this with rfl | rfl <;> rfl
    · have : IsMem M a₂ (upair a₁ a₁) := h1.symm ▸ (mem_upair _ _ _).mpr (Or.inl rfl)
      rcases (mem_upair _ _ _).mp this with rfl | rfl <;> rfl
  subst ha
  by_cases hab : b₁ = a₁
  · rw [hab] at h ⊢
    have h2 : upair a₁ b₂ = upair a₁ a₁ := by
      have : IsMem M (upair a₁ b₂) (kpair a₁ a₁) := h.symm ▸ (mem_upair _ _ _).mpr (Or.inr rfl)
      rcases (mem_upair _ _ _).mp this with h' | h' <;> exact h'
    have : IsMem M b₂ (upair a₁ a₁) := h2 ▸ (mem_upair _ _ _).mpr (Or.inr rfl)
    rcases (mem_upair _ _ _).mp this with h' | h' <;> exact ⟨rfl, h'.symm⟩
  · have h2 : upair a₁ b₁ = upair a₁ a₁ ∨ upair a₁ b₁ = upair a₁ b₂ := by
      have : IsMem M (upair a₁ b₁) (kpair a₁ b₂) := h ▸ (mem_upair _ _ _).mpr (Or.inr rfl)
      exact (mem_upair _ _ _).mp this
    rcases h2 with h2 | h2
    · have : IsMem M b₁ (upair a₁ a₁) := h2 ▸ (mem_upair _ _ _).mpr (Or.inr rfl)
      rcases (mem_upair _ _ _).mp this with h' | h' <;> exact (hab h').elim
    · have : IsMem M b₁ (upair a₁ b₂) := h2 ▸ (mem_upair _ _ _).mpr (Or.inr rfl)
      rcases (mem_upair _ _ _).mp this with h' | rfl
      · exact (hab h').elim
      · exact ⟨rfl, rfl⟩

lemma smul_kpair (σ : Equiv.Perm ℕ) (a b : M) : σ • kpair a b = kpair (σ • a) (σ • b) := by
  simp [kpair, smul_upair]

lemma kpair_tier (a b : M) : (kpair a b).1.1 ≤ max a.1.1 b.1.1 + 2 := by
  have h1 := upair_tier a a
  have h2 := upair_tier a b
  have h3 := upair_tier (upair a a) (upair a b)
  simp only [kpair]
  omega

lemma models_union : ModelsUnion M := by
  intro a
  obtain ⟨_, S, F, hinv, hF⟩ := extM_props a
  choose Rb hRb using fun b : M => (extM_props b).1
  choose Sb Fb hSb hFb using fun b : M => orb_refine (extM_props b).2 S
  let U : Set M := {z | ∃ b, IsMem M b a ∧ IsMem M z b}
  refine exists_set U ⟨F.sup Rb, ?_⟩ ⟨S, F.biUnion Fb, ?_, ?_⟩
  · rintro z ⟨b, hba, hzb⟩
    obtain ⟨σ, hσ, hσb⟩ := hF b hba
    have h1 : (σ • z).1.1 ≤ Rb (σ • b) := hRb (σ • b) (σ • z) ((mem_smul σ z b).mpr hzb)
    exact le_trans h1 (Finset.le_sup hσb)
  · intro σ hσ z
    constructor
    · rintro ⟨b, hba, hzb⟩
      exact ⟨σ • b, (hinv σ hσ b).mp hba, (mem_smul σ z b).mpr hzb⟩
    · rintro ⟨b, hba, hzb⟩
      exact ⟨σ⁻¹ • b, (hinv σ⁻¹ (fixes_inv hσ) b).mp hba, by
        simpa using (mem_smul σ⁻¹ (σ • z) b).mpr hzb⟩
  · rintro z ⟨b, hba, hzb⟩
    obtain ⟨σ, hσ, hσb⟩ := hF b hba
    have hzb' : σ • z ∈ extM (σ • b) := (mem_smul σ z b).mpr hzb
    obtain ⟨τ, hτ, hτz⟩ := (hFb (σ • b)).2 (σ • z) hzb'
    refine ⟨τ * σ, fixes_mul (fixes_mono (hSb (σ • b)) hτ) hσ, ?_⟩
    rw [mul_smul]
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨σ • b, hσb, hτz⟩)

def atomIdx (x : M) : ℕ :=
  match x.1 with
  | ⟨0, (_, k)⟩ => k
  | ⟨_ + 1, _⟩ => 0

@[simp] lemma atomIdx_atomM (i k : ℕ) : atomIdx (atomM i k) = k := rfl

lemma atom_of_tier_zero {x : M} (h : x.1.1 = 0) : ∃ i k : ℕ, x = atomM i k := by
  rcases x with ⟨⟨_ | r, x₂⟩, _⟩
  · rcases x₂ with ⟨i, k⟩; exact ⟨i, k, rfl⟩
  · simp at h

lemma models_regularity : ModelsRegularity M := by
  intro a ⟨y₀, hy₀⟩
  by_cases hat : ∃ y, IsMem M y a ∧ y.1.1 = 0
  · obtain ⟨_, S, F, _, hF⟩ := extM_props a
    let K : Finset ℕ := F.image atomIdx
    have hmemK : ∀ i k, IsMem M (atomM i k) a → k ∈ K := by
      intro i k hik
      obtain ⟨σ, _, hσ⟩ := hF (atomM i k) hik
      rw [smul_atomM] at hσ
      exact Finset.mem_image.mpr ⟨atomM (σ i) k, hσ, rfl⟩
    rcases hat with ⟨y₁, hy₁, ht₁⟩
    rcases atom_of_tier_zero ht₁ with ⟨i₁, k₁, rfl⟩
    let S_k : Finset ℕ := K.filter (fun k => ∃ i, IsMem M (atomM i k) a)
    have hne : S_k.Nonempty := ⟨k₁, Finset.mem_filter.mpr ⟨hmemK i₁ k₁ hy₁, i₁, hy₁⟩⟩
    let km : ℕ := S_k.max' hne
    have hkm : km ∈ S_k := Finset.max'_mem S_k hne
    obtain ⟨im, him⟩ := (Finset.mem_filter.mp hkm).2
    refine ⟨atomM im km, him, fun z ⟨hz1, hz2⟩ => ?_⟩
    rw [mem_atomM] at hz1; subst hz1
    have hle : km + 1 ≤ km := Finset.le_max' S_k (km + 1)
      (Finset.mem_filter.mpr ⟨hmemK im (km + 1) hz2, im, hz2⟩)
    omega
  · have hex : ∃ n : ℕ, ∃ y, IsMem M y a ∧ y.1.1 = n := ⟨y₀.1.1, y₀, hy₀, rfl⟩
    obtain ⟨y, hya, hyn⟩ := Nat.find_spec hex
    refine ⟨y, hya, fun z ⟨hzy, hza⟩ => ?_⟩
    have hy0 : y.1.1 ≠ 0 := fun h => hat ⟨y, hya, h⟩
    have hlt : z.1.1 < y.1.1 := tier_lt_of_mem hy0 hzy
    exact Nat.find_min hex (hyn ▸ hlt) ⟨z, hza, rfl⟩

lemma mem_irrefl (x : M) : ¬ IsMem M x x := by
  obtain ⟨y, hy1, hy2⟩ := models_regularity (upair x x) ⟨x, (mem_upair x x x).mpr (Or.inl rfl)⟩
  have hyx : y = x := by rcases (mem_upair y x x).mp hy1 with h | h <;> exact h
  rw [hyx] at hy2
  exact fun h => hy2 x ⟨h, (mem_upair x x x).mpr (Or.inl rfl)⟩

lemma models_separation : ModelsSeparation M := by
  intro k φ p a
  let S₀ : Finset ℕ := Finset.univ.biUnion (fun i => minSupp (p i))
  obtain ⟨⟨R, hR⟩, horb⟩ := extM_props a
  obtain ⟨S', F', hS₀, hinv, hF'⟩ := orb_refine horb S₀
  have hpfix : ∀ σ, Fixes S' σ → ∀ i, σ • p i = p i := fun σ hσ i =>
    supports_minSupp (p i) σ
      (fixes_mono (Finset.Subset.trans (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)) hS₀) hσ)
  let A : Set M := {x | IsMem M x a ∧ φ.Realize Empty.elim (Fin.snoc p x)}
  refine exists_set A ⟨R, fun x hx => hR x hx.1⟩ ⟨S', F', ?_, fun x hx => hF' x hx.1⟩
  intro σ hσ x
  have hφ : φ.Realize Empty.elim (Fin.snoc p (σ • x)) ↔ φ.Realize Empty.elim (Fin.snoc p x) := by
    rw [← snoc_fix (hpfix σ hσ) x, realize_smul σ φ]
  exact and_congr (hinv σ hσ x) hφ.symm

lemma models_replacement : ModelsReplacement M := by
  intro k φ p a hfunc
  let S₀ : Finset ℕ := Finset.univ.biUnion (fun i => minSupp (p i))
  obtain ⟨_, horb⟩ := extM_props a
  obtain ⟨S', F', hS₀, hinv, hF'⟩ := orb_refine horb S₀
  have hpfix : ∀ σ, Fixes S' σ → ∀ i, σ • p i = p i := fun σ hσ i =>
    supports_minSupp (p i) σ
      (fixes_mono (Finset.Subset.trans (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)) hS₀) hσ)
  let Fdom : Finset M := F'.filter (fun x =>
    IsMem M x a ∧ ∃ y, φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y))
  let pick : M → M := fun x =>
    if h : ∃ y, φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y) then h.choose else a
  let Fout : Finset M := Fdom.image pick
  let B : Set M := {y | ∃ x, IsMem M x a ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y)}
  have hhit : ∀ y ∈ B, ∃ σ, Fixes S' σ ∧ σ • y ∈ (Fout : Set M) := by
    rintro y ⟨x, hxa, hxy⟩
    obtain ⟨σ, hσ, hσx⟩ := hF' x hxa
    have hxa' : IsMem M (σ • x) a := (hinv σ hσ x).mp hxa
    have hxy' : φ.Realize Empty.elim (Fin.snoc (Fin.snoc p (σ • x)) (σ • y)) := by
      rw [← snoc2_fix (hpfix σ hσ) x y, realize_smul σ φ]; exact hxy
    have hex : ∃ z, φ.Realize Empty.elim (Fin.snoc (Fin.snoc p (σ • x)) z) := ⟨σ • y, hxy'⟩
    have hdom : σ • x ∈ Fdom := Finset.mem_filter.mpr ⟨hσx, hxa', hex⟩
    have hpick : pick (σ • x) = σ • y := by
      simp only [pick, dif_pos hex]
      exact hfunc (σ • x) hxa' _ _ hex.choose_spec hxy'
    exact ⟨σ, hσ, Finset.mem_coe.mpr (hpick ▸ Finset.mem_image_of_mem pick hdom)⟩
  refine exists_set B ⟨Fout.sup (fun w => w.1.1), ?_⟩ ⟨S', Fout, ?_, hhit⟩
  · intro y hy
    obtain ⟨σ, _, hσy⟩ := hhit y hy
    change (σ • y).1.1 ≤ Fout.sup (fun w : M => w.1.1)
    exact Finset.le_sup (f := fun w : M => w.1.1) hσy
  · intro σ hσ y
    constructor
    · rintro ⟨x, hxa, hxy⟩
      refine ⟨σ • x, (hinv σ hσ x).mp hxa, ?_⟩
      rw [← snoc2_fix (hpfix σ hσ) x y, realize_smul σ φ]; exact hxy
    · rintro ⟨x, hxa, hxy⟩
      refine ⟨σ⁻¹ • x, (hinv σ⁻¹ (fixes_inv hσ) x).mp hxa, ?_⟩
      have h1 : φ.Realize Empty.elim (Fin.snoc (Fin.snoc p (σ⁻¹ • x)) (σ⁻¹ • σ • y)) := by
        rw [← snoc2_fix (hpfix σ⁻¹ (fixes_inv hσ)) x (σ • y), realize_smul σ⁻¹ φ]; exact hxy
      simpa using h1

/-! ### Dedekind-finiteness, Unbounded Cardinality, and Weak Infinity -/

lemma models_allDedekindFinite : ModelsAllDedekindFinite M := by
  intro x f ⟨_, htot, hinj⟩ b hb
  let S₀ : Finset ℕ := minSupp x ∪ minSupp f
  obtain ⟨S, F, hS₀, hinv, hF⟩ := orb_refine (extM_props x).2 S₀
  have hfix_f : ∀ σ, Fixes S σ → σ • f = f := fun σ hσ =>
    supports_minSupp f σ (fixes_mono (Finset.Subset.trans Finset.subset_union_right hS₀) hσ)
  let fn : {u : M // IsMem M u x} → {u : M // IsMem M u x} := fun u =>
    ⟨(htot u.1 u.2).choose, (htot u.1 u.2).choose_spec.1⟩
  have hfn_mem : ∀ u : {u : M // IsMem M u x}, IsMem M (kpair u.1 (fn u).1) f := by
    intro u
    obtain ⟨q, hqf, hqp⟩ := (htot u.1 u.2).choose_spec.2.1
    rwa [(isOrderedPair_iff q _ _).mp hqp] at hqf
  have hfn_uniq : ∀ (u : {u : M // IsMem M u x}) (v : M), IsMem M (kpair u.1 v) f → v = (fn u).1 :=
    fun u v hv => (htot u.1 u.2).choose_spec.2.2 v (kpair u.1 v) hv (isOrderedPair_kpair u.1 v)
  have hfn_inj : Function.Injective fn := by
    intro u₁ u₂ heq
    apply Subtype.ext
    have h1 := hfn_mem u₁
    have h2 : IsMem M (kpair u₂.1 (fn u₁).1) f := by
      have : (fn u₂).1 = (fn u₁).1 := congrArg Subtype.val heq.symm
      rw [← this]; exact hfn_mem u₂
    exact hinj u₁.1 u₂.1 (fn u₁).1 _ _ h1 h2
      (isOrderedPair_kpair _ _) (isOrderedPair_kpair _ _)
  have hfn_eqv : ∀ (σ : Equiv.Perm ℕ) (hσ : Fixes S σ) (u : {u : M // IsMem M u x}),
      (fn ⟨σ • u.1, (hinv σ hσ u.1).mp u.2⟩).1 = σ • (fn u).1 := by
    intro σ hσ u
    symm
    apply hfn_uniq ⟨σ • u.1, (hinv σ hσ u.1).mp u.2⟩ (σ • (fn u).1)
    rw [← smul_kpair, ← hfix_f σ hσ, mem_smul]
    exact hfn_mem u
  have hsupp_eq : ∀ u : {u : M // IsMem M u x}, minSupp (fn u).1 \ S = minSupp u.1 \ S := by
    intro u
    have h1 : minSupp (fn u).1 ⊆ S ∪ minSupp u.1 := by
      apply minSupp_subset
      intro σ hσ
      have hσS : Fixes S σ := fixes_mono Finset.subset_union_left hσ
      have hσu : σ • u.1 = u.1 :=
        supports_minSupp u.1 σ (fixes_mono Finset.subset_union_right hσ)
      rw [← hfn_eqv σ hσS u]
      exact congrArg (fun z : {w : M // IsMem M w x} => (fn z).1) (Subtype.ext hσu)
    have h2 : minSupp u.1 ⊆ S ∪ minSupp (fn u).1 := by
      apply minSupp_subset
      intro σ hσ
      have hσS : Fixes S σ := fixes_mono Finset.subset_union_left hσ
      have hσv : σ • (fn u).1 = (fn u).1 :=
        supports_minSupp (fn u).1 σ (fixes_mono Finset.subset_union_right hσ)
      have heq : fn ⟨σ • u.1, (hinv σ hσS u.1).mp u.2⟩ = fn u :=
        Subtype.ext ((hfn_eqv σ hσS u).trans hσv)
      exact congrArg Subtype.val (hfn_inj heq)
    ext i
    simp only [Finset.mem_sdiff]
    exact ⟨fun ⟨hi, hnS⟩ => ⟨(Finset.mem_union.mp (h1 hi)).resolve_left hnS, hnS⟩,
      fun ⟨hi, hnS⟩ => ⟨(Finset.mem_union.mp (h2 hi)).resolve_left hnS, hnS⟩⟩
  let T : Finset ℕ := minSupp b \ S
  let XT : Type := {u : {w : M // IsMem M w x} // minSupp u.1 \ S = T}
  have hXT_fin : Finite XT := by
    let Code := Σ w : ↥F, (↥(minSupp w.1 \ S) → ↥T)
    have hmap : ∀ z : XT, ∃ σ : Equiv.Perm ℕ, Fixes S σ ∧ σ • z.1.1 ∈ (F : Set M) :=
      fun z => hF z.1.1 z.1.2
    let enc : XT → Code := fun z =>
      let σ : Equiv.Perm ℕ := (hmap z).choose
      have hσS : Fixes S σ := (hmap z).choose_spec.1
      let w : ↥F := ⟨σ • z.1.1, (hmap z).choose_spec.2⟩
      ⟨w, fun j => ⟨(σ⁻¹ : Equiv.Perm ℕ) j.1, by
        have hj := Finset.mem_sdiff.mp j.2
        have hu : z.1.1 = σ⁻¹ • w.1 := by simp [w]
        have hmem : (σ⁻¹ : Equiv.Perm ℕ) j.1 ∈ minSupp z.1.1 := by
          rw [hu, minSupp_smul]; exact Finset.mem_image_of_mem (σ⁻¹ : Equiv.Perm ℕ) hj.1
        have hnS : (σ⁻¹ : Equiv.Perm ℕ) j.1 ∉ S := fun hs => hj.2 (by
          have h1 : (σ * σ⁻¹) j.1 = (σ⁻¹ : Equiv.Perm ℕ) j.1 := hσS _ hs
          rw [mul_inv_cancel, Equiv.Perm.one_apply] at h1
          exact h1.symm ▸ hs)
        rw [← z.2]
        exact Finset.mem_sdiff.mpr ⟨hmem, hnS⟩⟩⟩
    have code_proj : ∀ {c₁ c₂ : Code}, c₁ = c₂ →
        ∀ (j₁ : ↥(minSupp c₁.1.1 \ S)) (j₂ : ↥(minSupp c₂.1.1 \ S)),
          j₁.1 = j₂.1 → (c₁.2 j₁).1 = (c₂.2 j₂).1 := by
      rintro c _ rfl j₁ j₂ hj
      rw [show j₁ = j₂ from Subtype.ext hj]
    refine Finite.of_injective enc ?_
    intro z₁ z₂ henc
    let σ₁ : Equiv.Perm ℕ := (hmap z₁).choose
    let σ₂ : Equiv.Perm ℕ := (hmap z₂).choose
    have hσ₁ : Fixes S σ₁ := (hmap z₁).choose_spec.1
    have hσ₂ : Fixes S σ₂ := (hmap z₂).choose_spec.1
    let w₁ : ↥F := ⟨σ₁ • z₁.1.1, (hmap z₁).choose_spec.2⟩
    have hw : σ₁ • z₁.1.1 = σ₂ • z₂.1.1 := congrArg (fun c : Code => c.1.1) henc
    have hfun : ∀ j ∈ minSupp w₁.1 \ S, (σ₁⁻¹ : Equiv.Perm ℕ) j = (σ₂⁻¹ : Equiv.Perm ℕ) j := by
      intro j hj
      have hj₂ : j ∈ minSupp (enc z₂).1.1 \ S := by
        change j ∈ minSupp (σ₂ • z₂.1.1) \ S
        rwa [← hw]
      exact code_proj henc ⟨j, hj⟩ ⟨j, hj₂⟩ rfl
    have hfix : Fixes (minSupp w₁.1) (σ₂ * σ₁⁻¹) := by
      intro j hj
      by_cases hjS : j ∈ S
      · simp [Equiv.Perm.mul_apply, fixes_inv hσ₁ j hjS, hσ₂ j hjS]
      · have h12 : σ₁⁻¹ j = σ₂⁻¹ j := hfun j (Finset.mem_sdiff.mpr ⟨hj, hjS⟩)
        simp [Equiv.Perm.mul_apply, h12]
    have hval : z₁.1.1 = z₂.1.1 := by
      have h1 : (σ₂ * σ₁⁻¹) • w₁.1 = w₁.1 := supports_minSupp w₁.1 _ hfix
      have h2 : σ₁⁻¹ • w₁.1 = σ₂⁻¹ • w₁.1 := by
        have := congrArg (σ₂⁻¹ • ·) h1
        simpa [mul_smul] using this
      calc
        z₁.1.1 = σ₁⁻¹ • w₁.1 := by simp [w₁]
        _ = σ₂⁻¹ • w₁.1 := h2
        _ = σ₂⁻¹ • σ₂ • z₂.1.1 := by simp [w₁, hw]
        _ = z₂.1.1 := inv_smul_smul σ₂ z₂.1.1
    exact Subtype.ext (Subtype.ext hval)
  let g : XT → XT := fun z => ⟨fn z.1, (hsupp_eq z.1).trans z.2⟩
  have hg_inj : Function.Injective g := fun z₁ z₂ h =>
    Subtype.ext (hfn_inj (congrArg Subtype.val h))
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective hg_inj ⟨⟨b, hb⟩, rfl⟩
  have hzb : (fn z.1).1 = b := congrArg (fun w : XT => w.1.1) hz
  refine ⟨z.1.1, kpair z.1.1 b, z.1.2, ?_, isOrderedPair_kpair z.1.1 b⟩
  rw [← hzb]; exact hfn_mem z.1

lemma models_unboundedCardinality : ModelsUnboundedCardinality M := by
  intro x
  obtain ⟨y, hy_raw⟩ := models_union (upair x (upair x x))
  have hy : ∀ z : M, IsMem M z y ↔ IsMem M z x ∨ z = x := by
    intro z
    rw [hy_raw]
    constructor
    · rintro ⟨b, hb, hzb⟩
      rcases (mem_upair b x (upair x x)).mp hb with rfl | rfl
      · exact Or.inl hzb
      · right; rcases (mem_upair z x x).mp hzb with h | h <;> exact h
    · rintro (hz | hzx)
      · exact ⟨x, (mem_upair _ _ _).mpr (Or.inl rfl), hz⟩
      · rw [hzx]
        exact ⟨upair x x, (mem_upair _ _ _).mpr (Or.inr rfl), (mem_upair _ _ _).mpr (Or.inl rfl)⟩
  -- Identity injection x → y
  obtain ⟨⟨R, hR⟩, S, F, hinv, hF⟩ := extM_props x
  obtain ⟨idX, hidX⟩ := exists_set {q | ∃ u, IsMem M u x ∧ q = kpair u u}
    ⟨R + 2, by
      rintro _ ⟨u, hu, rfl⟩
      have h1 := kpair_tier u u
      have h2 := hR u hu
      omega⟩
    ⟨S, F.image (fun u => kpair u u),
      fun σ hσ q => by
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨σ • u, (hinv σ hσ u).mp hu, smul_kpair σ u u⟩
        · rintro ⟨u, hu, hq⟩
          refine ⟨σ⁻¹ • u, (hinv σ⁻¹ (fixes_inv hσ) u).mp hu, ?_⟩
          have := congrArg (σ⁻¹ • ·) hq
          simpa [smul_kpair] using this,
      by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨σ, hσ, hσu⟩ := hF u hu
        refine ⟨σ, hσ, ?_⟩
        rw [smul_kpair]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun v => kpair v v) hσu)⟩
  have hinj_xy : InjectsInto M x y := by
    refine ⟨idX, ?_, ?_, ?_⟩
    · intro q hq
      rcases (hidX q).mp hq with ⟨u, hu, rfl⟩
      exact ⟨u, u, hu, (hy u).mpr (Or.inl hu), isOrderedPair_kpair u u⟩
    · intro a ha
      refine ⟨a, (hy a).mpr (Or.inl ha),
        ⟨kpair a a, (hidX _).mpr ⟨a, ha, rfl⟩, isOrderedPair_kpair a a⟩, ?_⟩
      intro b' q' hq' hqp
      rcases (hidX q').mp hq' with ⟨u, _, rfl⟩
      have heq := (isOrderedPair_iff _ a b').mp hqp
      rcases kpair_injective heq.symm with ⟨rfl, rfl⟩
      rfl
    · intro a₁ a₂ b q₁ q₂ hq₁ hq₂ hp₁ hp₂
      rcases (hidX q₁).mp hq₁ with ⟨u₁, _, rfl⟩
      rcases (hidX q₂).mp hq₂ with ⟨u₂, _, rfl⟩
      rcases kpair_injective ((isOrderedPair_iff _ a₁ b).mp hp₁) with ⟨rfl, rfl⟩
      rcases kpair_injective ((isOrderedPair_iff _ a₂ u₁).mp hp₂) with ⟨rfl, rfl⟩
      rfl
  refine ⟨y, hinj_xy, ?_⟩
  rintro ⟨g, hgsub, hgtot, hginj⟩
  -- Restrict g to domain x
  obtain ⟨⟨Rg, hRg⟩, horbg⟩ := extM_props g
  obtain ⟨Sg, Fg, hSg, hginv, hFg⟩ := orb_refine horbg (minSupp x)
  have hxx : ∀ σ, Fixes Sg σ → σ • x = x := fun σ hσ =>
    supports_minSupp x σ (fixes_mono hSg hσ)
  obtain ⟨g', hg'⟩ := exists_set {q | IsMem M q g ∧ ∃ a b, IsMem M a x ∧ q = kpair a b}
    ⟨Rg, fun q hq => hRg q hq.1⟩
    ⟨Sg, Fg,
      fun σ hσ q => by
        refine and_congr (hginv σ hσ q) ⟨?_, ?_⟩
        · rintro ⟨a, b, ha, rfl⟩
          exact ⟨σ • a, σ • b, by rw [← hxx σ hσ, mem_smul]; exact ha, smul_kpair σ a b⟩
        · rintro ⟨a, b, ha, hq⟩
          refine ⟨σ⁻¹ • a, σ⁻¹ • b, ?_, ?_⟩
          · have : IsMem M (σ⁻¹ • a) (σ⁻¹ • x) := (mem_smul σ⁻¹ a x).mpr ha
            rwa [hxx σ⁻¹ (fixes_inv hσ)] at this
          · have := congrArg (σ⁻¹ • ·) hq
            simpa [smul_kpair] using this,
      fun q hq => hFg q hq.1⟩
  have hg'_inj : IsInjectionSet M g' x x := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases (hg' q).mp hq with ⟨hqg, a, b, ha, rfl⟩
      rcases hgsub _ hqg with ⟨a', b', _, hb', hp'⟩
      rcases kpair_injective ((isOrderedPair_iff _ a' b').mp hp') with ⟨rfl, rfl⟩
      exact ⟨a, b, ha, hb', isOrderedPair_kpair a b⟩
    · intro a ha
      obtain ⟨b, hb, ⟨q, hqg, hqp⟩, huniq⟩ := hgtot a ((hy a).mpr (Or.inl ha))
      have hqk : q = kpair a b := (isOrderedPair_iff q a b).mp hqp
      refine ⟨b, hb, ⟨q, (hg' q).mpr ⟨hqg, a, b, ha, hqk⟩, hqp⟩,
        fun b' q' hq' hqp' => huniq b' q' ((hg' q').mp hq').1 hqp'⟩
    · intro a₁ a₂ b q₁ q₂ hq₁ hq₂ hp₁ hp₂
      exact hginj a₁ a₂ b q₁ q₂ ((hg' q₁).mp hq₁).1 ((hg' q₂).mp hq₂).1 hp₁ hp₂
  obtain ⟨bx, hbx, ⟨qx, hqxg, hqxp⟩, _⟩ := hgtot x ((hy x).mpr (Or.inr rfl))
  obtain ⟨a, qa, ha, hqag', hqap⟩ := models_allDedekindFinite x g' hg'_inj bx hbx
  have hax : a = x := hginj a x bx qa qx ((hg' qa).mp hqag').1 hqxg hqap hqxp
  exact mem_irrefl x (hax ▸ ha)

lemma not_mem_atom_of_transitive {t : M} (ht : IsTransitiveSet M t) (i k : ℕ) :
    ¬ IsMem M (atomM i k) t := by
  intro h0
  have hall : ∀ m : ℕ, IsMem M (atomM i (k + m)) t := by
    intro m
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      exact ht (atomM i (k + m)) (atomM i (k + m + 1)) ih
        ((mem_atomM _ i (k + m)).mpr rfl)
  obtain ⟨_, S, F, _, hF⟩ := extM_props t
  let K : Finset ℕ := F.image atomIdx
  have hmem : ∀ m : ℕ, k + m ∈ K := by
    intro m
    obtain ⟨σ, _, hσ⟩ := hF (atomM i (k + m)) (hall m)
    rw [smul_atomM] at hσ
    exact Finset.mem_image.mpr ⟨atomM (σ i) (k + m), hσ, rfl⟩
  have hle : k + (K.sup id + 1) ≤ K.sup id := Finset.le_sup (f := id) (hmem (K.sup id + 1))
  omega

lemma tier_pos_of_transitive {t : M} (ht : IsTransitiveSet M t) : t.1.1 ≠ 0 := by
  intro h0
  rcases atom_of_tier_zero h0 with ⟨i, k, rfl⟩
  exact not_mem_atom_of_transitive ht i (k + 1) ((mem_atomM _ i k).mpr rfl)

lemma extM_finite_of_vonNeumannNat {n : M} (hn : IsVonNeumannNat M n) : (extM n).Finite := by
  have key : ∀ r : ℕ, ∀ m : M, m.1.1 = r → (m = n ∨ IsMem M m n) → (extM m).Finite := by
    intro r
    refine Nat.strongRecOn r fun r ih m hmr hmn => ?_
    by_cases hne : ∃ z, IsMem M z m
    · obtain ⟨k, _, hsucc⟩ := hn.2 m hmn hne
      have hkm : IsMem M k m := (hsucc k).mpr (Or.inr rfl)
      have hmt : IsTransitiveSet M m := by
        rcases hmn with rfl | hmn
        · exact hn.1.1
        · exact hn.1.2 m hmn
      have hm0 : m.1.1 ≠ 0 := tier_pos_of_transitive hmt
      have hlt : k.1.1 < r := hmr ▸ tier_lt_of_mem hm0 hkm
      have hkn : k = n ∨ IsMem M k n := by
        right
        rcases hmn with rfl | hmn
        · exact hkm
        · exact hn.1.1 m k hmn hkm
      have hfk : (extM k).Finite := ih k.1.1 hlt k rfl hkn
      have heq : extM m = insert k (extM k) :=
        Set.ext fun z => (hsucc z).trans or_comm
      rw [heq]
      exact hfk.insert k
    · have heq : extM m = ∅ :=
        Set.ext fun z => ⟨fun hz => hne ⟨z, hz⟩, False.elim⟩
      rw [heq]
      exact Set.finite_empty
  exact key n.1.1 n rfl (Or.inl rfl)

lemma models_weakInfinity : ModelsWeakInfinity M := by
  obtain ⟨x₀, hx₀⟩ := exists_set {z | ∃ i : ℕ, z = atomM i 0}
    ⟨0, by rintro _ ⟨i, rfl⟩; rfl⟩
    ⟨∅, {atomM 0 0},
      fun σ _ z => by
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
        · rintro ⟨i, hz⟩
          refine ⟨σ⁻¹ i, ?_⟩
          have := congrArg (σ⁻¹ • ·) hz
          simpa using this,
      by
        rintro _ ⟨i, rfl⟩
        exact ⟨Equiv.swap i 0, by simp [Fixes], by simp⟩⟩
  refine ⟨x₀, fun n hn ⟨f, _, htot, hinj⟩ => ?_⟩
  have : Finite (extM n) := extM_finite_of_vonNeumannNat hn
  let g : ℕ → extM n := fun i =>
    let hi : IsMem M (atomM i 0) x₀ := (hx₀ _).mpr ⟨i, rfl⟩
    ⟨(htot (atomM i 0) hi).choose, (htot (atomM i 0) hi).choose_spec.1⟩
  have hginj : Function.Injective g := by
    intro i₁ i₂ heq
    have hi₁ : IsMem M (atomM i₁ 0) x₀ := (hx₀ _).mpr ⟨i₁, rfl⟩
    have hi₂ : IsMem M (atomM i₂ 0) x₀ := (hx₀ _).mpr ⟨i₂, rfl⟩
    obtain ⟨q₁, hq₁f, hq₁p⟩ := (htot (atomM i₁ 0) hi₁).choose_spec.2.1
    obtain ⟨q₂, hq₂f, hq₂p⟩ := (htot (atomM i₂ 0) hi₂).choose_spec.2.1
    have hval : (g i₂).1 = (g i₁).1 := congrArg Subtype.val heq.symm
    have hq₂p' : IsOrderedPair M q₂ (atomM i₂ 0) (g i₁).1 := hval ▸ hq₂p
    have hat := hinj (atomM i₁ 0) (atomM i₂ 0) (g i₁).1 q₁ q₂ hq₁f hq₂f hq₁p hq₂p'
    exact (atomM_injective hat).1
  exact not_injective_infinite_finite g hginj

end MO478787

theorem OMA.solution : type_of% @OMA.S_mo_478787.main :=
  ⟨MO478787.M, inferInstance, MO478787.instMStructure,
    ⟨MO478787.models_extensionality,
      MO478787.models_emptySet,
      MO478787.models_pairing,
      MO478787.models_union,
      MO478787.models_regularity,
      MO478787.models_separation,
      MO478787.models_replacement,
      MO478787.models_weakInfinity,
      MO478787.models_unboundedCardinality⟩,
    MO478787.models_allDedekindFinite⟩
