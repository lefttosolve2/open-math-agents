import OMAStatements.S_mo_259764
import Mathlib

namespace Mo259764Aux

abbrev Node := List Bool
abbrev Branch := ℕ → Bool

def prefixOf (α : Branch) (n : ℕ) : Node :=
  List.ofFn (fun i : Fin n => α i)

@[simp]
lemma prefixOf_length (α : Branch) (n : ℕ) : (prefixOf α n).length = n := by
  simp [prefixOf]

lemma prefixOf_getElem (α : Branch) (n : ℕ) (i : ℕ) (hi : i < n) :
    (prefixOf α n)[i]'(by simp [hi]) = α i := by
  simp [prefixOf]

def onBranch (α : Branch) (w : Node) : Prop :=
  w = prefixOf α w.length

instance (α : Branch) (w : Node) : Decidable (onBranch α w) :=
  inferInstanceAs (Decidable (w = prefixOf α w.length))

@[simp]
lemma onBranch_prefixOf (α : Branch) (n : ℕ) : onBranch α (prefixOf α n) := by
  simp [onBranch]

lemma prefixOf_injective (α : Branch) : Function.Injective (prefixOf α) := by
  intro m n h
  have := congrArg List.length h
  simpa using this

lemma exists_branch_diverge {α β : Branch} (h : α ≠ β) :
    ∃ k : ℕ, ∀ w : Node, onBranch α w → onBranch β w → w.length ≤ k := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  refine ⟨k, fun w hα hβ => ?_⟩
  by_contra hlt
  have hkl : k < w.length := Nat.lt_of_not_ge hlt
  have h1 : (prefixOf α w.length)[k]'(by simp [hkl]) = α k := prefixOf_getElem α w.length k hkl
  have h2 : (prefixOf β w.length)[k]'(by simp [hkl]) = β k := prefixOf_getElem β w.length k hkl
  have heq : prefixOf α w.length = prefixOf β w.length := hα.symm.trans hβ
  have h3 : (prefixOf α w.length)[k]'(by simp [hkl]) = (prefixOf β w.length)[k]'(by simp [hkl]) := by
    congr 1
  exact hk (h1.symm.trans (h3.trans h2))

def eNode (w : Node) : Node → ZMod 2 :=
  fun u => if u = w then 1 else 0

def bBranch (α : Branch) : Node → ZMod 2 :=
  fun u => if onBranch α u then 1 else 0

lemma zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

lemma zmod2_neg_eq : ∀ x : ZMod 2, -x = x := by decide

lemma zmod2_mul_self : ∀ x : ZMod 2, x * x = x := by decide

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

lemma zmod2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd rfl h

/-- Elements of our Boolean subring `B ⊆ (Node → ZMod 2)` in explicit normal form. -/
def InB (f : Node → ZMod 2) : Prop :=
  ∃ (c : ZMod 2) (S : Finset Branch) (F : Finset Node),
    f = (fun _ => c) + (∑ α ∈ S, bBranch α) + (∑ w ∈ F, eNode w)

lemma inB_zero : InB 0 := by
  refine ⟨0, ∅, ∅, ?_⟩
  ext u; simp

lemma inB_one : InB 1 := by
  refine ⟨1, ∅, ∅, ?_⟩
  ext u; simp

lemma inB_const (c : ZMod 2) : InB (fun _ => c) := by
  refine ⟨c, ∅, ∅, ?_⟩
  ext u; simp

lemma inB_eNode (w : Node) : InB (eNode w) := by
  refine ⟨0, ∅, {w}, ?_⟩
  ext u; simp

lemma inB_bBranch (α : Branch) : InB (bBranch α) := by
  refine ⟨0, {α}, ∅, ?_⟩
  ext u; simp

lemma sum_symmDiff_zmod2 {ι : Type*} [DecidableEq ι] (g : ι → Node → ZMod 2)
    (S₁ S₂ : Finset ι) :
    (∑ i ∈ S₁, g i) + (∑ i ∈ S₂, g i) = ∑ i ∈ symmDiff S₁ S₂, g i := by
  classical
  ext u
  simp only [Pi.add_apply, Finset.sum_apply]
  have hd1 : Disjoint (S₁ \ S₂) (S₁ ∩ S₂) :=
    Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)
  have hd2 : Disjoint (S₂ \ S₁) (S₂ ∩ S₁) :=
    Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)
  have hd3 : Disjoint (S₁ \ S₂) (S₂ \ S₁) :=
    Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
  have h1 : ∑ i ∈ S₁, g i u = (∑ i ∈ S₁ \ S₂, g i u) + (∑ i ∈ S₁ ∩ S₂, g i u) := by
    rw [← Finset.sum_union hd1, Finset.sdiff_union_inter]
  have h2 : ∑ i ∈ S₂, g i u = (∑ i ∈ S₂ \ S₁, g i u) + (∑ i ∈ S₁ ∩ S₂, g i u) := by
    rw [Finset.inter_comm, ← Finset.sum_union hd2, Finset.sdiff_union_inter]
  have h3 : ∑ i ∈ symmDiff S₁ S₂, g i u = (∑ i ∈ S₁ \ S₂, g i u) + (∑ i ∈ S₂ \ S₁, g i u) := by
    rw [Finset.symmDiff_def, Finset.sum_union hd3]
  rw [h1, h2, h3]
  have hcancel : (∑ i ∈ S₁ ∩ S₂, g i u) + (∑ i ∈ S₁ ∩ S₂, g i u) = 0 := zmod2_add_self _
  calc
    (∑ i ∈ S₁ \ S₂, g i u) + (∑ i ∈ S₁ ∩ S₂, g i u) +
        ((∑ i ∈ S₂ \ S₁, g i u) + (∑ i ∈ S₁ ∩ S₂, g i u))
      = (∑ i ∈ S₁ \ S₂, g i u) + (∑ i ∈ S₂ \ S₁, g i u) +
        ((∑ i ∈ S₁ ∩ S₂, g i u) + (∑ i ∈ S₁ ∩ S₂, g i u)) := by ring
    _ = (∑ i ∈ S₁ \ S₂, g i u) + (∑ i ∈ S₂ \ S₁, g i u) := by rw [hcancel, add_zero]

lemma inB_add {f₁ f₂ : Node → ZMod 2} (h₁ : InB f₁) (h₂ : InB f₂) : InB (f₁ + f₂) := by
  classical
  rcases h₁ with ⟨c₁, S₁, F₁, rfl⟩
  rcases h₂ with ⟨c₂, S₂, F₂, rfl⟩
  refine ⟨c₁ + c₂, symmDiff S₁ S₂, symmDiff F₁ F₂, ?_⟩
  rw [← sum_symmDiff_zmod2 bBranch S₁ S₂, ← sum_symmDiff_zmod2 eNode F₁ F₂]
  ext u
  simp only [Pi.add_apply]
  ring

lemma inB_neg {f : Node → ZMod 2} (h : InB f) : InB (-f) := by
  have heq : -f = f := by ext u; exact zmod2_neg_eq (f u)
  rw [heq]
  exact h

lemma inB_sum {ι : Type*} (s : Finset ι) (g : ι → Node → ZMod 2)
    (hg : ∀ i ∈ s, InB (g i)) : InB (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inB_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inB_add (hg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

lemma eNode_mul_inB (w : Node) (g : Node → ZMod 2) : InB (eNode w * g) := by
  by_cases hgw : g w = 0
  · have : eNode w * g = 0 := by
      ext u; simp only [Pi.mul_apply, Pi.zero_apply, eNode]
      by_cases hu : u = w
      · subst hu; simp [hgw]
      · simp [hu]
    rw [this]; exact inB_zero
  · have hgw1 : g w = 1 := zmod2_eq_one_of_ne_zero hgw
    have : eNode w * g = eNode w := by
      ext u; simp only [Pi.mul_apply, eNode]
      by_cases hu : u = w
      · subst hu; simp [hgw1]
      · simp [hu]
    rw [this]; exact inB_eNode w

lemma bBranch_mul_bBranch (α β : Branch) : InB (bBranch α * bBranch β) := by
  classical
  by_cases h : α = β
  · subst h
    have : bBranch α * bBranch α = bBranch α := by
      ext u; simp only [Pi.mul_apply]; exact zmod2_mul_self _
    rw [this]; exact inB_bBranch α
  · obtain ⟨k, hk⟩ := exists_branch_diverge h
    set F : Finset Node := ((Finset.range (k + 1)).image (prefixOf α)).filter (fun w => onBranch β w)
    refine ⟨0, ∅, F, ?_⟩
    ext u
    simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_empty, Pi.zero_apply, zero_add, add_zero,
      bBranch, Finset.sum_apply, eNode]
    by_cases hα : onBranch α u
    · by_cases hβ : onBranch β u
      · have hlen : u.length ≤ k := hk u hα hβ
        have huF : u ∈ F := by
          simp only [F, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
          exact ⟨⟨u.length, Nat.lt_succ_of_le hlen, hα.symm⟩, hβ⟩
        simp only [hα, hβ, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hw; simp [Ne.symm hw]
        · intro hu'; exact absurd huF hu'
      · simp only [hα, hβ, ↓reduceIte, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro w hw
        have hwβ : onBranch β w := (Finset.mem_filter.mp hw).2
        have hne : u ≠ w := fun he => hβ (he ▸ hwβ)
        simp [hne]
    · simp only [hα, ↓reduceIte, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro w hw
      have hw1 := (Finset.mem_filter.mp hw).1
      rcases Finset.mem_image.mp hw1 with ⟨n, _, rfl⟩
      have hne : u ≠ prefixOf α n := fun he => hα (he ▸ onBranch_prefixOf α n)
      simp [hne]

lemma inB_mul_const (c : ZMod 2) {f : Node → ZMod 2} (hf : InB f) :
    InB ((fun _ => c) * f) := by
  by_cases hc : c = 0
  · subst hc
    have : (fun _ : Node => (0 : ZMod 2)) * f = 0 := by ext u; simp
    rw [this]; exact inB_zero
  · have hc1 : c = 1 := zmod2_eq_one_of_ne_zero hc
    subst hc1
    have : (fun _ : Node => (1 : ZMod 2)) * f = f := by ext u; simp
    rw [this]; exact hf

lemma inB_mul {f₁ f₂ : Node → ZMod 2} (h₁ : InB f₁) (h₂ : InB f₂) : InB (f₁ * f₂) := by
  classical
  rcases h₁ with ⟨c₁, S₁, F₁, rfl⟩
  rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine inB_add (inB_add (inB_mul_const c₁ h₂) ?_) ?_
  · refine inB_sum S₁ _ (fun α _ => ?_)
    rcases h₂ with ⟨c₂, S₂, F₂, rfl⟩
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine inB_add (inB_add ?_ ?_) ?_
    · rw [mul_comm]; exact inB_mul_const c₂ (inB_bBranch α)
    · exact inB_sum S₂ _ (fun β _ => bBranch_mul_bBranch α β)
    · exact inB_sum F₂ _ (fun w _ => by rw [mul_comm]; exact eNode_mul_inB w (bBranch α))
  · exact inB_sum F₁ _ (fun w _ => eNode_mul_inB w f₂)

/-- The Boolean subring `B ⊆ (Node → ZMod 2)`. -/
def B : Subring (Node → ZMod 2) where
  carrier := { f | InB f }
  mul_mem' := inB_mul
  one_mem' := inB_one
  add_mem' := inB_add
  zero_mem' := inB_zero
  neg_mem' := inB_neg

/-- Every `f ∈ B` is eventually constant along every branch `α`. -/
lemma eventually_const_on_branch (f : B) (α : Branch) :
    ∃ (v : ZMod 2) (N : ℕ), ∀ n ≥ N, f.1 (prefixOf α n) = v := by
  classical
  rcases f.2 with ⟨c, S, F, hf⟩
  -- Find an upper bound N above lengths in F and divergence points with β ∈ S \ {α}
  have hS : ∃ N₁ : ℕ, ∀ β ∈ S, β ≠ α → ∀ n ≥ N₁, ¬ onBranch β (prefixOf α n) := by
    have hex : ∀ β : Branch, ∃ k : ℕ, β ≠ α → ∀ n ≥ k, ¬ onBranch β (prefixOf α n) := by
      intro β
      by_cases hβα : β = α
      · exact ⟨0, fun h => absurd hβα h⟩
      · obtain ⟨k, hk⟩ := exists_branch_diverge hβα
        refine ⟨k + 1, fun _ n hn hβ => ?_⟩
        have hle := hk (prefixOf α n) hβ (onBranch_prefixOf α n)
        simp at hle
        omega
    choose k hk using hex
    refine ⟨S.sup k, fun β hβ hne n hn => ?_⟩
    exact hk β hne n (le_trans (Finset.le_sup hβ) hn)
  obtain ⟨N₁, hN₁⟩ := hS
  set N₂ := F.sup (fun w => w.length + 1)
  refine ⟨c + (if α ∈ S then 1 else 0), max N₁ N₂, fun n hn => ?_⟩
  rw [hf]
  simp only [Pi.add_apply, Finset.sum_apply]
  have hF0 : ∑ w ∈ F, eNode w (prefixOf α n) = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    have hlt : w.length < n := by
      have : w.length + 1 ≤ N₂ := Finset.le_sup (f := fun w : Node => w.length + 1) hw
      omega
    have hne : prefixOf α n ≠ w := fun he => by
      have := congrArg List.length he
      simp at this
      omega
    simp [eNode, hne]
  have hSval : ∑ β ∈ S, bBranch β (prefixOf α n) = if α ∈ S then 1 else 0 := by
    by_cases hαS : α ∈ S
    · simp only [hαS, ↓reduceIte]
      rw [Finset.sum_eq_single α]
      · simp [bBranch]
      · intro β hβ hne
        simp [bBranch, hN₁ β hβ hne n (le_trans (le_max_left _ _) hn)]
      · intro h; exact absurd hαS h
    · simp only [hαS, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro β hβ
      have hne : β ≠ α := fun he => hαS (he ▸ hβ)
      simp [bBranch, hN₁ β hβ hne n (le_trans (le_max_left _ _) hn)]
  rw [hF0, hSval, add_zero]

lemma eventually_const_unique {f : B} {α : Branch} {v₁ v₂ : ZMod 2} {N₁ N₂ : ℕ}
    (h₁ : ∀ n ≥ N₁, f.1 (prefixOf α n) = v₁) (h₂ : ∀ n ≥ N₂, f.1 (prefixOf α n) = v₂) :
    v₁ = v₂ := by
  have h1 := h₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := h₂ (max N₁ N₂) (le_max_right _ _)
  exact h1.symm.trans h2

/-- The eventual value of `f : B` along branch `α`. -/
noncomputable def piAlphaFun (α : Branch) (f : B) : ZMod 2 :=
  Classical.choose (eventually_const_on_branch f α)

lemma piAlphaFun_spec (α : Branch) (f : B) :
    ∃ N : ℕ, ∀ n ≥ N, f.1 (prefixOf α n) = piAlphaFun α f :=
  Classical.choose_spec (eventually_const_on_branch f α)

lemma piAlphaFun_eq_of_eventually (α : Branch) (f : B) (v : ZMod 2) (N : ℕ)
    (h : ∀ n ≥ N, f.1 (prefixOf α n) = v) : piAlphaFun α f = v := by
  obtain ⟨N₀, hN₀⟩ := piAlphaFun_spec α f
  exact eventually_const_unique hN₀ h

noncomputable def piAlpha (α : Branch) : B →+* ZMod 2 where
  toFun := piAlphaFun α
  map_one' := piAlphaFun_eq_of_eventually α 1 1 0 (fun _ _ => rfl)
  map_mul' := fun f g => by
    obtain ⟨N₁, h₁⟩ := piAlphaFun_spec α f
    obtain ⟨N₂, h₂⟩ := piAlphaFun_spec α g
    exact piAlphaFun_eq_of_eventually α (f * g) (piAlphaFun α f * piAlphaFun α g) (max N₁ N₂)
      (fun n hn => by
        show f.1 (prefixOf α n) * g.1 (prefixOf α n) = _
        rw [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn)])
  map_zero' := piAlphaFun_eq_of_eventually α 0 0 0 (fun _ _ => rfl)
  map_add' := fun f g => by
    obtain ⟨N₁, h₁⟩ := piAlphaFun_spec α f
    obtain ⟨N₂, h₂⟩ := piAlphaFun_spec α g
    exact piAlphaFun_eq_of_eventually α (f + g) (piAlphaFun α f + piAlphaFun α g) (max N₁ N₂)
      (fun n hn => by
        show f.1 (prefixOf α n) + g.1 (prefixOf α n) = _
        rw [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn)])

lemma piAlpha_eNode (α : Branch) (w : Node) :
    piAlpha α ⟨eNode w, inB_eNode w⟩ = 0 := by
  refine piAlphaFun_eq_of_eventually α ⟨eNode w, inB_eNode w⟩ 0 (w.length + 1) (fun n hn => ?_)
  have hne : prefixOf α n ≠ w := fun h => by
    have := congrArg List.length h; simp at this; omega
  simp [eNode, hne]

lemma piAlpha_bBranch_self (α : Branch) :
    piAlpha α ⟨bBranch α, inB_bBranch α⟩ = 1 := by
  refine piAlphaFun_eq_of_eventually α ⟨bBranch α, inB_bBranch α⟩ 1 0 (fun n _ => ?_)
  simp [bBranch]

lemma piAlpha_bBranch_ne {α β : Branch} (h : α ≠ β) :
    piAlpha α ⟨bBranch β, inB_bBranch β⟩ = 0 := by
  obtain ⟨k, hk⟩ := exists_branch_diverge h
  refine piAlphaFun_eq_of_eventually α ⟨bBranch β, inB_bBranch β⟩ 0 (k + 1) (fun n hn => ?_)
  have hnot : ¬ onBranch β (prefixOf α n) := fun hβ => by
    have hle := hk (prefixOf α n) (onBranch_prefixOf α n) hβ
    simp at hle; omega
  simp [bBranch, hnot]

lemma piAlpha_cofinite_const (f : B) :
    ∃ (c : ZMod 2) (S : Finset Branch), ∀ α : Branch, α ∉ S → piAlpha α f = c := by
  classical
  rcases f.2 with ⟨c, S, F, hf⟩
  refine ⟨c, S, fun α hα => ?_⟩
  have heq : f = ⟨fun _ => c, inB_const c⟩ +
      (∑ β ∈ S, ⟨bBranch β, inB_bBranch β⟩) + (∑ w ∈ F, ⟨eNode w, inB_eNode w⟩) := by
    apply Subtype.ext
    simpa [AddSubmonoid.coe_finsetSum] using hf
  rw [heq, map_add, map_add, map_sum, map_sum]
  have h1 : piAlpha α ⟨fun _ => c, inB_const c⟩ = c :=
    piAlphaFun_eq_of_eventually α _ c 0 (fun _ _ => rfl)
  have h2 : ∑ β ∈ S, piAlpha α ⟨bBranch β, inB_bBranch β⟩ = 0 := by
    apply Finset.sum_eq_zero
    intro β hβ
    have hne : α ≠ β := fun h => hα (h ▸ hβ)
    exact piAlpha_bBranch_ne hne
  have h3 : ∑ w ∈ F, piAlpha α ⟨eNode w, inB_eNode w⟩ = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    exact piAlpha_eNode α w
  rw [h1, h2, h3, add_zero, add_zero]

lemma branch_infinite : (Set.univ : Set Branch).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => fun m : ℕ => decide (m = n)) ?_ (fun _ => trivial)
  intro m n h
  have := congrFun h m
  simp at this
  exact this

lemma piAlpha_cofinite_unique {f : B} {c₁ c₂ : ZMod 2} {S₁ S₂ : Finset Branch}
    (h₁ : ∀ α, α ∉ S₁ → piAlpha α f = c₁) (h₂ : ∀ α, α ∉ S₂ → piAlpha α f = c₂) :
    c₁ = c₂ := by
  classical
  obtain ⟨α, _, hα⟩ := branch_infinite.exists_notMem_finset (S₁ ∪ S₂)
  have hα1 : α ∉ S₁ := fun h => hα (Finset.mem_union_left _ h)
  have hα2 : α ∉ S₂ := fun h => hα (Finset.mem_union_right _ h)
  exact (h₁ α hα1).symm.trans (h₂ α hα2)

/-- The constant-at-infinity homomorphism `π_∞ : B →+* ZMod 2`. -/
noncomputable def piInfFun (f : B) : ZMod 2 :=
  Classical.choose (piAlpha_cofinite_const f)

lemma piInfFun_spec (f : B) :
    ∃ S : Finset Branch, ∀ α, α ∉ S → piAlpha α f = piInfFun f :=
  Classical.choose_spec (piAlpha_cofinite_const f)

lemma piInfFun_eq_of_cofinite (f : B) (c : ZMod 2) (S : Finset Branch)
    (h : ∀ α, α ∉ S → piAlpha α f = c) : piInfFun f = c := by
  obtain ⟨S₀, hS₀⟩ := piInfFun_spec f
  exact piAlpha_cofinite_unique hS₀ h

noncomputable def piInf : B →+* ZMod 2 where
  toFun := piInfFun
  map_one' := piInfFun_eq_of_cofinite 1 1 ∅ (fun α _ => map_one (piAlpha α))
  map_mul' := fun f g => by
    classical
    obtain ⟨S₁, h₁⟩ := piInfFun_spec f
    obtain ⟨S₂, h₂⟩ := piInfFun_spec g
    exact piInfFun_eq_of_cofinite (f * g) (piInfFun f * piInfFun g) (S₁ ∪ S₂)
      (fun α hα => by
        rw [map_mul, h₁ α (fun h => hα (Finset.mem_union_left _ h)),
            h₂ α (fun h => hα (Finset.mem_union_right _ h))])
  map_zero' := piInfFun_eq_of_cofinite 0 0 ∅ (fun α _ => map_zero (piAlpha α))
  map_add' := fun f g => by
    classical
    obtain ⟨S₁, h₁⟩ := piInfFun_spec f
    obtain ⟨S₂, h₂⟩ := piInfFun_spec g
    exact piInfFun_eq_of_cofinite (f + g) (piInfFun f + piInfFun g) (S₁ ∪ S₂)
      (fun α hα => by
        rw [map_add, h₁ α (fun h => hα (Finset.mem_union_left _ h)),
            h₂ α (fun h => hα (Finset.mem_union_right _ h))])

lemma piInf_eNode (w : Node) : piInf ⟨eNode w, inB_eNode w⟩ = 0 :=
  piInfFun_eq_of_cofinite _ 0 ∅ (fun α _ => piAlpha_eNode α w)

lemma piInf_bBranch (β : Branch) : piInf ⟨bBranch β, inB_bBranch β⟩ = 0 :=
  piInfFun_eq_of_cofinite _ 0 {β} (fun α hα => by
    have hne : α ≠ β := fun h => hα (by simp [h])
    exact piAlpha_bBranch_ne hne)

/-- The counterexample ring `R = {(f, g) ∈ B × (ZMod 2)[X] | π_∞(f) = g(0)}`. -/
noncomputable def R : Subring (B × Polynomial (ZMod 2)) where
  carrier := { p | piInf p.1 = p.2.eval 0 }
  mul_mem' := fun {a b} ha hb => by
    show piInf (a.1 * b.1) = (a.2 * b.2).eval 0
    rw [map_mul, Polynomial.eval_mul, ha, hb]
  one_mem' := by
    show piInf 1 = (1 : Polynomial (ZMod 2)).eval 0
    simp
  add_mem' := fun {a b} ha hb => by
    show piInf (a.1 + b.1) = (a.2 + b.2).eval 0
    rw [map_add, Polynomial.eval_add, ha, hb]
  zero_mem' := by
    show piInf 0 = (0 : Polynomial (ZMod 2)).eval 0
    simp
  neg_mem' := fun {a} ha => by
    show piInf (-a.1) = (-a.2).eval 0
    rw [map_neg, Polynomial.eval_neg, ha]

lemma isReduced_R : IsReduced R := by
  constructor
  intro x hx
  rcases hx with ⟨n, hn⟩
  have h1 : x.1.1 ^ n = 0 := by
    have h0 := congrArg (fun p : R => p.1.1) hn
    simpa using h0
  have h2 : x.1.2 ^ n = 0 := by
    have h0 := congrArg (fun p : R => p.1.2) hn
    simpa using h0
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    ext u
    have hu : (x.1.1.1 u) ^ n = 0 := by
      have := congrFun (congrArg Subtype.val h1) u
      simpa using this
    exact IsReduced.eq_zero _ ⟨n, hu⟩
  · exact IsReduced.eq_zero _ ⟨n, h2⟩

/-- Key elements of `R`. -/
noncomputable def xElem : R :=
  ⟨(0, Polynomial.X), by show piInf 0 = Polynomial.X.eval 0; simp⟩

noncomputable def eElem (w : Node) : R :=
  ⟨(⟨eNode w, inB_eNode w⟩, 0), by show piInf ⟨eNode w, inB_eNode w⟩ = (0 : Polynomial (ZMod 2)).eval 0; simp [piInf_eNode]⟩

noncomputable def bElem (α : Branch) : R :=
  ⟨(⟨bBranch α, inB_bBranch α⟩, 0), by show piInf ⟨bBranch α, inB_bBranch α⟩ = (0 : Polynomial (ZMod 2)).eval 0; simp [piInf_bBranch]⟩

lemma R_sum_fst {ι : Type*} (s : Finset ι) (f : ι → R) (u : Node) :
    (∑ i ∈ s, f i).1.1.1 u = ∑ i ∈ s, (f i).1.1.1 u := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact congrArg ((f a).1.1.1 u + ·) ih

lemma R_sum_snd {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i).1.2 = ∑ i ∈ s, (f i).1.2 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact congrArg ((f a).1.2 + ·) ih

/-- The three families of minimal primes of `R`. -/
noncomputable def pStar : Ideal R :=
  RingHom.ker ((RingHom.snd B (Polynomial (ZMod 2))).comp R.subtype)

noncomputable def pNode (w : Node) : Ideal R :=
  RingHom.ker (((Pi.evalRingHom (fun _ : Node => ZMod 2) w).comp B.subtype).comp
    ((RingHom.fst B (Polynomial (ZMod 2))).comp R.subtype))

noncomputable def pBranch (α : Branch) : Ideal R :=
  RingHom.ker ((piAlpha α).comp ((RingHom.fst B (Polynomial (ZMod 2))).comp R.subtype))

lemma pStar_isPrime : pStar.IsPrime :=
  RingHom.ker_isPrime _

lemma pNode_isPrime (w : Node) : (pNode w).IsPrime :=
  RingHom.ker_isPrime _

lemma pBranch_isPrime (α : Branch) : (pBranch α).IsPrime :=
  RingHom.ker_isPrime _

lemma pStar_minimal : pStar ∈ minimalPrimes R := by
  refine ⟨⟨pStar_isPrime, bot_le⟩, fun Q ⟨hQ, _⟩ hQle => ?_⟩
  intro p hp
  have hx_not : xElem ∉ pStar := by
    intro h; change Polynomial.X = 0 at h; exact Polynomial.X_ne_zero h
  have hmul : xElem * p = 0 := by
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; ext u; show (0 : ZMod 2) * p.1.1.1 u = 0; simp
    · have hp2 : p.1.2 = 0 := hp; show Polynomial.X * p.1.2 = 0; simp [hp2]
  have hmem : xElem * p ∈ Q := hmul.symm ▸ Q.zero_mem
  exact (hQ.mem_or_mem hmem).resolve_left (fun hxQ => hx_not (hQle hxQ))

lemma pNode_minimal (w : Node) : pNode w ∈ minimalPrimes R := by
  refine ⟨⟨pNode_isPrime w, bot_le⟩, fun Q ⟨hQ, _⟩ hQle => ?_⟩
  intro p hp
  have he_not : eElem w ∉ pNode w := by
    intro h; change eNode w w = 0 at h; simp [eNode] at h
  have hmul : eElem w * p = 0 := by
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; ext u
      show eNode w u * p.1.1.1 u = 0
      by_cases hu : u = w
      · subst hu
        have hpw : p.1.1.1 u = 0 := hp
        simp [hpw]
      · simp [eNode, hu]
    · show (0 : Polynomial (ZMod 2)) * p.1.2 = 0; simp
  have hmem : eElem w * p ∈ Q := hmul.symm ▸ Q.zero_mem
  exact (hQ.mem_or_mem hmem).resolve_left (fun heQ => he_not (hQle heQ))

lemma pBranch_minimal (α : Branch) : pBranch α ∈ minimalPrimes R := by
  classical
  refine ⟨⟨pBranch_isPrime α, bot_le⟩, fun Q ⟨hQ, _⟩ hQle => ?_⟩
  intro p hp
  have hp0 : piAlpha α p.1.1 = 0 := hp
  obtain ⟨N, hN⟩ := piAlphaFun_spec α p.1.1
  have hN0 : ∀ n ≥ N, p.1.1.1 (prefixOf α n) = 0 := fun n hn => (hN n hn).trans hp0
  -- Construct h = bBranch α + ∑ n < N, eNode (prefixOf α n)
  let hB : B := ⟨bBranch α, inB_bBranch α⟩ +
    ∑ n ∈ Finset.range N, ⟨eNode (prefixOf α n), inB_eNode (prefixOf α n)⟩
  have hB_inf : piInf hB = 0 := by
    simp [hB, piInf_bBranch, piInf_eNode]
  let hR : R := ⟨(hB, 0), by show piInf hB = (0 : Polynomial (ZMod 2)).eval 0; simp [hB_inf]⟩
  have hR_not : hR ∉ pBranch α := by
    show piAlpha α hB ≠ 0
    simp [hB, piAlpha_bBranch_self, piAlpha_eNode]
  have hmul : hR * p = 0 := by
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; ext u
      show hB.1 u * p.1.1.1 u = 0
      have hBu : hB.1 u = bBranch α u + ∑ n ∈ Finset.range N, eNode (prefixOf α n) u := by
        simp [hB, AddSubmonoid.coe_finsetSum]
      rw [hBu]
      by_cases hα : onBranch α u
      · by_cases hlt : u.length < N
        · have hsum : ∑ n ∈ Finset.range N, eNode (prefixOf α n) u = 1 := by
            rw [Finset.sum_eq_single u.length]
            · exact if_pos hα
            · intro n _ hne
              have hu_ne : u ≠ prefixOf α n := fun he => hne (by
                have := congrArg List.length he; simpa using this.symm)
              simp [eNode, hu_ne]
            · intro h; exact absurd (Finset.mem_range.mpr hlt) h
          rw [hsum]
          simp [bBranch, hα, zmod2_add_self]
        · have hge : u.length ≥ N := Nat.le_of_not_lt hlt
          have hpu : p.1.1.1 u = 0 := by rw [hα]; exact hN0 u.length hge
          rw [hpu, mul_zero]
      · have hsum : ∑ n ∈ Finset.range N, eNode (prefixOf α n) u = 0 := by
          apply Finset.sum_eq_zero
          intro n _
          have hne : u ≠ prefixOf α n := fun he => hα (he ▸ onBranch_prefixOf α n)
          simp [eNode, hne]
        rw [hsum]
        simp [bBranch, hα]
    · show (0 : Polynomial (ZMod 2)) * p.1.2 = 0; simp
  have hmem : hR * p ∈ Q := hmul.symm ▸ Q.zero_mem
  exact (hQ.mem_or_mem hmem).resolve_left (fun hhQ => hR_not (hQle hhQ))

/-- Every minimal prime of `R` is `pStar`, `pNode w`, or `pBranch α`. -/
lemma minimalPrimes_classify {Q : Ideal R} (hQ : Q ∈ minimalPrimes R) :
    Q = pStar ∨ (∃ w : Node, Q = pNode w) ∨ (∃ α : Branch, Q = pBranch α) := by
  classical
  have hQp : Q.IsPrime := hQ.1.1
  by_cases hx : xElem ∉ Q
  · left
    have hle : pStar ≤ Q := by
      intro p hp
      have hmul : xElem * p = 0 := by
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext; ext u; show (0 : ZMod 2) * p.1.1.1 u = 0; simp
        · have hp2 : p.1.2 = 0 := hp; show Polynomial.X * p.1.2 = 0; simp [hp2]
      exact (hQp.mem_or_mem (hmul.symm ▸ Q.zero_mem)).resolve_left hx
    exact le_antisymm (hQ.2 ⟨pStar_isPrime, bot_le⟩ hle) hle
  · push_neg at hx
    by_cases he : ∃ w : Node, eElem w ∉ Q
    · right; left
      obtain ⟨w, hw⟩ := he
      refine ⟨w, ?_⟩
      have hle : pNode w ≤ Q := by
        intro p hp
        have hmul : eElem w * p = 0 := by
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext; ext u
            show eNode w u * p.1.1.1 u = 0
            by_cases hu : u = w
            · subst hu; have hpw : p.1.1.1 u = 0 := hp; simp [hpw]
            · simp [eNode, hu]
          · show (0 : Polynomial (ZMod 2)) * p.1.2 = 0; simp
        exact (hQp.mem_or_mem (hmul.symm ▸ Q.zero_mem)).resolve_left hw
      exact le_antisymm (hQ.2 ⟨pNode_isPrime w, bot_le⟩ hle) hle
    · push_neg at he
      by_cases hb : ∃ α : Branch, bElem α ∉ Q
      · right; right
        obtain ⟨α, hα⟩ := hb
        refine ⟨α, ?_⟩
        have hle : pBranch α ≤ Q := by
          intro p hp
          have hp0 : piAlpha α p.1.1 = 0 := hp
          obtain ⟨N, hN⟩ := piAlphaFun_spec α p.1.1
          have hN0 : ∀ n ≥ N, p.1.1.1 (prefixOf α n) = 0 := fun n hn => (hN n hn).trans hp0
          -- bElem α * p = ∑ n ∈ (range N).filter (fun n => p.1.1.1 (prefixOf α n) = 1), eElem (prefixOf α n)
          have hmul : bElem α * p =
              ∑ n ∈ (Finset.range N).filter (fun n => p.1.1.1 (prefixOf α n) = 1),
                eElem (prefixOf α n) := by
            apply Subtype.ext; apply Prod.ext
            · apply Subtype.ext; ext u
              have hsum_val : (∑ n ∈ (Finset.range N).filter (fun n => p.1.1.1 (prefixOf α n) = 1),
                  eElem (prefixOf α n)).1.1.1 u =
                ∑ n ∈ (Finset.range N).filter (fun n => p.1.1.1 (prefixOf α n) = 1),
                  eNode (prefixOf α n) u := by
                rw [R_sum_fst]; rfl
              rw [hsum_val]
              show bBranch α u * p.1.1.1 u = _
              by_cases hαu : onBranch α u
              · by_cases hlt : u.length < N
                · by_cases hval : p.1.1.1 u = 1
                  · have hval' : p.1.1.1 (prefixOf α u.length) = 1 := by rwa [← hαu]
                    rw [Finset.sum_eq_single u.length]
                    · simp only [bBranch, hαu, hval, ↓reduceIte, mul_one, eNode]
                      exact (if_pos hαu).symm
                    · intro n _ hne
                      have hu_ne : u ≠ prefixOf α n := fun h => hne (by
                        have := congrArg List.length h; simpa using this.symm)
                      simp [eNode, hu_ne]
                    · intro hmem
                      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hval'⟩) hmem
                  · have hval0 : p.1.1.1 u = 0 := zmod2_eq_zero_of_ne_one hval
                    rw [hval0, mul_zero]
                    symm
                    apply Finset.sum_eq_zero
                    intro n hn
                    have hn1 := (Finset.mem_filter.mp hn).2
                    have hu_ne : u ≠ prefixOf α n := fun h => by
                      rw [← h, hval0] at hn1; exact absurd hn1 (by decide)
                    simp [eNode, hu_ne]
                · have hpu0 : p.1.1.1 u = 0 := by rw [hαu]; exact hN0 u.length (Nat.le_of_not_lt hlt)
                  rw [hpu0, mul_zero]
                  symm
                  apply Finset.sum_eq_zero
                  intro n hn
                  have hnlt := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
                  have hu_ne : u ≠ prefixOf α n := fun h => by
                    have := congrArg List.length h; simp at this; omega
                  simp [eNode, hu_ne]
              · simp only [bBranch, hαu, ↓reduceIte, zero_mul]
                symm
                apply Finset.sum_eq_zero
                intro n _
                have hu_ne : u ≠ prefixOf α n := fun h => hαu (h ▸ onBranch_prefixOf α n)
                simp [eNode, hu_ne]
            · rw [R_sum_snd]; show (0 : Polynomial (ZMod 2)) * p.1.2 = ∑ _ ∈ _, (0 : Polynomial (ZMod 2)); simp
          have hmem : bElem α * p ∈ Q := by
            rw [hmul]
            exact Q.sum_mem (fun n _ => he (prefixOf α n))
          exact (hQp.mem_or_mem hmem).resolve_left hα
        exact le_antisymm (hQ.2 ⟨pBranch_isPrime α, bot_le⟩ hle) hle
      · push_neg at hb
        left
        have hle : pStar ≤ Q := by
          intro p hp
          have hp2 : p.1.2 = 0 := hp
          have hpinf : piInf p.1.1 = 0 := by
            have h := p.2; change piInf p.1.1 = p.1.2.eval 0 at h
            rw [hp2, Polynomial.eval_zero] at h; exact h
          rcases p.1.1.2 with ⟨c, S, F, hpf⟩
          -- Since piInf p.1.1 = 0, we have c = 0
          have hc0 : c = 0 := by
            have h1 : piInf p.1.1 = c := by
              refine piInfFun_eq_of_cofinite p.1.1 c S (fun α hα => ?_)
              have heq : p.1.1 = ⟨fun _ => c, inB_const c⟩ +
                  (∑ β ∈ S, ⟨bBranch β, inB_bBranch β⟩) + (∑ w ∈ F, ⟨eNode w, inB_eNode w⟩) := by
                apply Subtype.ext; simpa [AddSubmonoid.coe_finsetSum] using hpf
              rw [heq, map_add, map_add, map_sum, map_sum]
              have hc1 : piAlpha α ⟨fun _ => c, inB_const c⟩ = c :=
                piAlphaFun_eq_of_eventually α _ c 0 (fun _ _ => rfl)
              have hS0 : ∑ β ∈ S, piAlpha α ⟨bBranch β, inB_bBranch β⟩ = 0 := by
                apply Finset.sum_eq_zero
                intro β hβ
                have hne : α ≠ β := fun h => hα (h ▸ hβ)
                exact piAlpha_bBranch_ne hne
              have hF0 : ∑ w ∈ F, piAlpha α ⟨eNode w, inB_eNode w⟩ = 0 :=
                Finset.sum_eq_zero (fun w _ => piAlpha_eNode α w)
              rw [hc1, hS0, hF0, add_zero, add_zero]
            exact h1.symm.trans hpinf
          have hp_eq : p = (∑ β ∈ S, bElem β) + (∑ w ∈ F, eElem w) := by
            apply Subtype.ext; apply Prod.ext
            · apply Subtype.ext
              ext u
              have h1 : p.1.1.1 u = (∑ β ∈ S, bBranch β u) + (∑ w ∈ F, eNode w u) := by
                rw [hpf, hc0]; simp [Finset.sum_apply]
              rw [h1]
              show _ = (∑ β ∈ S, bElem β).1.1.1 u + (∑ w ∈ F, eElem w).1.1.1 u
              rw [R_sum_fst, R_sum_fst]; rfl
            · rw [hp2]
              show (0 : Polynomial (ZMod 2)) = (∑ β ∈ S, bElem β).1.2 + (∑ w ∈ F, eElem w).1.2
              rw [R_sum_snd, R_sum_snd]
              simp [bElem, eElem]
          rw [hp_eq]
          exact Q.add_mem (Q.sum_mem (fun β _ => hb β)) (Q.sum_mem (fun w _ => he w))
        exact le_antisymm (hQ.2 ⟨pStar_isPrime, bot_le⟩ hle) hle

end Mo259764Aux

open Mo259764Aux in
theorem OMA.solution : type_of% @OMA.S_mo_259764.main := by
  classical
  refine ⟨R, inferInstance, isReduced_R, ?_⟩
  intro hsep
  -- For every subset S : Set Branch, build ideals I_S and J_S
  let I_of : Set Branch → Ideal R := fun S =>
    Ideal.span ({xElem} ∪ Set.range eElem ∪ { bElem α | α ∉ S })
  let J_of : Set Branch → Ideal R := fun S =>
    Ideal.span ({xElem} ∪ Set.range eElem ∪ { bElem α | α ∈ S })
  have hIJ_no_min : ∀ S : Set Branch, ∀ P ∈ minimalPrimes R, ¬ I_of S ⊔ J_of S ≤ P := by
    intro S P hP hle
    have hIle : I_of S ≤ P := le_trans le_sup_left hle
    have hJle : J_of S ≤ P := le_trans le_sup_right hle
    rcases minimalPrimes_classify hP with rfl | ⟨w, rfl⟩ | ⟨α, rfl⟩
    · have h : xElem ∈ pStar := hIle (Ideal.subset_span (Or.inl (Or.inl rfl)))
      change Polynomial.X = 0 at h
      exact Polynomial.X_ne_zero h
    · have h : eElem w ∈ pNode w := hIle (Ideal.subset_span (Or.inl (Or.inr ⟨w, rfl⟩)))
      change eNode w w = 0 at h
      simp [eNode] at h
    · by_cases hα : α ∈ S
      · have h : bElem α ∈ pBranch α := hJle (Ideal.subset_span (Or.inr ⟨α, hα, rfl⟩))
        change piAlpha α ⟨bBranch α, inB_bBranch α⟩ = 0 at h
        rw [piAlpha_bBranch_self] at h
        exact one_ne_zero h
      · have h : bElem α ∈ pBranch α := hIle (Ideal.subset_span (Or.inr ⟨α, hα, rfl⟩))
        change piAlpha α ⟨bBranch α, inB_bBranch α⟩ = 0 at h
        rw [piAlpha_bBranch_self] at h
        exact one_ne_zero h
  -- Choose separating ideals I'_S, J'_S for each S : Set Branch
  have hchoice : ∀ S : Set Branch, ∃ p : Ideal R × Ideal R,
      p.1 * p.2 = ⊥ ∧
      (∀ P ∈ minimalPrimes R, ¬ I_of S ⊔ p.1 ≤ P) ∧
      (∀ P ∈ minimalPrimes R, ¬ J_of S ⊔ p.2 ≤ P) := by
    intro S
    obtain ⟨I', J', h1, h2, h3⟩ := hsep (I_of S) (J_of S) (hIJ_no_min S)
    exact ⟨(I', J'), h1, h2, h3⟩
  choose sep hsep_spec using hchoice
  let I' : Set Branch → Ideal R := fun S => (sep S).1
  let J' : Set Branch → Ideal R := fun S => (sep S).2
  -- Define Φ : Set Branch → Set Node
  let Φ : Set Branch → Set Node := fun S => { w : Node | ∃ x ∈ I' S, x.1.1.1 w = 1 }
  -- Show Φ is injective!
  have hΦ_inj : Function.Injective Φ := by
    intro S T hST
    ext α
    have hsub : ∀ U V : Set Branch, Φ U = Φ V → α ∈ U → α ∈ V := by
      intro U V hUV hαU
      -- I_of U ≤ pBranch α because α ∈ U
      have hIU : I_of U ≤ pBranch α := by
        rw [Ideal.span_le]
        rintro x ((rfl | ⟨w, rfl⟩) | ⟨β, hβ, rfl⟩)
        · show piAlpha α 0 = 0; simp
        · show piAlpha α ⟨eNode w, inB_eNode w⟩ = 0; exact piAlpha_eNode α w
        · show piAlpha α ⟨bBranch β, inB_bBranch β⟩ = 0
          have hne : α ≠ β := fun h => hβ (h ▸ hαU)
          exact piAlpha_bBranch_ne hne
      -- Since ¬ I_of U ⊔ I' U ≤ pBranch α, there is x ∈ I' U with x ∉ pBranch α
      have hnot : ¬ I' U ≤ pBranch α := fun hle =>
        (hsep_spec U).2.1 (pBranch α) (pBranch_minimal α) (sup_le hIU hle)
      obtain ⟨x, hxI', hxnot⟩ := SetLike.not_le_iff_exists.mp hnot
      have hx1 : piAlpha α x.1.1 = 1 := zmod2_eq_one_of_ne_zero hxnot
      obtain ⟨N₁, hN₁⟩ := piAlphaFun_spec α x.1.1
      -- Suppose for contradiction α ∉ V
      by_contra hαV
      have hJV : J_of V ≤ pBranch α := by
        rw [Ideal.span_le]
        rintro y ((rfl | ⟨w, rfl⟩) | ⟨β, hβ, rfl⟩)
        · show piAlpha α 0 = 0; simp
        · show piAlpha α ⟨eNode w, inB_eNode w⟩ = 0; exact piAlpha_eNode α w
        · show piAlpha α ⟨bBranch β, inB_bBranch β⟩ = 0
          have hne : α ≠ β := fun h => hαV (h ▸ hβ)
          exact piAlpha_bBranch_ne hne
      have hnotJ : ¬ J' V ≤ pBranch α := fun hle =>
        (hsep_spec V).2.2 (pBranch α) (pBranch_minimal α) (sup_le hJV hle)
      obtain ⟨y, hyJ', hynot⟩ := SetLike.not_le_iff_exists.mp hnotJ
      have hy1 : piAlpha α y.1.1 = 1 := zmod2_eq_one_of_ne_zero hynot
      obtain ⟨N₂, hN₂⟩ := piAlphaFun_spec α y.1.1
      set w := prefixOf α (max N₁ N₂)
      have hxw : x.1.1.1 w = 1 := (hN₁ (max N₁ N₂) (le_max_left _ _)).trans hx1
      have hyw : y.1.1.1 w = 1 := (hN₂ (max N₁ N₂) (le_max_right _ _)).trans hy1
      have hwU : w ∈ Φ U := ⟨x, hxI', hxw⟩
      have hwV : w ∈ Φ V := hUV ▸ hwU
      obtain ⟨z, hzI', hzw⟩ := hwV
      have hzy : z * y ∈ I' V * J' V := Ideal.mul_mem_mul hzI' hyJ'
      rw [(hsep_spec V).1, Ideal.mem_bot] at hzy
      have h0 : (z * y).1.1.1 w = 0 := by rw [hzy]; rfl
      have h1 : (z * y).1.1.1 w = 1 := by
        show z.1.1.1 w * y.1.1.1 w = 1
        rw [hzw, hyw, mul_one]
      exact absurd (h0.symm.trans h1) (by decide)
    exact ⟨hsub S T hST, hsub T S hST.symm⟩
  -- Direct Cantor diagonalization using countability of Node = List Bool
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat Node
  let ψ : Set Branch → Branch := fun S n => decide (∃ w : Node, g w = n ∧ w ∈ Φ S)
  have hψ_inj : Function.Injective ψ := by
    intro S T hST
    apply hΦ_inj
    ext w
    have h1 : ψ S (g w) = ψ T (g w) := congrFun hST (g w)
    have hiff : (∃ w' : Node, g w' = g w ∧ w' ∈ Φ S) ↔ (∃ w' : Node, g w' = g w ∧ w' ∈ Φ T) := by
      simpa [ψ] using h1
    constructor
    · intro hw
      obtain ⟨w', heq, hw'⟩ := hiff.mp ⟨w, rfl, hw⟩
      exact hg heq ▸ hw'
    · intro hw
      obtain ⟨w', heq, hw'⟩ := hiff.mpr ⟨w, rfl, hw⟩
      exact hg heq ▸ hw'
  let D : Set Branch := { α : Branch | ∀ S : Set Branch, ψ S = α → α ∉ S }
  have hnotD : ψ D ∉ D := fun hmem => hmem D rfl hmem
  apply hnotD
  intro S hSD
  have heq : S = D := hψ_inj hSD
  rwa [heq]
