import OMAStatements.S_mo_30021
import Mathlib

namespace OMA.P_mo_30021

open OMA.S_mo_30021

noncomputable def N : ℕ → ZFSet.{0}
  | 0 => ∅
  | (n + 1) => {N n}

lemma N_succ (n : ℕ) : N (n + 1) = {N n} := rfl

lemma rank_N (n : ℕ) : (N n).rank = n := by
  induction n with
  | zero =>
    show ZFSet.rank ∅ = _
    simp [ZFSet.rank_empty]
  | succ n ih =>
    rw [N_succ, ZFSet.rank_singleton, ih]
    simp

lemma N_inj : Function.Injective N := by
  intro a b h
  have h2 := congrArg ZFSet.rank h
  rw [rank_N, rank_N] at h2
  exact_mod_cast h2

noncomputable def w : ZFSet.{0} := ZFSet.range N

noncomputable def w' : ZFSet.{0} := ZFSet.range (fun n => N (n + 1))

noncomputable def S : ℕ → ZFSet.{0}
  | 0 => {∅}
  | (k + 1) => ZFSet.powerset (S k ∪ {w})

noncomputable def Y : ZFSet.{0} := ZFSet.iUnion S

lemma mem_Y {z : ZFSet.{0}} : z ∈ Y ↔ ∃ k, z ∈ S k := ZFSet.mem_iUnion

lemma mem_S_succ {k : ℕ} {z : ZFSet.{0}} : z ∈ S (k + 1) ↔ z ⊆ S k ∪ {w} := by
  show z ∈ ZFSet.powerset (S k ∪ {w}) ↔ _
  exact ZFSet.mem_powerset

lemma mem_S_zero {z : ZFSet.{0}} : z ∈ S 0 ↔ z = ∅ := by
  show z ∈ ({∅} : ZFSet.{0}) ↔ _
  exact ZFSet.mem_singleton

lemma S_mono_succ (k : ℕ) : ∀ z, z ∈ S k → z ∈ S (k + 1) := by
  induction k with
  | zero =>
    intro z hz
    rw [mem_S_zero] at hz
    rw [mem_S_succ, hz, ZFSet.subset_def]
    intro a ha
    exact absurd ha (ZFSet.notMem_empty a)
  | succ k ih =>
    intro z hz
    rw [mem_S_succ, ZFSet.subset_def] at hz ⊢
    intro a ha
    have h := hz ha
    rw [ZFSet.mem_union] at h ⊢
    rcases h with h | h
    · exact Or.inl (ih a h)
    · exact Or.inr h

lemma S_mono {j k : ℕ} (h : j ≤ k) : ∀ z, z ∈ S j → z ∈ S k := by
  induction h with
  | refl => intro z hz; exact hz
  | step _ ih => intro z hz; exact S_mono_succ _ z (ih z hz)

lemma fin_Sw (k : ℕ) (ih : {a : ZFSet.{0} | a ∈ S k}.Finite) :
    {b : ZFSet.{0} | b ∈ S k ∪ {w}}.Finite := by
  have e : {b : ZFSet.{0} | b ∈ S k ∪ {w}} = {b | b ∈ S k} ∪ {w} := by
    ext b
    simp [ZFSet.mem_union, ZFSet.mem_singleton, or_comm]
  rw [e]
  exact ih.union (Set.finite_singleton _)

lemma fin_S (k : ℕ) : {a : ZFSet.{0} | a ∈ S k}.Finite := by
  induction k with
  | zero =>
    have e : {a : ZFSet.{0} | a ∈ S 0} = {∅} := by
      ext a
      simp [mem_S_zero]
    rw [e]
    exact Set.finite_singleton _
  | succ k ih =>
    have hP := (fin_Sw k ih).finite_subsets
    have hinj : Function.Injective (fun a : ZFSet.{0} => {b : ZFSet.{0} | b ∈ a}) := by
      intro a a' h
      apply ZFSet.ext
      intro z
      exact Set.ext_iff.mp h z
    apply (hP.preimage hinj.injOn).subset
    intro a ha0
    have ha : a ∈ S (k + 1) := ha0
    rw [mem_S_succ] at ha
    show {b | b ∈ a} ∈ {A | A ⊆ {b | b ∈ S k ∪ {w}}}
    intro b hb
    exact ZFSet.subset_def.mp ha hb

lemma fin_elem {z : ZFSet.{0}} (hz : z ∈ Y) : {a : ZFSet.{0} | a ∈ z}.Finite := by
  obtain ⟨k, hk⟩ := mem_Y.mp hz
  cases k with
  | zero =>
    rw [mem_S_zero] at hk
    have e : {a : ZFSet.{0} | a ∈ z} = ∅ := by
      ext a
      simp [hk, ZFSet.notMem_empty]
    rw [e]
    exact Set.finite_empty
  | succ k =>
    rw [mem_S_succ] at hk
    apply (fin_Sw k (fin_S k)).subset
    intro a ha
    exact ZFSet.subset_def.mp hk ha

lemma inf_w : {a : ZFSet.{0} | a ∈ w}.Infinite := by
  have e : {a : ZFSet.{0} | a ∈ w} = Set.range N := by
    ext a
    simp [w, ZFSet.mem_range]
  rw [e]
  exact Set.infinite_range_of_injective N_inj

lemma inf_w' : {a : ZFSet.{0} | a ∈ w'}.Infinite := by
  have e : {a : ZFSet.{0} | a ∈ w'} = Set.range (fun n => N (n + 1)) := by
    ext a
    simp [w', ZFSet.mem_range]
  rw [e]
  apply Set.infinite_range_of_injective
  intro a b h
  have := N_inj (show N (a + 1) = N (b + 1) from h)
  omega

lemma w_notMem : w ∉ Y := fun h => inf_w (fin_elem h)

lemma w'_notMem : w' ∉ Y := fun h => inf_w' (fin_elem h)

lemma w'_ne : w' ≠ w := by
  intro h
  have h0 : (∅ : ZFSet.{0}) ∈ w := ZFSet.mem_range.mpr ⟨0, rfl⟩
  rw [← h] at h0
  obtain ⟨n, hn⟩ := ZFSet.mem_range.mp h0
  have h1 : N n ∈ ({N n} : ZFSet.{0}) := ZFSet.mem_singleton.mpr rfl
  have h2 : ({N n} : ZFSet.{0}) = ∅ := hn
  rw [h2] at h1
  exact ZFSet.notMem_empty _ h1

lemma w'_sub : w' ⊆ w := by
  rw [ZFSet.subset_def]
  intro a ha
  obtain ⟨n, hn⟩ := ZFSet.mem_range.mp ha
  exact ZFSet.mem_range.mpr ⟨n + 1, hn⟩

lemma N_mem (n : ℕ) : N n ∈ S n := by
  induction n with
  | zero => exact mem_S_zero.mpr rfl
  | succ n ih =>
    rw [mem_S_succ, ZFSet.subset_def]
    intro a ha
    rw [N_succ, ZFSet.mem_singleton] at ha
    rw [ZFSet.mem_union, ha]
    exact Or.inl ih

lemma sing_mem : ({w} : ZFSet.{0}) ∈ Y := by
  refine mem_Y.mpr ⟨1, ?_⟩
  rw [mem_S_succ, ZFSet.subset_def]
  intro a ha
  rw [ZFSet.mem_union]
  exact Or.inr ha

lemma satA : SatA ∅ Y := by
  refine ⟨mem_Y.mpr ⟨0, mem_S_zero.mpr rfl⟩, ?_, ?_, ?_⟩
  · intro z hz t ht
    obtain ⟨k, hk⟩ := mem_Y.mp hz
    have hk1 := S_mono_succ k z hk
    rw [mem_S_succ] at hk1
    exact mem_Y.mpr ⟨k + 1, mem_S_succ.mpr (ZFSet.subset_def.mpr
      (fun a ha => ZFSet.subset_def.mp hk1 (ZFSet.subset_def.mp ht ha)))⟩
  · intro z hz
    obtain ⟨k, hk⟩ := mem_Y.mp hz
    have hk1 := S_mono_succ k z hk
    rw [mem_S_succ] at hk1
    refine mem_Y.mpr ⟨k + 2, ?_⟩
    rw [mem_S_succ, ZFSet.subset_def]
    intro a ha
    rw [ZFSet.mem_powerset] at ha
    rw [ZFSet.mem_union]
    left
    exact mem_S_succ.mpr (ZFSet.subset_def.mpr
      (fun b hb => ZFSet.subset_def.mp hk1 (ZFSet.subset_def.mp ha hb)))
  · intro z hzY hne
    by_contra hz
    have hzinf : {a : ZFSet.{0} | a ∈ z}.Infinite := by
      intro hfin
      have h1 : ∀ a ∈ {a : ZFSet.{0} | a ∈ z}, ∃ k, a ∈ S k :=
        fun a ha => mem_Y.mp (ZFSet.subset_def.mp hzY ha)
      choose! f hf using h1
      obtain ⟨K, hK⟩ := (hfin.image f).bddAbove
      have h2 : ∀ a, a ∈ z → a ∈ S K :=
        fun a ha => S_mono (hK ⟨a, ha, rfl⟩) a (hf a ha)
      exact hz (mem_Y.mpr ⟨K + 1, mem_S_succ.mpr (ZFSet.subset_def.mpr
        (fun a ha => ZFSet.mem_union.mpr (Or.inl (h2 a ha))))⟩)
    have hYc : {a : ZFSet.{0} | a ∈ Y}.Countable := by
      have e : {a : ZFSet.{0} | a ∈ Y} = ⋃ k, {a : ZFSet.{0} | a ∈ S k} := by
        ext a
        simp [mem_Y]
      rw [e]
      exact Set.countable_iUnion (fun k => (fin_S k).countable)
    have hzc : {a : ZFSet.{0} | a ∈ z}.Countable :=
      hYc.mono (fun a ha => ZFSet.subset_def.mp hzY ha)
    have hYinf : {a : ZFSet.{0} | a ∈ Y}.Infinite :=
      hzinf.mono (fun a ha => ZFSet.subset_def.mp hzY ha)
    have i1 : Countable {a // a ∈ z} := hzc.to_subtype
    have i2 : Infinite {a // a ∈ z} := hzinf.to_subtype
    have i3 : Countable {a // a ∈ Y} := hYc.to_subtype
    have i4 : Infinite {a // a ∈ Y} := hYinf.to_subtype
    exact hne nonempty_equiv_of_countable

lemma tc : IsTransClosure Y (Y ∪ {w}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [ZFSet.subset_def]
    intro a ha
    rw [ZFSet.mem_union] at hz ⊢
    rcases hz with hz | hz
    · obtain ⟨k, hk⟩ := mem_Y.mp hz
      have hk1 := S_mono_succ k z hk
      rw [mem_S_succ] at hk1
      have h := ZFSet.subset_def.mp hk1 ha
      rw [ZFSet.mem_union] at h
      rcases h with h | h
      · exact Or.inl (mem_Y.mpr ⟨k, h⟩)
      · exact Or.inr h
    · rw [ZFSet.mem_singleton] at hz
      rw [hz] at ha
      obtain ⟨n, hn⟩ := ZFSet.mem_range.mp ha
      rw [← hn]
      exact Or.inl (mem_Y.mpr ⟨n, N_mem n⟩)
  · rw [ZFSet.subset_def]
    intro a ha
    exact ZFSet.mem_union.mpr (Or.inl ha)
  · intro s hs hYs
    rw [ZFSet.subset_def] at hYs ⊢
    intro a ha
    rw [ZFSet.mem_union] at ha
    rcases ha with ha | ha
    · exact hYs ha
    · rw [ZFSet.mem_singleton] at ha
      rw [ha]
      have h1 : ({w} : ZFSet.{0}) ∈ s := hYs sing_mem
      exact ZFSet.subset_def.mp (hs _ h1) (ZFSet.mem_singleton.mpr rfl)

end OMA.P_mo_30021

open OMA.S_mo_30021 OMA.P_mo_30021 in
theorem OMA.solution : type_of% @OMA.S_mo_30021.main := by
  constructor
  · intro h
    obtain ⟨x', hx'⟩ := h ∅ Y satA (Y ∪ {w}) tc
    have h1 := hx'.2.1 w (ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))) w' w'_sub
    rcases ZFSet.mem_union.mp h1 with h2 | h2
    · exact w'_notMem h2
    · exact w'_ne (ZFSet.mem_singleton.mp h2)
  · intro h
    have ht := h ∅ Y ZFSet.isTransitive_empty satA
    exact w_notMem (ZFSet.subset_def.mp (ht _ sing_mem) (ZFSet.mem_singleton.mpr rfl))
