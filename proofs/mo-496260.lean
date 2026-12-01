import OMAStatements.S_mo_496260
import Mathlib

namespace OMA.MO496260Proof

open OMA.S_mo_496260

private def KBList (a b : List ℕ) : Prop :=
  (List.IsPrefix b a ∧ b ≠ a) ∨
    ∃ i : ℕ, ∃ ha : i < a.length, ∃ hb : i < b.length,
      a.take i = b.take i ∧ a[i] < b[i]

private lemma KBList_irrefl (a : List ℕ) : ¬ KBList a a := by
  rintro (⟨_, hne⟩ | ⟨i, _, _, _, hlt⟩)
  · exact hne rfl
  · exact lt_irrefl _ hlt

private lemma KBList_trichotomous (a b : List ℕ) : KBList a b ∨ a = b ∨ KBList b a := by
  classical
  by_cases hdiff : ∃ i : ℕ, ∃ ha : i < a.length, ∃ hb : i < b.length, a[i] ≠ b[i]
  · let P : ℕ → Prop := fun i => ∃ ha : i < a.length, ∃ hb : i < b.length, a[i] ≠ b[i]
    let i := Nat.find hdiff
    obtain ⟨ha, hb, hne⟩ := Nat.find_spec hdiff
    have htake : a.take i = b.take i := by
      apply List.ext_getElem
      · simp only [List.length_take]
        omega
      · intro j hj1 hj2
        have hji : j < i := by
          simp only [List.length_take] at hj1
          omega
        have hja : j < a.length := lt_trans hji ha
        have hjb : j < b.length := lt_trans hji hb
        have hnot : ¬ P j := Nat.find_min hdiff hji
        have heq : a[j] = b[j] := by
          by_contra hneq
          exact hnot ⟨hja, hjb, hneq⟩
        simpa [List.getElem_take] using heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (Or.inr ⟨i, ha, hb, htake, hlt⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨i, hb, ha, htake.symm, hgt⟩))
  · push Not at hdiff
    rcases lt_trichotomy a.length b.length with hlt | heq | hgt
    · right
      right
      left
      refine ⟨?_, fun h => by rw [h] at hlt; exact lt_irrefl _ hlt⟩
      refine ⟨b.drop a.length, ?_⟩
      apply List.ext_getElem
      · simp [Nat.add_sub_of_le (le_of_lt hlt)]
      · intro j hj1 hj2
        by_cases hja : j < a.length
        · rw [List.getElem_append_left hja]
          exact hdiff j hja hj2
        · rw [List.getElem_append_right (le_of_not_gt hja)]
          simp [Nat.add_sub_of_le (le_of_not_gt hja)]
    · right
      left
      apply List.ext_getElem heq
      intro j hja hjb
      exact hdiff j hja hjb
    · left
      left
      refine ⟨?_, fun h => by rw [h] at hgt; exact lt_irrefl _ hgt⟩
      refine ⟨a.drop b.length, ?_⟩
      apply List.ext_getElem
      · simp [Nat.add_sub_of_le (le_of_lt hgt)]
      · intro j hj1 hj2
        by_cases hjb : j < b.length
        · rw [List.getElem_append_left hjb]
          exact (hdiff j hj2 hjb).symm
        · rw [List.getElem_append_right (le_of_not_gt hjb)]
          simp [Nat.add_sub_of_le (le_of_not_gt hjb)]

private lemma take_eq_of_take_eq {a b : List ℕ} {i j : ℕ} (h : a.take j = b.take j) (hij : i ≤ j) :
    a.take i = b.take i := by
  have := congrArg (List.take i) h
  simpa [List.take_take, Nat.min_eq_left hij] using this

private lemma getElem_eq_of_take_eq {a b : List ℕ} {i j : ℕ}
    (h : a.take j = b.take j) (hij : i < j) (ha : i < a.length) (hb : i < b.length) :
    a[i] = b[i] := by
  have hi1 : i < (a.take j).length := by simp [ha, hij]
  have hi2 : i < (b.take j).length := by simp [hb, hij]
  have := congrArg (fun l : List ℕ => l.getD i 0) h
  rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2,
    List.getElem_take, List.getElem_take] at this
  exact this

private lemma KBList_trans {a b c : List ℕ} (hab : KBList a b) (hbc : KBList b c) : KBList a c := by
  rcases hab with ⟨⟨l₁, rfl⟩, hne₁⟩ | ⟨i, ha, hb, htake₁, hlt₁⟩
  · rcases hbc with ⟨⟨l₂, rfl⟩, hne₂⟩ | ⟨j, hb, hc, htake₂, hlt₂⟩
    · left
      refine ⟨⟨l₂ ++ l₁, by simp [List.append_assoc]⟩, ?_⟩
      intro hlen
      have hlen' := congrArg List.length hlen
      have hl1 : 0 < l₁.length := by
        by_contra h0
        have hl1' : l₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact hne₁ (by simp [hl1'])
      simp only [List.length_append] at hlen'
      omega
    · right
      refine ⟨j, by simp only [List.length_append]; omega, hc, ?_, ?_⟩
      · rw [List.take_append_of_le_length (le_of_lt hb)]
        exact htake₂
      · rw [List.getElem_append_left hb]
        exact hlt₂
  · rcases hbc with ⟨⟨l₂, rfl⟩, hne₂⟩ | ⟨j, hb', hc, htake₂, hlt₂⟩
    · by_cases hic : i < c.length
      · right
        refine ⟨i, ha, hic, ?_, ?_⟩
        · rw [List.take_append_of_le_length (le_of_lt hic)] at htake₁
          exact htake₁
        · rw [List.getElem_append_left hic] at hlt₁
          exact hlt₁
      · left
        have hci : c.length ≤ i := le_of_not_gt hic
        have hc_take : a.take c.length = c := by
          have h1 := take_eq_of_take_eq htake₁ hci
          rw [List.take_append_of_le_length le_rfl, List.take_length] at h1
          exact h1
        refine ⟨⟨a.drop c.length, by
          have htd := List.take_append_drop c.length a
          rwa [hc_take] at htd⟩, ?_⟩
        intro hEq
        have := congrArg List.length hEq
        omega
    · rcases lt_trichotomy i j with hij | rfl | hji
      · right
        have hic : i < c.length := lt_trans hij hc
        refine ⟨i, ha, hic, ?_, ?_⟩
        · exact htake₁.trans (take_eq_of_take_eq htake₂ (le_of_lt hij))
        · have heq := getElem_eq_of_take_eq htake₂ hij hb hic
          rw [← heq]
          exact hlt₁
      · right
        exact ⟨i, ha, hc, htake₁.trans htake₂, lt_trans hlt₁ hlt₂⟩
      · right
        have hja : j < a.length := lt_trans hji ha
        refine ⟨j, hja, hc, ?_, ?_⟩
        · exact (take_eq_of_take_eq htake₁ (le_of_lt hji)).trans htake₂
        · have heq := getElem_eq_of_take_eq htake₁ hji hja hb'
          rw [heq]
          exact hlt₂

private lemma inTree_of_prefix {d r : ℕ} {a b : List ℕ}
    (hpref : List.IsPrefix a b) (hb : InTree d r b) : InTree d r a := by
  obtain ⟨l, rfl⟩ := hpref
  obtain ⟨c, hc⟩ := hb
  refine ⟨c, fun S hS hne hlt => ?_⟩
  have hSub : S ⊆ Finset.Icc 1 (a ++ l).length := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hS hx)
    exact Finset.mem_Icc.mpr ⟨hx'.1, le_trans hx'.2 (by simp)⟩
  have hmin_mem : S.min' hne ∈ Finset.Icc 1 a.length := hS (Finset.min'_mem S hne)
  have hmin_pos : 1 ≤ S.min' hne := (Finset.mem_Icc.mp hmin_mem).1
  have hmin_le : S.min' hne ≤ a.length := (Finset.mem_Icc.mp hmin_mem).2
  have hidx : S.min' hne - 1 < a.length := by omega
  have hidx2 : S.min' hne - 1 < (a ++ l).length := by simp only [List.length_append]; omega
  have hget : (a ++ l).getD (S.min' hne - 1) 0 = a.getD (S.min' hne - 1) 0 := by
    rw [List.getD_eq_getElem _ _ hidx2, List.getD_eq_getElem _ _ hidx,
      List.getElem_append_left hidx]
  exact hc S hSub hne (by rwa [hget])

private lemma no_infinite_branch_one (r : ℕ) :
    ∀ f : ℕ → ℕ, ∃ k : ℕ, ¬ InTree 1 r (List.ofFn fun i : Fin k => f i.val) := by
  induction r with
  | zero =>
    intro f
    refine ⟨0, ?_⟩
    rintro ⟨c, _⟩
    exact Fin.elim0 (c ∅)
  | succ r ih =>
    intro f
    let L : ℕ → ℕ := fun off => Classical.choose (ih (fun i => f (off + i)))
    have hL : ∀ off : ℕ, ¬ InTree 1 r (List.ofFn fun i : Fin (L off) => f (off + i.val)) :=
      fun off => Classical.choose_spec (ih (fun i => f (off + i)))
    let t : ℕ → ℕ := Nat.rec 1 (fun _ prev => prev + max 1 (L prev))
    have ht0 : t 0 = 1 := rfl
    have ht_step : ∀ j : ℕ, t (j + 1) = t j + max 1 (L (t j)) := fun _ => rfl
    have ht_lt : ∀ j : ℕ, t j < t (j + 1) := by
      intro j
      rw [ht_step]
      have : 1 ≤ max 1 (L (t j)) := le_max_left _ _
      omega
    have ht_mono : StrictMono t := strictMono_nat_of_lt_succ ht_lt
    have ht_ge1 : ∀ j : ℕ, 1 ≤ t j := by
      intro j
      calc 1 = t 0 := ht0.symm
      _ ≤ t j := ht_mono.monotone (Nat.zero_le j)
    let M : ℕ := f 0
    refine ⟨t M, ?_⟩
    rintro ⟨c, hc⟩
    let col₀ : Fin (r + 1) := c {1}
    have hblock : ∀ j : Fin M,
        ∃ x ∈ Finset.Icc (t j.val + 1) (t (j.val + 1)), c {x} = col₀ := by
      intro j
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨t j.val + 1, Finset.mem_Icc.mpr ⟨le_rfl, ht_lt j.val⟩, Fin.ext (by omega)⟩
      · by_contra hno
        push Not at hno
        have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
        let shrink : Fin (r + 1) → Fin r := fun col =>
          if h : col.val < col₀.val then ⟨col.val, by omega⟩ else ⟨col.val - 1, by omega⟩
        have hshrink_inj : ∀ col₁ col₂ : Fin (r + 1),
            col₁ ≠ col₀ → col₂ ≠ col₀ → shrink col₁ = shrink col₂ → col₁ = col₂ := by
          intro col₁ col₂ h1 h2 heq
          have h1v : col₁.val ≠ col₀.val := fun h => h1 (Fin.ext h)
          have h2v : col₂.val ≠ col₀.val := fun h => h2 (Fin.ext h)
          apply Fin.ext
          have heqv := congrArg Fin.val heq
          dsimp only [shrink] at heqv
          split_ifs at heqv <;> dsimp only at heqv <;> omega
        apply hL (t j.val)
        refine ⟨fun A => shrink (c (A.image (· + t j.val))), ?_⟩
        intro S' hS' hne' hlt'
        rw [List.length_ofFn] at hS'
        let S : Finset ℕ := S'.image (· + t j.val)
        have hne : S.Nonempty := hne'.image _
        have hSub_block : S ⊆ Finset.Icc (t j.val + 1) (t (j.val + 1)) := by
          intro y hy
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
          have hu' := Finset.mem_Icc.mp (hS' hu)
          have hLj : L (t j.val) ≤ max 1 (L (t j.val)) := le_max_right _ _
          rw [Finset.mem_Icc, ht_step]
          omega
        have hSub : S ⊆ Finset.Icc 1 (List.ofFn fun i : Fin (t M) => f i.val).length := by
          rw [List.length_ofFn]
          intro y hy
          have hy' := Finset.mem_Icc.mp (hSub_block hy)
          have hleM : t (j.val + 1) ≤ t M := ht_mono.monotone j.isLt
          have h1 : 1 ≤ t j.val := ht_ge1 j.val
          exact Finset.mem_Icc.mpr ⟨by omega, le_trans hy'.2 hleM⟩
        have hmin_eq : S.min' hne = S'.min' hne' + t j.val := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem S' hne'))
          · rw [Finset.le_min'_iff]
            intro y hy
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
            exact Nat.add_le_add_right (Finset.min'_le S' u hu) _
        have hcard_eq : S.card = S'.card :=
          Finset.card_image_of_injective S' (add_left_injective (t j.val))
        have hm' : S'.min' hne' ∈ Finset.Icc 1 (L (t j.val)) := hS' (Finset.min'_mem S' hne')
        have hm'_lo : 1 ≤ S'.min' hne' := (Finset.mem_Icc.mp hm').1
        have hm'_hi : S'.min' hne' ≤ L (t j.val) := (Finset.mem_Icc.mp hm').2
        have hleM : t (j.val + 1) ≤ t M := ht_mono.monotone j.isLt
        have hLj : L (t j.val) ≤ max 1 (L (t j.val)) := le_max_right _ _
        have hidx1 : S'.min' hne' - 1 < L (t j.val) := by omega
        have hidx2 : S.min' hne - 1 < t M := by
          rw [hmin_eq, ht_step] at *
          omega
        have hget1 : (List.ofFn fun i : Fin (L (t j.val)) => f (t j.val + i.val)).getD
            (S'.min' hne' - 1) 0 = f (t j.val + (S'.min' hne' - 1)) := by
          rw [List.getD_eq_getElem _ _ (by simpa using hidx1), List.getElem_ofFn]
        have hget2 : (List.ofFn fun i : Fin (t M) => f i.val).getD
            (S.min' hne - 1) 0 = f (t j.val + (S'.min' hne' - 1)) := by
          rw [List.getD_eq_getElem _ _ (by simpa using hidx2), List.getElem_ofFn]
          congr 1
          dsimp only
          rw [hmin_eq]
          omega
        have hlt : (List.ofFn fun i : Fin (t M) => f i.val).getD (S.min' hne - 1) 0 < S.card := by
          rw [hget2, hcard_eq]
          rwa [hget1] at hlt'
        obtain ⟨A, B, hAS, hBS, hA1, hB1, hcAB⟩ := hc S hSub hne hlt
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA1
        obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hB1
        have hxS : x ∈ S := hAS (Finset.mem_singleton_self x)
        have hyS : y ∈ S := hBS (Finset.mem_singleton_self y)
        obtain ⟨u, huS', rfl⟩ := Finset.mem_image.mp hxS
        obtain ⟨v, hvS', rfl⟩ := Finset.mem_image.mp hyS
        refine ⟨{u}, {v}, Finset.singleton_subset_iff.mpr huS',
          Finset.singleton_subset_iff.mpr hvS', Finset.card_singleton u,
          Finset.card_singleton v, ?_⟩
        intro hsh
        apply hcAB
        have h1ne : c {u + t j.val} ≠ col₀ := hno _ (hSub_block hxS)
        have h2ne : c {v + t j.val} ≠ col₀ := hno _ (hSub_block hyS)
        simpa [Finset.image_singleton] using hshrink_inj _ _ h1ne h2ne (by simpa [Finset.image_singleton] using hsh)
    let x : Fin M → ℕ := fun j => Classical.choose (hblock j)
    have hx_mem : ∀ j : Fin M, x j ∈ Finset.Icc (t j.val + 1) (t (j.val + 1)) :=
      fun j => (Classical.choose_spec (hblock j)).1
    have hx_col : ∀ j : Fin M, c {x j} = col₀ :=
      fun j => (Classical.choose_spec (hblock j)).2
    have hx_inj : Function.Injective x := by
      intro j₁ j₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have h1 := (Finset.mem_Icc.mp (hx_mem j₁)).2
        have h2 := (Finset.mem_Icc.mp (hx_mem j₂)).1
        have h3 : t (j₁.val + 1) ≤ t j₂.val := ht_mono.monotone hlt
        omega
      · have h1 := (Finset.mem_Icc.mp (hx_mem j₂)).2
        have h2 := (Finset.mem_Icc.mp (hx_mem j₁)).1
        have h3 : t (j₂.val + 1) ≤ t j₁.val := ht_mono.monotone hgt
        omega
    let S : Finset ℕ := insert 1 (Finset.univ.image x)
    have h1_not_mem : (1 : ℕ) ∉ Finset.univ.image x := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have hlo := (Finset.mem_Icc.mp (hx_mem j)).1
      have hge := ht_ge1 j.val
      omega
    have hne : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    have hSub : S ⊆ Finset.Icc 1 (List.ofFn fun i : Fin (t M) => f i.val).length := by
      rw [List.length_ofFn]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_Icc.mpr ⟨le_rfl, ht_ge1 M⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy'
        have hmem := Finset.mem_Icc.mp (hx_mem j)
        have hge := ht_ge1 j.val
        have hle := ht_mono.monotone j.isLt
        exact Finset.mem_Icc.mpr ⟨by omega, le_trans hmem.2 hle⟩
    have hmin : S.min' hne = 1 := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
      · rw [Finset.le_min'_iff]
        intro y hy
        exact (Finset.mem_Icc.mp (hSub hy)).1
    have hcard : S.card = M + 1 := by
      rw [Finset.card_insert_of_notMem h1_not_mem, Finset.card_image_of_injective _ hx_inj,
        Finset.card_fin]
    have hlt : (List.ofFn fun i : Fin (t M) => f i.val).getD (S.min' hne - 1) 0 < S.card := by
      rw [hmin, hcard]
      have h0 : 0 < t M := ht_ge1 M
      have hget : (List.ofFn fun i : Fin (t M) => f i.val).getD 0 0 = M := by
        rw [List.getD_eq_getElem _ _ (by simpa using h0), List.getElem_ofFn]
      rw [show 1 - 1 = 0 by decide, hget]
      omega
    obtain ⟨A, B, hAS, hBS, hA1, hB1, hcAB⟩ := hc S hSub hne hlt
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hA1
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hB1
    have hcol : ∀ w ∈ S, c {w} = col₀ := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · rfl
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw'
        exact hx_col j
    exact hcAB ((hcol u (hAS (Finset.mem_singleton_self u))).trans
      (hcol v (hBS (Finset.mem_singleton_self v))).symm)

private lemma exists_next_prefix (s : ℕ → List ℕ) (hdec : ∀ n, KBList (s (n + 1)) (s n))
    (p : List ℕ) (N : ℕ) (hN : ∀ n ≥ N, List.IsPrefix p (s n)) :
    ∃ (x : ℕ) (N' : ℕ), ∀ n ≥ N', List.IsPrefix (p ++ [x]) (s n) := by
  have hlen : ∀ n ≥ N + 1, p.length < (s n).length := by
    intro n hn
    obtain ⟨l, hl⟩ := hN n (by omega)
    by_contra hle
    have hl0 : l.length = 0 := by
      have := congrArg List.length hl
      simp only [List.length_append] at this
      omega
    have hsp : s n = p := by
      rw [← hl, List.eq_nil_of_length_eq_zero hl0, List.append_nil]
    have hprev : List.IsPrefix p (s (n - 1)) := hN (n - 1) (by omega)
    have hkb : KBList (s n) (s (n - 1)) := by
      have : n - 1 + 1 = n := by omega
      rw [← this]
      exact hdec (n - 1)
    rw [hsp] at hkb
    by_cases heq : p = s (n - 1)
    · rw [← heq] at hkb
      exact KBList_irrefl p hkb
    · exact KBList_irrefl p (KBList_trans hkb (Or.inl ⟨hprev, heq⟩))
  let g : ℕ → ℕ := fun m => (s (N + 1 + m))[p.length]'(hlen (N + 1 + m) (by omega))
  have hg_anti : ∀ m : ℕ, g (m + 1) ≤ g m := by
    intro m
    have hkb : KBList (s (N + 1 + m + 1)) (s (N + 1 + m)) := hdec (N + 1 + m)
    obtain ⟨l₁, hl₁⟩ := hN (N + 1 + m + 1) (by omega)
    obtain ⟨l₂, hl₂⟩ := hN (N + 1 + m) (by omega)
    have hha : p.length < (s (N + 1 + m + 1)).length := hlen (N + 1 + m + 1) (by omega)
    have hhb : p.length < (s (N + 1 + m)).length := hlen (N + 1 + m) (by omega)
    change (s (N + 1 + m + 1))[p.length]'hha ≤ (s (N + 1 + m))[p.length]'hhb
    rcases hkb with ⟨⟨l, hl⟩, _⟩ | ⟨i, ha, hb, htake, hlt⟩
    · have : (s (N + 1 + m + 1))[p.length]'hha = (s (N + 1 + m))[p.length]'hhb := by
        simp [← hl, List.getElem_append_left hhb]
      exact le_of_eq this
    · have hpi : p.length ≤ i := by
        by_contra hip
        have hip' : i < p.length := lt_of_not_ge hip
        have heq1 : (s (N + 1 + m + 1))[i]'ha = p[i]'hip' := by
          simp [← hl₁, List.getElem_append_left hip']
        have heq2 : (s (N + 1 + m))[i]'hb = p[i]'hip' := by
          simp [← hl₂, List.getElem_append_left hip']
        rw [heq1, heq2] at hlt
        exact lt_irrefl _ hlt
      rcases eq_or_lt_of_le hpi with rfl | hlt'
      · exact le_of_lt hlt
      · exact le_of_eq (getElem_eq_of_take_eq htake hlt' hha hhb)
  have hg_antitone : Antitone g := antitone_nat_of_succ_le hg_anti
  let S : Set ℕ := Set.range g
  have hS : S.Nonempty := ⟨g 0, 0, rfl⟩
  let x := WellFounded.min Nat.lt_wfRel.wf S hS
  have hx_mem : x ∈ S := WellFounded.min_mem Nat.lt_wfRel.wf S hS
  obtain ⟨m₀, hm₀⟩ := hx_mem
  refine ⟨x, N + 1 + m₀, fun n hn => ?_⟩
  obtain ⟨l, hl⟩ := hN n (by omega)
  have hhn : p.length < (s n).length := hlen n (by omega)
  have hgn : (s n)[p.length]'hhn = x := by
    have hge : n = N + 1 + (n - (N + 1)) := by omega
    have hle1 : g (n - (N + 1)) ≤ x := by
      rw [← hm₀]
      exact hg_antitone (by omega)
    have hle2 : x ≤ g (n - (N + 1)) :=
      not_lt.mp (WellFounded.not_lt_min Nat.lt_wfRel.wf S (⟨n - (N + 1), rfl⟩ : g (n - (N + 1)) ∈ S))
    have hgx : g (n - (N + 1)) = x := le_antisymm hle1 hle2
    have hget_eq : (s n)[p.length]'hhn = g (n - (N + 1)) := by
      dsimp only [g]
      congr 1
      exact congrArg s hge
    exact hget_eq.trans hgx
  cases l with
  | nil =>
    have := congrArg List.length hl
    simp only [List.append_nil] at this
    omega
  | cons y ys =>
    have hy : y = x := by
      have : (s n)[p.length]'hhn = y := by
        simp [← hl]
      exact this.symm.trans hgn
    refine ⟨ys, ?_⟩
    rw [← hy, List.append_assoc, List.singleton_append]
    exact hl

private lemma wellFounded_KB_one (r : ℕ) : WellFounded (KB 1 r) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨s, hs⟩ => ?_⟩
  have hdec : ∀ n, KBList (s (n + 1)).1 (s n).1 := hs
  let step : ∀ (p : List ℕ) (N : ℕ), (∀ n ≥ N, List.IsPrefix p (s n).1) →
      { q : ℕ × ℕ // ∀ n ≥ q.2, List.IsPrefix (p ++ [q.1]) (s n).1 } := fun p N hN =>
    let hex := exists_next_prefix (fun n => (s n).1) hdec p N hN
    ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)),
      Classical.choose_spec (Classical.choose_spec hex)⟩
  let build : (k : ℕ) → { t : List ℕ × ℕ // t.1.length = k ∧ ∀ n ≥ t.2, List.IsPrefix t.1 (s n).1 } :=
    Nat.rec ⟨([], 0), rfl, fun _ _ => List.nil_prefix⟩
      (fun _ prev =>
        let nxt := step prev.1.1 prev.1.2 prev.2.2
        ⟨(prev.1.1 ++ [nxt.1.1], nxt.1.2), by simp [prev.2.1], nxt.2⟩)
  have hprefix_build : ∀ k : ℕ, List.IsPrefix (build k).1.1 (build (k + 1)).1.1 := by
    intro k
    exact ⟨[(step (build k).1.1 (build k).1.2 (build k).2.2).1.1], rfl⟩
  let f : ℕ → ℕ := fun i =>
    (build (i + 1)).1.1[i]'(by rw [(build (i + 1)).2.1]; omega)
  have hbuild_eq : ∀ k : ℕ, (build k).1.1 = List.ofFn fun i : Fin k => f i.val := by
    intro k
    induction k with
    | zero =>
      exact List.eq_nil_of_length_eq_zero (build 0).2.1
    | succ k ih =>
      apply List.ext_getElem
      · rw [(build (k + 1)).2.1, List.length_ofFn]
      · intro j hj1 hj2
        rw [List.getElem_ofFn]
        have hj_lt : j < k + 1 := by rw [(build (k + 1)).2.1] at hj1; exact hj1
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hjk | rfl
        · obtain ⟨x, hx⟩ := hprefix_build k
          have h1 : (build (k + 1)).1.1[j]'hj1 = (build k).1.1[j]'(by rw [(build k).2.1]; exact hjk) := by
            simp [← hx, List.getElem_append_left (by rw [(build k).2.1]; exact hjk)]
          rw [h1]
          have h2 := congrArg (fun l : List ℕ => l.getD j 0) ih
          have hjb : j < (build k).1.1.length := by rw [(build k).2.1]; exact hjk
          have hjf : j < (List.ofFn fun i : Fin k => f i.val).length := by rw [List.length_ofFn]; exact hjk
          rw [List.getD_eq_getElem _ _ hjb, List.getD_eq_getElem _ _ hjf, List.getElem_ofFn] at h2
          exact h2
        · rfl
  obtain ⟨k, hk⟩ := no_infinite_branch_one r f
  apply hk
  rw [← hbuild_eq k]
  exact inTree_of_prefix ((build k).2.2 (build k).1.2 le_rfl) (s (build k).1.2).2

private instance instIsWellOrderKB (r : ℕ) : IsWellOrder (Tree 1 r) (KB 1 r) where
  wf := wellFounded_KB_one r
  trichotomous a b h1 h2 := by
    rcases KBList_trichotomous a.1 b.1 with h | h | h
    · exact absurd h h1
    · exact Subtype.ext h
    · exact absurd h h2

private lemma kbType_eq_ordinal_type (r : ℕ) :
    kbType 1 r = Ordinal.type (KB 1 r) := by
  unfold kbType
  have hset : {o : Ordinal.{0} |
      Nonempty (RelIso (KB 1 r) ((· < ·) : o.ToType → o.ToType → Prop))} =
      {Ordinal.type (KB 1 r)} := by
    ext o
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [← Ordinal.type_eq, Ordinal.type_toType]
    exact eq_comm
  rw [hset, csInf_singleton]

private lemma inTree_prepend_two (tag : ℕ) (htag : tag = 1 ∨ tag = 2)
    (t : Tree 1 2) : InTree 1 3 (2 :: tag :: t.1) := by
  obtain ⟨c, hc⟩ := t.2
  let c' : Finset ℕ → Fin 3 := fun A =>
    if h : A.Nonempty then
      if A.min' h ≤ 2 then ⟨2, by decide⟩
      else ⟨(c (A.image (· - 2))).val, by omega⟩
    else ⟨0, by decide⟩
  refine ⟨c', fun S hS hne hlt => ?_⟩
  have hlen : (2 :: tag :: t.1).length = t.1.length + 2 := by simp
  rw [hlen] at hS
  have hm_mem := Finset.mem_Icc.mp (hS (Finset.min'_mem S hne))
  by_cases hm2 : S.min' hne ≤ 2
  · have hcard_gt : ∃ y ∈ S, 3 ≤ y := by
      have hcard_ge : (2 :: tag :: t.1).getD (S.min' hne - 1) 0 < S.card := hlt
      by_contra hno
      push Not at hno
      have hsub2 : S ⊆ {1, 2} := by
        intro y hy
        have hy1 := (Finset.mem_Icc.mp (hS hy)).1
        have hy2 := hno y hy
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hle2 : S.card ≤ 2 := le_trans (Finset.card_le_card hsub2) (by decide)
      by_cases hm1 : S.min' hne = 1
      · rw [hm1] at hcard_ge
        simp only [Nat.sub_self, List.getD_cons_zero] at hcard_ge
        omega
      · have hm2' : S.min' hne = 2 := by omega
        have hsub1 : S ⊆ {2} := by
          intro y hy
          have h1 : 2 ≤ y := hm2' ▸ Finset.min'_le S y hy
          have h2 : y < 3 := hno y hy
          simp only [Finset.mem_singleton]
          omega
        have hle1 : S.card ≤ 1 := le_trans (Finset.card_le_card hsub1) (by decide)
        rw [hm2'] at hcard_ge
        rcases htag with rfl | rfl <;> simp at hcard_ge <;> omega
    obtain ⟨y, hyS, hy3⟩ := hcard_gt
    refine ⟨{S.min' hne}, {y}, Finset.singleton_subset_iff.mpr (Finset.min'_mem S hne),
      Finset.singleton_subset_iff.mpr hyS, Finset.card_singleton _, Finset.card_singleton _, ?_⟩
    have hc1 : (c' {S.min' hne}).val = 2 := by
      simp [c', hm2]
    have hc2 : (c' {y}).val < 2 := by
      have hy_not : ¬ y ≤ 2 := by omega
      simp only [c', Finset.singleton_nonempty, dite_true, Finset.min'_singleton, hy_not, ite_false]
      exact (c _).isLt
    intro heq
    have := congrArg Fin.val heq
    omega
  · let S' : Finset ℕ := S.image (· - 2)
    have hne' : S'.Nonempty := hne.image _
    have hSub' : S' ⊆ Finset.Icc 1 t.1.length := by
      intro u hu
      obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hu
      have hy_hi := (Finset.mem_Icc.mp (hS hyS)).2
      have hy_lo : 3 ≤ y := by
        have := Finset.min'_le S y hyS
        omega
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcard' : S'.card = S.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      dsimp only at hxy
      have hx3 : 3 ≤ x := by have := Finset.min'_le S x hx; omega
      have hy3 : 3 ≤ y := by have := Finset.min'_le S y hy; omega
      omega
    have hmin' : S'.min' hne' = S.min' hne - 2 := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem S hne))
      · rw [Finset.le_min'_iff]
        intro u hu
        obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hu
        exact Nat.sub_le_sub_right (Finset.min'_le S y hyS) 2
    have hget : t.1.getD (S'.min' hne' - 1) 0 = (2 :: tag :: t.1).getD (S.min' hne - 1) 0 := by
      rw [hmin']
      have h3 : 3 ≤ S.min' hne := by omega
      obtain ⟨k, hk⟩ : ∃ k, S.min' hne = k + 3 := ⟨S.min' hne - 3, by omega⟩
      rw [hk]
      simp [show k + 3 - 1 = k + 2 by omega]
    obtain ⟨A', B', hA'S', hB'S', hA'1, hB'1, hcA'B'⟩ := hc S' hSub' hne' (by rw [hget, hcard']; exact hlt)
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hA'1
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hB'1
    obtain ⟨x, hxS, hxu⟩ := Finset.mem_image.mp (hA'S' (Finset.mem_singleton_self u))
    obtain ⟨y, hyS, hyv⟩ := Finset.mem_image.mp (hB'S' (Finset.mem_singleton_self v))
    have hx3 : 3 ≤ x := by have := Finset.min'_le S x hxS; omega
    have hy3 : 3 ≤ y := by have := Finset.min'_le S y hyS; omega
    refine ⟨{x}, {y}, Finset.singleton_subset_iff.mpr hxS,
      Finset.singleton_subset_iff.mpr hyS, Finset.card_singleton x, Finset.card_singleton y, ?_⟩
    intro heq
    apply hcA'B'
    have hx_not : ¬ x ≤ 2 := by omega
    have hy_not : ¬ y ≤ 2 := by omega
    have hval := congrArg Fin.val heq
    simp only [c', Finset.singleton_nonempty, dite_true, Finset.min'_singleton,
      hx_not, hy_not, ite_false, Finset.image_singleton, hxu, hyv] at hval
    exact Fin.ext hval

private lemma KBList_cons_iff (x : ℕ) (a b : List ℕ) :
    KBList (x :: a) (x :: b) ↔ KBList a b := by
  constructor
  · rintro (⟨⟨l, hl⟩, hne⟩ | ⟨i, ha, hb, htake, hlt⟩)
    · left
      refine ⟨⟨l, by simpa using hl⟩, fun h => hne (by rw [h])⟩
    · cases i with
      | zero =>
        simp at hlt
      | succ i =>
        right
        refine ⟨i, by simpa using ha, by simpa using hb, ?_, by simpa using hlt⟩
        simpa [List.take_succ_cons] using htake
  · rintro (⟨⟨l, hl⟩, hne⟩ | ⟨i, ha, hb, htake, hlt⟩)
    · left
      refine ⟨⟨l, by simpa using hl⟩, fun h => hne (by simpa using h)⟩
    · right
      exact ⟨i + 1, by simpa using ha, by simpa using hb,
        by simp [List.take_succ_cons, htake], by simpa using hlt⟩

private def twoCopyEmb :
    RelEmbedding (Sum.Lex (KB 1 2) (KB 1 2)) (KB 1 3) where
  toFun
    | Sum.inl t => ⟨2 :: 1 :: t.1, inTree_prepend_two 1 (Or.inl rfl) t⟩
    | Sum.inr t => ⟨2 :: 2 :: t.1, inTree_prepend_two 2 (Or.inr rfl) t⟩
  inj' := by
    intro x y h
    cases x <;> cases y <;> simp at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact congrArg Sum.inr (Subtype.ext h)
  map_rel_iff' := by
    intro x y
    cases x with
    | inl s =>
      cases y with
      | inl t =>
        rw [Sum.lex_inl_inl]
        change KBList (2 :: 1 :: s.1) (2 :: 1 :: t.1) ↔ KBList s.1 t.1
        rw [KBList_cons_iff, KBList_cons_iff]
      | inr t =>
        constructor
        · intro _
          exact Sum.Lex.sep s t
        · intro _
          change KBList (2 :: 1 :: s.1) (2 :: 2 :: t.1)
          right
          exact ⟨1, by simp, by simp, rfl, by simp⟩
    | inr s =>
      cases y with
      | inl t =>
        constructor
        · intro h
          have hsep : KBList (2 :: 1 :: t.1) (2 :: 2 :: s.1) :=
            Or.inr ⟨1, by simp, by simp, rfl, by simp⟩
          exact False.elim (KBList_irrefl _ (KBList_trans h hsep))
        · intro h
          cases h
      | inr t =>
        rw [Sum.lex_inr_inr]
        change KBList (2 :: 2 :: s.1) (2 :: 2 :: t.1) ↔ KBList s.1 t.1
        rw [KBList_cons_iff, KBList_cons_iff]

end OMA.MO496260Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496260.main) := by
  intro hmain
  have heq : OMA.S_mo_496260.kbType 1 2 = OMA.S_mo_496260.kbType 1 3 :=
    hmain.1 1 2 3 le_rfl le_rfl (by decide)
  rw [OMA.MO496260Proof.kbType_eq_ordinal_type 2,
    OMA.MO496260Proof.kbType_eq_ordinal_type 3] at heq
  have hle : Ordinal.type (OMA.S_mo_496260.KB 1 2) + Ordinal.type (OMA.S_mo_496260.KB 1 2) ≤
      Ordinal.type (OMA.S_mo_496260.KB 1 3) := by
    rw [← Ordinal.type_sum_lex]
    exact OMA.MO496260Proof.twoCopyEmb.ordinal_type_le
  have hne_empty : Nonempty (OMA.S_mo_496260.Tree 1 2) := by
    refine ⟨⟨[], ⟨fun _ => 0, fun S hS hne _ => ?_⟩⟩⟩
    have ⟨h1, h2⟩ := Finset.mem_Icc.mp (hS (Finset.min'_mem S hne))
    simp only [List.length_nil] at h2
    omega
  have hpos : 0 < Ordinal.type (OMA.S_mo_496260.KB 1 2) :=
    pos_iff_ne_zero.mpr (Ordinal.type_ne_zero_iff_nonempty.mpr hne_empty)
  have hlt : Ordinal.type (OMA.S_mo_496260.KB 1 2) <
      Ordinal.type (OMA.S_mo_496260.KB 1 2) + Ordinal.type (OMA.S_mo_496260.KB 1 2) :=
    lt_add_of_pos_right (Ordinal.type (OMA.S_mo_496260.KB 1 2)) hpos
  exact (lt_of_lt_of_le hlt hle).ne heq
