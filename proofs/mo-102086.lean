import OMAStatements.S_mo_102086

import Mathlib

open OMA.S_mo_102086


open Finset
namespace OMA.X_mo_102086

lemma card_fibers {α δ : Type*} [Fintype α] [Fintype δ] [DecidableEq δ]
    (f : α → δ) : Fintype.card α = ∑ i : δ, Fintype.card {x // f x = i} := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm

def profile {ι : Type*} {β : ι → Type*} [Fintype ι]
    (p : ∀ i, β i → Prop) [∀ i, DecidablePred (p i)] (f : ∀ i, β i) : Finset ι :=
  univ.filter fun i => p i (f i)

lemma mem_profile {ι : Type*} {β : ι → Type*} [Fintype ι]
    (p : ∀ i, β i → Prop) [∀ i, DecidablePred (p i)] (f : ∀ i, β i) (i : ι) :
    i ∈ profile p f ↔ p i (f i) := by simp [profile]

noncomputable def profileEquiv {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    (p : ∀ i, β i → Prop) [∀ i, DecidablePred (p i)] (S : Finset ι) :
    {f : ∀ i, β i // profile p f = S} ≃ (∀ i, {x : β i // p i x ↔ i ∈ S}) where
  toFun f i := ⟨f.val i, by rw [← mem_profile p f.val i, f.property]⟩
  invFun g := ⟨fun i => (g i).val, by
    ext i
    exact (mem_profile p _ _).trans (g i).property⟩
  left_inv f := Subtype.ext rfl
  right_inv g := funext fun i => Subtype.ext rfl

lemma card_profile {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] (p : ∀ i, β i → Prop) [∀ i, DecidablePred (p i)]
    (a b : ℕ) (ht : ∀ i, Fintype.card {x : β i // p i x} = a)
    (hf : ∀ i, Fintype.card {x : β i // ¬ p i x} = b) (S : Finset ι) :
    Fintype.card {f : ∀ i, β i // profile p f = S} =
      a ^ S.card * b ^ (Fintype.card ι - S.card) := by
  classical
  have hc (i : ι) : Fintype.card {x : β i // p i x ↔ i ∈ S} = if i ∈ S then a else b := by
    by_cases hi : i ∈ S
    · simpa only [hi, iff_true, if_true] using ht i
    · simpa only [hi, iff_false, if_false] using hf i
  rw [Fintype.card_congr (profileEquiv p S), Fintype.card_pi]
  simp_rw [hc]
  have he : univ.filter (· ∉ S) = Sᶜ := by ext i; simp
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, he]
  simp [Finset.card_compl]

lemma card_count {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] (p : ∀ i, β i → Prop) [∀ i, DecidablePred (p i)]
    (a b k : ℕ) (ht : ∀ i, Fintype.card {x : β i // p i x} = a)
    (hf : ∀ i, Fintype.card {x : β i // ¬ p i x} = b) :
    Fintype.card {f : ∀ i, β i // (profile p f).card = k} =
      (Fintype.card ι).choose k * a ^ k * b ^ (Fintype.card ι - k) := by
  classical
  let E := {f : ∀ i, β i // (profile p f).card = k}
  let M := {S : Finset ι // S.card = k}
  let g : E → M := fun f => ⟨profile p f.val, f.property⟩
  have hc (S : M) : Fintype.card {f : E // g f = S} =
      a ^ k * b ^ (Fintype.card ι - k) := by
    let e : {f : E // g f = S} ≃ {f : ∀ i, β i // profile p f = S.val} :=
      { toFun := fun f => ⟨f.val.val, congrArg Subtype.val f.property⟩
        invFun := fun f => ⟨⟨f.val, (congrArg Finset.card f.property).trans S.property⟩,
          Subtype.ext f.property⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    rw [Fintype.card_congr e, card_profile p a b ht hf, S.property]
  change Fintype.card E = _
  rw [card_fibers g]
  simp_rw [hc]
  simp [M, Fintype.card_finset_len, mul_assoc]

lemma card_singular {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    Fintype.card {y : α // y = x} = 1 := by
  rw [Fintype.card_subtype, ← Fintype.existsUnique_iff_card_one]
  exact ⟨x, rfl, fun _ h => h⟩

lemma card_avoids_one {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    Fintype.card {y : α // y ≠ x} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl, card_singular]

lemma hamming_eq_profile {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    hammingDist y x = (profile (fun i a => a ≠ x i) y).card := rfl

lemma card_shell_general {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (x : ι → α) (k : ℕ) :
    Fintype.card {y : ι → α // hammingDist y x = k} =
      (Fintype.card ι).choose k * (Fintype.card α - 1) ^ k := by
  have h := card_count (fun i a => a ≠ x i) (Fintype.card α - 1) 1 k
    (fun i => card_avoids_one (x i)) (fun i => by simpa using card_singular (x i))
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun y => by rw [hamming_eq_profile x y])]
  simpa only [one_pow, mul_one] using h

end OMA.X_mo_102086

namespace OMA.X_mo_102086

abbrev matching {ι α : Type*} [Fintype ι] [DecidableEq α] (x f : ι → α) : Finset ι :=
  profile (fun i u => u = x i) f

lemma not_second_of_first {ι α : Type*} [Fintype ι] [DecidableEq α]
    (x y w : ι → α) (hne : ∀ i, x i ≠ y i) {S : Finset ι}
    (hw : matching x w = S) {i : ι} (hi : i ∈ S) : w i ≠ y i := by
  have h : w i = x i := (mem_profile _ _ _).mp (hw.symm ▸ hi)
  exact h ▸ hne i

lemma second_count_compl {ι α : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (x y w : ι → α) (hne : ∀ i, x i ≠ y i) (S : Finset ι)
    (hw : matching x w = S) :
    (matching y w).card =
      (matching (fun i : {i // i ∉ S} => y i.val) (fun i => w i.val)).card := by
  have h (i : ι) (hi : i ∈ matching y w) : i ∉ S := by
    intro hS
    exact (not_second_of_first x y w hne hw hS) ((mem_profile _ _ _).mp hi)
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun i => ⟨⟨i.val, h i.val i.property⟩, (mem_profile _ _ _).mpr
        ((mem_profile _ _ _).mp i.property)⟩
      invFun := fun i => ⟨i.val.val, (mem_profile _ _ _).mpr
        ((mem_profile _ _ _).mp i.property)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }

noncomputable def matchFiber {ι α : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (x y : ι → α) (hne : ∀ i, x i ≠ y i) (S : Finset ι) (j : ℕ) :
    {w : ι → α // matching x w = S ∧ (matching y w).card = j} ≃
      {g : (i : {i // i ∉ S}) → {u : α // u ≠ x i.val} //
        (profile (fun i u => u.val = y i.val) g).card = j} := by
  let cut (w : ι → α) (hw : matching x w = S) (i : {i // i ∉ S}) :
      {u : α // u ≠ x i.val} :=
    ⟨w i.val, by
      intro h
      have hm : i.val ∈ matching x w := (mem_profile _ _ _).mpr h
      rw [hw] at hm
      exact i.property hm⟩
  let fill (g : (i : {i // i ∉ S}) → {u : α // u ≠ x i.val}) (i : ι) : α :=
    if h : i ∈ S then x i else (g ⟨i, h⟩).val
  have hcut (w : ι → α) (hw : matching x w = S) :
      (profile (fun i u => u.val = y i.val) (cut w hw)).card = (matching y w).card := by
    exact (second_count_compl x y w hne S hw).symm
  have hfill (g : (i : {i // i ∉ S}) → {u : α // u ≠ x i.val}) : matching x (fill g) = S := by
    ext i
    rw [mem_profile]
    by_cases hi : i ∈ S
    · simp [fill, hi]
    · simp [fill, hi, (g ⟨i, hi⟩).property]
  have hcutfill (g : (i : {i // i ∉ S}) → {u : α // u ≠ x i.val}) :
      cut (fill g) (hfill g) = g := by
    funext i
    apply Subtype.ext
    simp [cut, fill, i.property]
  refine
    { toFun := fun w => ⟨cut w.val w.property.1, (hcut w.val w.property.1).trans w.property.2⟩
      invFun := fun g => ⟨fill g.val, hfill _, ?_⟩
      left_inv := ?_
      right_inv := fun g => Subtype.ext (hcutfill g.val) }
  · rw [← hcut _ (hfill _), hcutfill]
    exact g.property
  · intro w
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · have hw : w.val i = x i := (mem_profile _ _ _).mp (w.property.1.symm ▸ hi)
      simp [fill, hi, hw]
    · simp [fill, cut, hi]

lemma card_match_pair {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (x y : ι → α) (hne : ∀ i, x i ≠ y i) (k j : ℕ) :
    Fintype.card {w : ι → α // (matching x w).card = k ∧ (matching y w).card = j} =
      (Fintype.card ι).choose k * (Fintype.card ι - k).choose j *
        (Fintype.card α - 2) ^ (Fintype.card ι - k - j) := by
  classical
  let E := {w : ι → α // (matching x w).card = k ∧ (matching y w).card = j}
  let M := {S : Finset ι // S.card = k}
  let g : E → M := fun w => ⟨matching x w.val, w.property.1⟩
  have hc (S : M) : Fintype.card {w : E // g w = S} =
      (Fintype.card ι - k).choose j * (Fintype.card α - 2) ^ (Fintype.card ι - k - j) := by
    let e : {w : E // g w = S} ≃ {w : ι → α //
        matching x w = S.val ∧ (matching y w).card = j} :=
      { toFun := fun w => ⟨w.val.val, congrArg Subtype.val w.property, w.val.property.2⟩
        invFun := fun w => ⟨⟨w.val, (congrArg Finset.card w.property.1).trans S.property,
          w.property.2⟩, Subtype.ext w.property.1⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    rw [Fintype.card_congr (e.trans (matchFiber x y hne S.val j))]
    let ι' := {i : ι // i ∉ S.val}
    change Fintype.card {u : (i : ι') → {v : α // v ≠ x i.val} //
        (profile (fun i v => v.val = y i.val) u).card = j} = _
    have hι : Fintype.card ι' = Fintype.card ι - k := by
      change Fintype.card {i : ι // i ∉ S.val} = _
      rw [Fintype.card_subtype_compl, Fintype.card_coe, S.property]
    have pcard (i : ι') : Fintype.card {u : {v : α // v ≠ x i.val} // u.val = y i.val} = 1 := by
      let yi : {v : α // v ≠ x i.val} := ⟨y i.val, (hne i.val).symm⟩
      have hEq (u : {v : α // v ≠ x i.val}) : u.val = y i.val ↔ u = yi :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      rw [Fintype.card_congr (Equiv.subtypeEquivRight hEq), card_singular]
    have ncard (i : ι') : Fintype.card {u : {v : α // v ≠ x i.val} // u.val ≠ y i.val} =
        Fintype.card α - 2 := by
      rw [Fintype.card_subtype_compl, pcard, card_avoids_one]
      omega
    rw [card_count (fun (i : ι') (v : {u : α // u ≠ x i.val}) => v.val = y i.val) 1 (Fintype.card α - 2) j pcard ncard, hι]
    simp
  change Fintype.card E = _
  rw [card_fibers g]
  simp_rw [hc]
  simp [M, Fintype.card_finset_len, mul_assoc]

lemma match_card_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (x y w : ι → α) (hne : ∀ i, x i ≠ y i) :
    (matching x w).card + (matching y w).card ≤ Fintype.card ι := by
  have h : Disjoint (matching x w) (matching y w) := by
    rw [Finset.disjoint_left]
    intro i hx hy
    exact hne i (((mem_profile _ _ _).mp hx).symm.trans ((mem_profile _ _ _).mp hy))
  rw [← Finset.card_union_of_disjoint h]
  exact Finset.card_le_univ _

end OMA.X_mo_102086

namespace OMA.X_mo_102086

def ballFormula (q n r : ℕ) : ℕ :=
  ∑ d ∈ range (min n r + 1), n.choose d * (q - 1) ^ d

lemma card_ball_general {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (x : ι → α) (r : ℕ) :
    Fintype.card {w : ι → α // hammingDist w x ≤ r} =
      ballFormula (Fintype.card α) (Fintype.card ι) r := by
  let E := {w : ι → α // hammingDist w x ≤ r}
  let k := min (Fintype.card ι) r + 1
  let g (w : E) : Fin k := ⟨hammingDist w.val x, Nat.lt_succ_of_le
    (le_min hammingDist_le_card_fintype w.property)⟩
  have hc (i : Fin k) : Fintype.card {w : E // g w = i} =
      (Fintype.card ι).choose i * (Fintype.card α - 1) ^ (i : ℕ) := by
    have hi : (i : ℕ) ≤ r := (Nat.le_of_lt_succ i.isLt).trans (min_le_right _ _)
    let e : {w : E // g w = i} ≃ {w : ι → α // hammingDist w x = (i : ℕ)} :=
      { toFun := fun w => ⟨w.val.val, congrArg Fin.val w.property⟩
        invFun := fun w => ⟨⟨w.val, w.property.le.trans hi⟩, Fin.ext w.property⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    rw [Fintype.card_congr e, card_shell_general]
  change Fintype.card E = _
  rw [card_fibers g]
  simp_rw [hc]
  exact Fin.sum_univ_eq_sum_range (fun i => (Fintype.card ι).choose i *
    (Fintype.card α - 1) ^ i) k

lemma card_subtype_split {ι : Type*} [Fintype ι]
    (p q : ι → Prop) [DecidablePred p] [DecidablePred q] :
    Fintype.card {i // p i} = Fintype.card {j : {i // q i} // p j.val} +
      Fintype.card {j : {i // ¬ q i} // p j.val} := by
  let swap (r : ι → Prop) :
      {j : {i // p i} // r j.val} ≃ {j : {i // r i} // p j.val} :=
    { toFun := fun ⟨⟨i, hp⟩, hr⟩ => ⟨⟨i, hr⟩, hp⟩
      invFun := fun ⟨⟨i, hr⟩, hp⟩ => ⟨⟨i, hp⟩, hr⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr (Equiv.sumCompl (fun j : {i // p i} => q j.val)).symm,
    Fintype.card_sum, Fintype.card_congr (swap q), Fintype.card_congr (swap (fun i => ¬ q i))]

noncomputable def splitWord {ι α : Type*} (p : ι → Prop) [DecidablePred p] :
    (ι → α) ≃ (({i // p i} → α) × ({i // ¬ p i} → α)) where
  toFun f := (fun i => f i.val, fun i => f i.val)
  invFun gh i := if hi : p i then gh.1 ⟨i, hi⟩ else gh.2 ⟨i, hi⟩
  left_inv f := funext fun i => by by_cases h : p i <;> simp [h]
  right_inv gh := Prod.ext (funext fun i => dif_pos i.property) (funext fun i => dif_neg i.property)

lemma dist_as_count {ι α : Type*} [Fintype ι] [DecidableEq α] (x w : ι → α) :
    hammingDist w x = Fintype.card {i // w i ≠ x i} := (Fintype.card_subtype _).symm

lemma dist_split {ι α : Type*} [Fintype ι] [DecidableEq α] (p : ι → Prop) [DecidablePred p]
    (x w : ι → α) : hammingDist w x =
      hammingDist ((splitWord p) w).1 ((splitWord p) x).1 +
        hammingDist ((splitWord p) w).2 ((splitWord p) x).2 := by
  simp only [dist_as_count]
  exact card_subtype_split (fun i => w i ≠ x i) p

lemma dist_sub_matching {ι α : Type*} [Fintype ι] [DecidableEq α] (x w : ι → α) :
    hammingDist w x = Fintype.card ι - (matching x w).card := by
  rw [dist_as_count, Fintype.card_subtype_compl, Fintype.card_subtype]
  rfl

lemma diff_remainder (d i j c r : ℕ) :
    (d - i + c ≤ r ∧ d - j + c ≤ r) ↔ c + (d - min i j) ≤ r := by
  omega

lemma sum_pair_range (d : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ v : Σ i : Fin (d + 1), Fin (d - (i : ℕ) + 1), f v.1 v.2 =
      ∑ i ∈ range (d + 1), ∑ j ∈ range (d - i + 1), f i j := by
  rw [Fintype.sum_sigma]
  have hs (i : Fin (d + 1)) :
      (∑ j : Fin (d - (i : ℕ) + 1), f i j) =
        ∑ j ∈ range (d - (i : ℕ) + 1), f i j :=
    Fin.sum_univ_eq_sum_range (f i) _
  simp_rw [hs]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (d - i + 1), f i j) (d + 1)

lemma card_intersection_product {D C α : Type*} [Fintype D] [Fintype C] [Fintype α]
    [DecidableEq D] [DecidableEq C] [DecidableEq α]
    (x y : D → α) (hne : ∀ i, x i ≠ y i) (a : C → α) (r : ℕ) :
    let d := Fintype.card D
    Fintype.card {w : (D → α) × (C → α) //
      hammingDist w.2 a + (d - min (matching x w.1).card (matching y w.1).card) ≤ r} =
      ∑ i ∈ range (d + 1), ∑ j ∈ range (d - i + 1),
        if d - min i j ≤ r then
          d.choose i * (d - i).choose j * (Fintype.card α - 2) ^ (d - i - j) *
            ballFormula (Fintype.card α) (Fintype.card C) (r - (d - min i j))
        else 0 := by
  let d := Fintype.card D
  let E := {w : (D → α) × (C → α) //
    hammingDist w.2 a + (d - min (matching x w.1).card (matching y w.1).card) ≤ r}
  let K := Σ i : Fin (d + 1), Fin (d - (i : ℕ) + 1)
  let label (w : E) : K :=
    ⟨⟨(matching x w.val.1).card, by have := match_card_le x y w.val.1 hne; omega⟩,
      ⟨(matching y w.val.1).card, by
        change (matching y w.val.1).card < d - (matching x w.val.1).card + 1
        have hh : (matching x w.val.1).card + (matching y w.val.1).card ≤ d :=
          match_card_le x y w.val.1 hne
        omega⟩⟩
  let F (i j : ℕ) :=
    if d - min i j ≤ r then
      d.choose i * (d - i).choose j * (Fintype.card α - 2) ^ (d - i - j) *
        ballFormula (Fintype.card α) (Fintype.card C) (r - (d - min i j))
    else 0
  have hs (ij : K) : Fintype.card {w : E // label w = ij} = F ij.1 ij.2 := by
    let i := (ij.1 : ℕ)
    let j := (ij.2 : ℕ)
    have hi (w : {w : E // label w = ij}) : (matching x w.val.val.1).card = i :=
      congrArg (fun u : K => (u.1 : ℕ)) w.property
    have hj (w : {w : E // label w = ij}) : (matching y w.val.val.1).card = j :=
      congrArg (fun u : K => (u.2 : ℕ)) w.property
    have hm (w : {w : E // label w = ij}) : hammingDist w.val.val.2 a + (d - min i j) ≤ r := by
      have hw := w.val.property
      change hammingDist w.val.val.2 a +
        (d - min (matching x w.val.val.1).card (matching y w.val.val.1).card) ≤ r at hw
      rwa [hi w, hj w] at hw
    change _ = if d - min i j ≤ r then _ else 0
    by_cases h : d - min i j ≤ r
    · rw [if_pos h]
      let e : {w : E // label w = ij} ≃
          ({u : D → α // (matching x u).card = i ∧ (matching y u).card = j} ×
          {v : C → α // hammingDist v a ≤ r - (d - min i j)}) :=
        { toFun := fun w => (⟨w.val.val.1, hi w, hj w⟩, ⟨w.val.val.2, by have := hm w; omega⟩)
          invFun := fun uv => ⟨⟨(uv.1.val, uv.2.val), by
            change hammingDist uv.2.val a +
              (d - min (matching x uv.1.val).card (matching y uv.1.val).card) ≤ r
            rw [uv.1.property.1, uv.1.property.2]
            have hv := uv.2.property
            omega⟩, by
            apply Sigma.ext (Fin.ext uv.1.property.1)
            exact (Fin.heq_ext_iff (congrArg (fun k : Fin (d + 1) => d - (k : ℕ) + 1)
              (Fin.ext uv.1.property.1))).mpr uv.1.property.2⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
      rw [Fintype.card_congr e, Fintype.card_prod, card_match_pair _ _ hne, card_ball_general]
    · rw [if_neg h, Fintype.card_eq_zero_iff]
      exact ⟨fun w => h ((Nat.le_add_left _ _).trans (hm w))⟩
  change Fintype.card E = _
  rw [card_fibers label]
  simp_rw [hs]
  exact sum_pair_range d F

lemma card_intersection_general {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (x y : ι → α) (r : ℕ) :
    let d := hammingDist y x
    Fintype.card {w : ι → α // hammingDist w x ≤ r ∧ hammingDist w y ≤ r} =
      ∑ i ∈ range (d + 1), ∑ j ∈ range (d - i + 1),
        if d - min i j ≤ r then
          d.choose i * (d - i).choose j * (Fintype.card α - 2) ^ (d - i - j) *
            ballFormula (Fintype.card α) (Fintype.card ι - d) (r - (d - min i j))
        else 0 := by
  let p (i : ι) := y i ≠ x i
  let D := {i // p i}
  let C := {i // ¬ p i}
  let E := splitWord (α := α) p
  have hD : Fintype.card D = hammingDist y x := (dist_as_count _ _).symm
  have hC : Fintype.card C = Fintype.card ι - hammingDist y x := by
    change Fintype.card {i // ¬ p i} = _
    rw [Fintype.card_subtype_compl, ← hD]
  have ha : (E x).2 = (E y).2 := funext fun i => (not_not.mp i.property).symm
  have he (w : ι → α) :
      hammingDist w x ≤ r ∧ hammingDist w y ≤ r ↔
        hammingDist (E w).2 (E x).2 +
          (Fintype.card D - min (matching (E x).1 (E w).1).card
            (matching (E y).1 (E w).1).card) ≤ r := by
    rw [dist_split p x w, dist_split p y w]
    change hammingDist (E w).1 (E x).1 + hammingDist (E w).2 (E x).2 ≤ r ∧
      hammingDist (E w).1 (E y).1 + hammingDist (E w).2 (E y).2 ≤ r ↔ _
    rw [← ha, dist_sub_matching (E x).1, dist_sub_matching (E y).1]
    exact diff_remainder _ _ _ _ _
  let Q (w : (D → α) × (C → α)) := hammingDist w.2 (E x).2 +
    (Fintype.card D - min (matching (E x).1 w.1).card (matching (E y).1 w.1).card) ≤ r
  change Fintype.card {w : ι → α // hammingDist w x ≤ r ∧ hammingDist w y ≤ r} = _
  rw [Fintype.card_congr (Equiv.subtypeEquiv E (q := Q) he)]
  change Fintype.card {w : (D → α) × (C → α) // Q w} = _
  rw [show Fintype.card {w : (D → α) × (C → α) // Q w} = _ from
    card_intersection_product (E x).1 (E y).1 (fun i => i.property.symm) (E x).2 r, hD, hC]

end OMA.X_mo_102086

namespace OMA.X_mo_102086

lemma avg_add {α : Type} [Fintype α] (f g : α → ℚ) :
    uniformAverage (fun s => f s + g s) = uniformAverage f + uniformAverage g := by
  rw [uniformAverage, Finset.sum_add_distrib, add_div]
  rfl

lemma avg_sub {α : Type} [Fintype α] (f g : α → ℚ) :
    uniformAverage (fun s => f s - g s) = uniformAverage f - uniformAverage g := by
  rw [uniformAverage, Finset.sum_sub_distrib, sub_div]
  rfl

lemma avg_const {α : Type} [Fintype α] [Nonempty α] (c : ℚ) :
    uniformAverage (fun _ : α => c) = c := by
  simp [uniformAverage, nsmul_eq_mul, mul_comm, Fintype.card_ne_zero]

lemma avg_mul {α : Type} [Fintype α] (f : α → ℚ) (c : ℚ) :
    uniformAverage (fun x => c * f x) = c * uniformAverage f := by
  simp only [uniformAverage, ← Finset.mul_sum, mul_div_assoc]

lemma avg_sum {α δ : Type} [Fintype α] [Fintype δ] (f : α → δ → ℚ) :
    uniformAverage (fun x => ∑ y, f x y) = ∑ y, uniformAverage (fun x => f x y) := by
  simp only [uniformAverage, ← Finset.sum_div]
  rw [Finset.sum_comm]

lemma avg_centered {α : Type} [Fintype α] [Nonempty α] (f : α → ℚ) :
    uniformAverage (fun s => (f s - uniformAverage f)^2) =
      uniformAverage (fun s => (f s)^2) - uniformAverage f ^ 2 := by
  let m := uniformAverage f
  change uniformAverage (fun s => (f s - m)^2) = _
  rw [show (fun s => (f s - m)^2) = (fun s => (f s)^2 - (2 * m) * f s + m^2) by
    funext s; ring, avg_add, avg_sub, avg_mul, avg_const]
  change uniformAverage (fun s => (f s)^2) - 2 * m * m + m^2 = _ - m^2
  ring

lemma sum_indicator {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ a : α, (if p a then (1 : ℚ) else 0)) = (Fintype.card {x // p x} : ℚ) := by
  rw [Fintype.card_subtype, ← Finset.sum_filter]
  simp [nsmul_eq_mul]

lemma avg_all {α : Type} [Fintype α] (d : ℕ) (p : α → Prop) [DecidablePred p] :
    uniformAverage (fun u : Fin d → α => if ∀ i, p (u i) then (1 : ℚ) else 0) =
      ((Fintype.card {x // p x} : ℚ) / (Fintype.card α : ℚ)) ^ d := by
  let e : {u : Fin d → α // ∀ i, p (u i)} ≃ (Fin d → {x // p x}) :=
    { toFun := fun u i => ⟨u.val i, u.property i⟩
      invFun := fun u => ⟨fun i => (u i).val, fun i => (u i).property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  rw [uniformAverage, sum_indicator, Fintype.card_congr e, Fintype.card_pi_const,
    Fintype.card_pi_const, div_pow]
  push_cast
  rfl

lemma card_not_rat {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Fintype.card {x // ¬ p x} : ℚ) =
      (Fintype.card α : ℚ) - (Fintype.card {x // p x} : ℚ) := by
  rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le p)]

lemma card_word (q n : ℕ) : Fintype.card (Word q n) = q ^ n := by
  simp [Word, Fintype.card_pi_const]

lemma vol_ball {q n : ℕ} (w : Word q n) (r : ℕ) :
    Fintype.card {x : Word q n // hammingDist x w ≤ r} = ballVolume q n r := by
  rw [card_ball_general]
  simp [ballFormula, ballVolume, shellSize]

lemma vol_intersection {q n : ℕ} (w v : Word q n) (r : ℕ) :
    Fintype.card {x : Word q n // hammingDist x w ≤ r ∧ hammingDist x v ≤ r} =
      intersectionVolume q n r (hammingDist v w) := by
  rw [card_intersection_general]
  simp [intersectionVolume, ballVolume, ballFormula, shellSize]

lemma card_union_rat {α : Type} [Fintype α] (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    (Fintype.card {x // p x ∨ q x} : ℚ) =
      (Fintype.card {x // p x} : ℚ) + (Fintype.card {x // q x} : ℚ) -
        (Fintype.card {x // p x ∧ q x} : ℚ) := by
  classical
  have hu : (univ.filter fun x => p x ∨ q x) = univ.filter p ∪ univ.filter q := by
    ext x; simp
  have hi : (univ.filter fun x => p x ∧ q x) = univ.filter p ∩ univ.filter q := by
    ext x; simp
  simp only [Fintype.card_subtype, hu, hi]
  have h := Finset.card_union_add_card_inter (univ.filter p) (univ.filter q)
  have h' := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at h'
  linarith

noncomputable def missI {q n d : ℕ} (r : ℕ) (s : Sample q n d) (w : Word q n) : ℚ :=
  if ∀ i, r < hammingDist (s i) w then 1 else 0

lemma avg_miss {q n d : ℕ} (r : ℕ) (w : Word q n)
    (hN : (q ^ n : ℚ) ≠ 0) :
    uniformAverage (fun s : Sample q n d => missI r s w) =
      (1 - (ballVolume q n r : ℚ) / q ^ n) ^ d := by
  change uniformAverage (fun s : Fin d → Word q n => if ∀ i, r < hammingDist (s i) w
    then (1 : ℚ) else 0) = _
  rw [avg_all d (fun x : Word q n => r < hammingDist x w)]
  have he (x : Word q n) : r < hammingDist x w ↔ ¬ hammingDist x w ≤ r := not_le.symm
  rw [Fintype.card_congr (Equiv.subtypeEquivRight he), card_not_rat, vol_ball, card_word]
  push_cast
  congr 1
  field_simp

lemma avg_miss_pair {q n d : ℕ} (r : ℕ) (w v : Word q n) (hN : (q ^ n : ℚ) ≠ 0) :
    uniformAverage (fun s : Sample q n d => missI r s w * missI r s v) =
      (1 - (2 * (ballVolume q n r : ℚ) - intersectionVolume q n r (hammingDist v w)) /
        q ^ n) ^ d := by
  have he (s : Sample q n d) :
      missI r s w * missI r s v =
        if ∀ i, r < hammingDist (s i) w ∧ r < hammingDist (s i) v then 1 else 0 := by
    have hp : (∀ i, r < hammingDist (s i) w ∧ r < hammingDist (s i) v) ↔
        (∀ i, r < hammingDist (s i) w) ∧ (∀ i, r < hammingDist (s i) v) :=
      forall_and
    rw [if_congr hp rfl rfl]
    unfold missI
    split_ifs <;> simp_all
  simp_rw [he]
  rw [avg_all d (fun x : Word q n => r < hammingDist x w ∧ r < hammingDist x v)]
  have hpred (x : Word q n) :
      (r < hammingDist x w ∧ r < hammingDist x v) ↔
        ¬ (hammingDist x w ≤ r ∨ hammingDist x v ≤ r) := by simp [not_le]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hpred), card_not_rat, card_union_rat,
    vol_ball, vol_ball, vol_intersection, card_word]
  push_cast
  congr 1
  field_simp
  ring

lemma size_missed {q n d : ℕ} (r : ℕ) (s : Sample q n d) :
    (coveredSize r s : ℚ) = (q ^ n : ℚ) - ∑ w : Word q n, missI r s w := by
  rw [← show (Fintype.card (Word q n) : ℚ) = q ^ n by rw [card_word]; push_cast; rfl]
  simp only [missI, sum_indicator, Fintype.card_subtype]
  unfold coveredSize
  have he : (univ.filter fun w : Word q n => ∀ i, r < hammingDist (s i) w) =
      (univ.filter fun w : Word q n => ∃ i, hammingDist (s i) w ≤ r)ᶜ := by
    ext w
    simp [not_le]
  rw [he, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]
  ring

lemma sum_fiber_weight {α δ : Type} [Fintype α] [Fintype δ] [DecidableEq δ]
    (g : α → δ) (f : δ → ℚ) :
    (∑ a, f (g a)) = ∑ b, (Fintype.card {a // g a = b} : ℚ) * f b := by
  classical
  let e := Equiv.sigmaFiberEquiv g
  have he : (∑ a, f (g a)) = ∑ x : Σ b, {a // g a = b}, f x.1 := by
    apply Fintype.sum_equiv e.symm
    intro a
    rfl
  rw [he, Fintype.sum_sigma]
  simp [nsmul_eq_mul]

lemma sum_shell_weight {q n : ℕ} (w : Word q n) (f : ℕ → ℚ) :
    (∑ v : Word q n, f (hammingDist v w)) =
      ∑ d ∈ range (n + 1), (shellSize q n d : ℚ) * f d := by
  let g (v : Word q n) : Fin (n + 1) := ⟨hammingDist v w,
    by simpa using Nat.lt_succ_of_le (hammingDist_le_card_fintype (x := v) (y := w))⟩
  have he (i : Fin (n + 1)) : Fintype.card {v // g v = i} = shellSize q n i := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun v =>
      (Fin.ext_iff : g v = i ↔ (g v : ℕ) = (i : ℕ)))),
      card_shell_general]
    simp [shellSize]
  change ∑ v, f (g v) = _
  rw [sum_fiber_weight g (fun i => f i)]
  simp_rw [he]
  exact Fin.sum_univ_eq_sum_range (fun d => (shellSize q n d : ℚ) * f d) (n + 1)

end OMA.X_mo_102086

open OMA.X_mo_102086

theorem OMA.solution : type_of% @OMA.S_mo_102086.main := by
  intro q n r d hq
  dsimp only
  let N : ℚ := q ^ n
  let V : ℚ := ballVolume q n r
  let p := 1 - V / N
  let M (s : Sample q n d) : ℚ := ∑ w : Word q n, missI r s w
  let F (i : ℕ) : ℚ := (1 - (2 * V - intersectionVolume q n r i) / N) ^ d
  letI : Nonempty (Sample q n d) := ⟨fun _ _ => ⟨0, hq⟩⟩
  have hN : N ≠ 0 := pow_ne_zero n (by exact_mod_cast hq.ne')
  have hM : uniformAverage M = N * p ^ d := by
    dsimp only [M]
    rw [avg_sum]
    simp_rw [avg_miss r _ hN]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_word]
    push_cast
    rfl
  have hC (s : Sample q n d) : (coveredSize r s : ℚ) = N - M s := size_missed r s
  have hmean : meanCoverage q n r d = N - uniformAverage M := by
    unfold meanCoverage
    simp_rw [hC]
    rw [avg_sub, avg_const]
  constructor
  · rw [hmean, hM]
    push_cast
    change N - N * p ^ d = N * (1 - p ^ d)
    ring
  · have hsq (s : Sample q n d) : M s ^ 2 =
        ∑ w : Word q n, ∑ v : Word q n, missI r s w * missI r s v := by
      simp only [M, pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hSecond : uniformAverage (fun s => M s ^ 2) =
        N * ∑ i ∈ range (n + 1), (shellSize q n i : ℚ) * F i := by
      simp_rw [hsq, avg_sum, avg_miss_pair r _ _ hN]
      change (∑ w : Word q n, ∑ v : Word q n, F (hammingDist v w)) = _
      simp_rw [sum_shell_weight]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_word]
      push_cast
      rfl
    unfold varianceCoverage
    rw [hmean]
    simp_rw [hC, show ∀ s : Sample q n d, (N - M s - (N - uniformAverage M))^2 =
      (M s - uniformAverage M)^2 by intro s; ring]
    rw [avg_centered, hSecond, hM]
    push_cast
    change N * (∑ i ∈ range (n + 1), (shellSize q n i : ℚ) * F i) - (N * p ^ d) ^ 2 =
      N * (∑ i ∈ range (n + 1), (shellSize q n i : ℚ) * F i) - N ^ 2 * p ^ (2 * d)
    rw [mul_pow, ← pow_mul p d 2, mul_comm d 2]
