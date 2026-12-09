import OMAStatements.S_mo_439222
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Disproof of MathOverflow 439222

In dimension `N = 3`, let `X ⊆ [-1, 1]^3` be the nonempty compact convex intersection of the two
origin-centered rectilinear unit cylinders `C₁ = D²_{(0, 2)} × [-1, 1]_1` and
`C₂ = D²_{(1, 2)} × [-1, 1]_0` with the single coordinate-order half-space `{x | x 1 ≤ x 0}`.
Because the diagonal semicircles `e_{d±} = {x | x 0 = x 1, x 0 ^ 2 + x 2 ^ 2 = 1, ± x 2 > 0}`
extend into `{x | x 1 > 0}` past the T-junctions `(0, 0, ±1)` while the curved `C₂`-faces `F_{2±}`
satisfy `x 1 ≤ 0`, neither `e_{d+}` nor `e_{d-}` lies in `closure F_{2±}`. Consequently, the
maximal chains of the face poset containing the vertex `v_{--} = {(-1, -1, 0)}` are strictly
`T₁ = {v_{--}, e_{d+}, F_{eq}, X_{int}}`, `T₂ = {v_{--}, e_{d-}, F_{eq}, X_{int}}`,
`T₃ = {v_{--}, e_B, F_{2+}, X_{int}}`, and `T₄ = {v_{--}, e_B, F_{2-}, X_{int}}`, each of
cardinality `4`, with `|A ∩ B| = |{v_{--}, X_{int}}| ≤ 2` whenever `A ∈ {T₁, T₂}` and
`B ∈ {T₃, T₄}`. Comparing the earliest-indexed chain in `{T₁, T₂}` with the earliest-indexed
chain in `{T₃, T₄}` precludes any shelling order of the face poset.
-/

open OMA.S_mo_439222

private def axes02 : Fin 2 ↪ Fin 3 where
  toFun j := if j.val = 0 then 0 else 2
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all

private def axes12 : Fin 2 ↪ Fin 3 where
  toFun j := if j.val = 0 then 1 else 2
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all

private def cyl1 : RectilinearCylinder 3 := ⟨2, axes02⟩
private def cyl2 : RectilinearCylinder 3 := ⟨2, axes12⟩
private def myCyls : List (RectilinearCylinder 3) := [cyl1, cyl2]
private def myHs : List (Fin 3 × Fin 3) := [(0, 1)]
private abbrev myX : Set (Fin 3 → ℝ) := region 3 myCyls myHs
private abbrev myP : Set (Set (Fin 3 → ℝ)) := faces 3 myCyls myHs

private lemma axes02_zero : axes02 0 = 0 := rfl
private lemma axes02_one : axes02 1 = 2 := rfl
private lemma axes12_zero : axes12 0 = 1 := rfl
private lemma axes12_one : axes12 1 = 2 := rfl

private lemma range_axes02 (i : Fin 3) : i ∉ Set.range axes02 ↔ i = 1 := by
  fin_cases i <;> simp [Fin.exists_fin_two, axes02_zero, axes02_one]

private lemma range_axes12 (i : Fin 3) : i ∉ Set.range axes12 ↔ i = 0 := by
  fin_cases i <;> simp [Fin.exists_fin_two, axes12_zero, axes12_one]

private lemma sum_cyl1 (x : Fin 3 → ℝ) :
    (∑ j : Fin cyl1.n, x (cyl1.axes j) ^ 2) = x 0 ^ 2 + x 2 ^ 2 := by
  change (∑ j : Fin 2, x (axes02 j) ^ 2) = _
  rw [Fin.sum_univ_two, axes02_zero, axes02_one]

private lemma sum_cyl2 (x : Fin 3 → ℝ) :
    (∑ j : Fin cyl2.n, x (cyl2.axes j) ^ 2) = x 1 ^ 2 + x 2 ^ 2 := by
  change (∑ j : Fin 2, x (axes12 j) ^ 2) = _
  rw [Fin.sum_univ_two, axes12_zero, axes12_one]

private lemma mem_myX_iff (x : Fin 3 → ℝ) :
    x ∈ myX ↔ x 0 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ≤ x 0 := by
  constructor
  · rintro ⟨_, hc, hh⟩
    have hc1 := (hc cyl1 (by simp [myCyls])).1
    have hc2 := (hc cyl2 (by simp [myCyls])).1
    rw [sum_cyl1] at hc1
    rw [sum_cyl2] at hc2
    exact ⟨hc1, hc2, hh (0, 1) (by simp [myHs])⟩
  · rintro ⟨h1, h2, h3⟩
    have habs : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → a ∈ Set.Icc (-1 : ℝ) 1 ∧ b ∈ Set.Icc (-1 : ℝ) 1 :=
      fun a b h => ⟨⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩,
        ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩⟩
    refine ⟨fun i => by
        fin_cases i; exact (habs _ _ h1).1; exact (habs _ _ h2).1; exact (habs _ _ h1).2,
      ?_, fun p hp => ?_⟩
    · intro c hc
      simp only [myCyls, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · refine ⟨by rw [sum_cyl1]; exact h1, fun i hi => ?_⟩
        have hi1 : i = 1 := (range_axes02 i).mp hi
        rw [hi1]; exact (habs _ _ h2).1
      · refine ⟨by rw [sum_cyl2]; exact h2, fun i hi => ?_⟩
        have hi0 : i = 0 := (range_axes12 i).mp hi
        rw [hi0]; exact (habs _ _ h1).1
    · simp only [myHs, List.mem_singleton] at hp
      rw [hp]; exact h3

private lemma diskStrata_two_cases {S : Set (Fin 2 → ℝ)} (hS : S ∈ diskStrata 2) :
    S = {y | y 0 ^ 2 + y 1 ^ 2 < 1} ∨
    S = {y | y 0 = 1 ∧ y 1 = 0} ∨
    S = {y | y 0 = -1 ∧ y 1 = 0} ∨
    S = {y | y 0 ^ 2 + y 1 ^ 2 = 1 ∧ 0 < y 1} ∨
    S = {y | y 0 ^ 2 + y 1 ^ 2 = 1 ∧ y 1 < 0} := by
  rcases hS with hopen | ⟨k, pos, rfl⟩
  · left
    rw [Set.mem_singleton_iff.mp hopen]
    ext y; change (∑ j : Fin 2, y j ^ 2) < 1 ↔ y 0 ^ 2 + y 1 ^ 2 < 1; rw [Fin.sum_univ_two]
  · fin_cases k <;> cases pos
    · right; right; left
      ext y
      change ((∑ j : Fin 2, if j.val ≤ 0 then y j ^ 2 else 0) = 1 ∧
        (∀ j : Fin 2, 0 < j.val → y j = 0) ∧ (if false = true then 0 < y 0 else y 0 < 0)) ↔
        (y 0 = -1 ∧ y 1 = 0)
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.val_zero, le_refl, ↓reduceIte, Fin.val_one,
        show ¬ (1 ≤ 0) from Nat.not_succ_le_zero 0, add_zero, sq_eq_one_iff,
        Fin.forall_fin_two, lt_self_iff_false, IsEmpty.forall_iff, zero_lt_one,
        forall_true_left, true_and, Bool.false_eq_true]
      constructor
      · rintro ⟨h1 | h1, h2, h3⟩
        · linarith
        · exact ⟨h1, h2⟩
      · rintro ⟨h0, h1⟩
        exact ⟨Or.inr h0, h1, by linarith⟩
    · right; left
      ext y
      change ((∑ j : Fin 2, if j.val ≤ 0 then y j ^ 2 else 0) = 1 ∧
        (∀ j : Fin 2, 0 < j.val → y j = 0) ∧ (if true = true then 0 < y 0 else y 0 < 0)) ↔
        (y 0 = 1 ∧ y 1 = 0)
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.val_zero, le_refl, ↓reduceIte, Fin.val_one,
        show ¬ (1 ≤ 0) from Nat.not_succ_le_zero 0, add_zero, sq_eq_one_iff,
        Fin.forall_fin_two, lt_self_iff_false, IsEmpty.forall_iff, zero_lt_one,
        forall_true_left, true_and]
      constructor
      · rintro ⟨h1 | h1, h2, h3⟩
        · exact ⟨h1, h2⟩
        · linarith
      · rintro ⟨h0, h1⟩
        exact ⟨Or.inl h0, h1, by linarith⟩
    · right; right; right; right
      ext y
      change ((∑ j : Fin 2, if j.val ≤ 1 then y j ^ 2 else 0) = 1 ∧
        (∀ j : Fin 2, 1 < j.val → y j = 0) ∧ (if false = true then 0 < y 1 else y 1 < 0)) ↔
        (y 0 ^ 2 + y 1 ^ 2 = 1 ∧ y 1 < 0)
      rw [Fin.sum_univ_two]; norm_num
    · right; right; right; left
      ext y
      change ((∑ j : Fin 2, if j.val ≤ 1 then y j ^ 2 else 0) = 1 ∧
        (∀ j : Fin 2, 1 < j.val → y j = 0) ∧ (if true = true then 0 < y 1 else y 1 < 0)) ↔
        (y 0 ^ 2 + y 1 ^ 2 = 1 ∧ 0 < y 1)
      rw [Fin.sum_univ_two]; norm_num

private def pt3 (a b c : ℝ) : Fin 3 → ℝ :=
  fun i => match i.val with | 0 => a | 1 => b | _ => c

private lemma pt3_0 (a b c : ℝ) : pt3 a b c 0 = a := rfl
private lemma pt3_1 (a b c : ℝ) : pt3 a b c 1 = b := rfl
private lemma pt3_2 (a b c : ℝ) : pt3 a b c 2 = c := rfl

private def fVmm : Set (Fin 3 → ℝ) := {x | x 0 = -1 ∧ x 1 = -1 ∧ x 2 = 0}
private def fEB : Set (Fin 3 → ℝ) := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 = -1 ∧ x 2 = 0}
private def fEdp : Set (Fin 3 → ℝ) := {x | x 0 = x 1 ∧ x 0 ^ 2 + x 2 ^ 2 = 1 ∧ 0 < x 2}
private def fEdm : Set (Fin 3 → ℝ) := {x | x 0 = x 1 ∧ x 0 ^ 2 + x 2 ^ 2 = 1 ∧ x 2 < 0}
private def fF2p : Set (Fin 3 → ℝ) :=
  {x | x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 ^ 2 + x 2 ^ 2 = 1 ∧ 0 < x 2 ∧ x 1 < x 0}
private def fF2m : Set (Fin 3 → ℝ) :=
  {x | x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 ^ 2 + x 2 ^ 2 = 1 ∧ x 2 < 0 ∧ x 1 < x 0}
private def fFeq : Set (Fin 3 → ℝ) := {x | x 0 = x 1 ∧ x 0 ^ 2 + x 2 ^ 2 < 1}
private def fInt : Set (Fin 3 → ℝ) :=
  {x | x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 < x 0}

private lemma pVmm_mem : pt3 (-1) (-1) 0 ∈ fVmm := ⟨rfl, rfl, rfl⟩
private lemma pEB_mem : pt3 0 (-1) 0 ∈ fEB :=
  ⟨⟨by norm_num [pt3_0], by norm_num [pt3_0]⟩, rfl, rfl⟩
private lemma pEdp_mem : pt3 (3 / 5) (3 / 5) (4 / 5) ∈ fEdp := by
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num [pt3_0, pt3_1, pt3_2]
private lemma pEdm_mem : pt3 (3 / 5) (3 / 5) (-4 / 5) ∈ fEdm := by
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num [pt3_0, pt3_1, pt3_2]
private lemma pF2p_mem : pt3 0 (-3 / 5) (4 / 5) ∈ fF2p := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [pt3_0, pt3_1, pt3_2]
private lemma pF2m_mem : pt3 0 (-3 / 5) (-4 / 5) ∈ fF2m := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [pt3_0, pt3_1, pt3_2]
private lemma pFeq_mem : pt3 (3 / 5) (3 / 5) 0 ∈ fFeq := by
  exact ⟨rfl, by norm_num [pt3_0, pt3_2]⟩
private lemma pInt_mem : pt3 (1 / 2) 0 0 ∈ fInt := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [pt3_0, pt3_1, pt3_2]

private lemma mk_face_mem {F : Set (Fin 3 → ℝ)} (hne : F.Nonempty)
    (S1 S2 : Set (Fin 2 → ℝ)) (hS1 : S1 ∈ diskStrata 2) (hS2 : S2 ∈ diskStrata 2)
    (t1 t2 : Set ℝ) (ht1 : t1 ∈ intervalStrata) (ht2 : t2 ∈ intervalStrata)
    (H : Set (Fin 3 → ℝ)) (hH : H ∈ halfSpaceStrata (0 : Fin 3) 1)
    (hF : ∀ x : Fin 3 → ℝ, x ∈ F ↔ x ∈ myX ∧
      ((fun j : Fin 2 => x (axes02 j)) ∈ S1 ∧ x 1 ∈ t1) ∧
      ((fun j : Fin 2 => x (axes12 j)) ∈ S2 ∧ x 0 ∈ t2) ∧
      x ∈ H) : F ∈ myP := by
  let sc : Fin myCyls.length → Set (Fin 3 → ℝ) := fun a =>
    if a.val = 0 then
      {x | (fun j => x (axes02 j)) ∈ S1 ∧ ∀ i, i ∉ Set.range axes02 → x i ∈ t1}
    else
      {x | (fun j => x (axes12 j)) ∈ S2 ∧ ∀ i, i ∉ Set.range axes12 → x i ∈ t2}
  let sh : Fin myHs.length → Set (Fin 3 → ℝ) := fun _ => H
  refine ⟨hne, sc, sh, ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    · exact ⟨S1, fun _ => t1, hS1, fun _ _ => ht1, rfl⟩
    · exact ⟨S2, fun _ => t2, hS2, fun _ _ => ht2, rfl⟩
  · intro b
    fin_cases b
    exact hH
  · ext x
    rw [hF x]
    change _ ↔ x ∈ myX ∧ (∀ a : Fin 2, x ∈ sc a) ∧ (∀ b : Fin 1, x ∈ sh b)
    rw [Fin.forall_fin_two, Fin.forall_fin_one]
    let a0 : Fin 2 := 0
    let a1 : Fin 2 := 1
    let b0 : Fin 1 := 0
    have h0 : x ∈ sc a0 ↔ (fun j => x (axes02 j)) ∈ S1 ∧ x 1 ∈ t1 := by
      change ((fun j => x (axes02 j)) ∈ S1 ∧ ∀ i, i ∉ Set.range axes02 → x i ∈ t1) ↔ _
      simp only [range_axes02, forall_eq]
    have h1 : x ∈ sc a1 ↔ (fun j => x (axes12 j)) ∈ S2 ∧ x 0 ∈ t2 := by
      change ((fun j => x (axes12 j)) ∈ S2 ∧ ∀ i, i ∉ Set.range axes12 → x i ∈ t2) ↔ _
      simp only [range_axes12, forall_eq]
    have hb0 : x ∈ sh b0 ↔ x ∈ H := Iff.rfl
    rw [h0, h1, hb0]
    simp only [and_assoc]

private def sOpen : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 < 1}
private def sPp : Set (Fin 2 → ℝ) := {y | y 0 = 1 ∧ y 1 = 0}
private def sPm : Set (Fin 2 → ℝ) := {y | y 0 = -1 ∧ y 1 = 0}
private def sSp : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 = 1 ∧ 0 < y 1}
private def sSm : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 = 1 ∧ y 1 < 0}

private lemma ds_open : sOpen ∈ diskStrata 2 := by
  left; apply Set.mem_singleton_iff.mpr; ext y
  change y 0 ^ 2 + y 1 ^ 2 < 1 ↔ (∑ j : Fin 2, y j ^ 2) < 1; rw [Fin.sum_univ_two]

private lemma ds_pm : sPm ∈ diskStrata 2 := by
  right; refine ⟨0, false, ?_⟩; ext y
  change (y 0 = -1 ∧ y 1 = 0) ↔ ((∑ j : Fin 2, if j.val ≤ 0 then y j ^ 2 else 0) = 1 ∧
    (∀ j : Fin 2, 0 < j.val → y j = 0) ∧ (if false = true then 0 < y 0 else y 0 < 0))
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, le_refl, ↓reduceIte, Fin.val_one,
    show ¬ (1 ≤ 0) from Nat.not_succ_le_zero 0, add_zero, sq_eq_one_iff,
    Fin.forall_fin_two, lt_self_iff_false, IsEmpty.forall_iff, zero_lt_one,
    forall_true_left, true_and, Bool.false_eq_true]
  exact ⟨fun ⟨h0, h1⟩ => ⟨Or.inr h0, h1, by linarith⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1.resolve_left (by linarith), h2⟩⟩

private lemma ds_sp : sSp ∈ diskStrata 2 := by
  right; refine ⟨1, true, ?_⟩; ext y
  change (y 0 ^ 2 + y 1 ^ 2 = 1 ∧ 0 < y 1) ↔
    ((∑ j : Fin 2, if j.val ≤ 1 then y j ^ 2 else 0) = 1 ∧
    (∀ j : Fin 2, 1 < j.val → y j = 0) ∧ (if true = true then 0 < y 1 else y 1 < 0))
  rw [Fin.sum_univ_two]; norm_num

private lemma ds_sm : sSm ∈ diskStrata 2 := by
  right; refine ⟨1, false, ?_⟩; ext y
  change (y 0 ^ 2 + y 1 ^ 2 = 1 ∧ y 1 < 0) ↔
    ((∑ j : Fin 2, if j.val ≤ 1 then y j ^ 2 else 0) = 1 ∧
    (∀ j : Fin 2, 1 < j.val → y j = 0) ∧ (if false = true then 0 < y 1 else y 1 < 0))
  rw [Fin.sum_univ_two]; norm_num

private lemma is_neg : ({-1} : Set ℝ) ∈ intervalStrata := Or.inl rfl
private lemma is_oo : Set.Ioo (-1 : ℝ) 1 ∈ intervalStrata := Or.inr (Or.inl rfl)
private lemma hs_eq : ({x : Fin 3 → ℝ | x 0 = x 1} : Set (Fin 3 → ℝ)) ∈
    halfSpaceStrata (0 : Fin 3) 1 := Or.inl rfl
private lemma hs_gt : ({x : Fin 3 → ℝ | x 1 < x 0} : Set (Fin 3 → ℝ)) ∈
    halfSpaceStrata (0 : Fin 3) 1 := Or.inr rfl

private lemma ioo_of_sq_lt {a b : ℝ} (h : a ^ 2 + b ^ 2 < 1) : a ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩

private lemma ioo_of_sq_eq_ne {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (hb : b ≠ 0) :
    a ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  exact ⟨by nlinarith, by nlinarith⟩

private lemma fVmm_mem : fVmm ∈ myP := by
  refine mk_face_mem ⟨_, pVmm_mem⟩ sPm sPm ds_pm ds_pm _ _ is_neg is_neg _ hs_eq fun x => ?_
  rw [mem_myX_iff]
  change (x 0 = -1 ∧ x 1 = -1 ∧ x 2 = 0) ↔
    (x 0 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ≤ x 0) ∧
    ((x 0 = -1 ∧ x 2 = 0) ∧ x 1 = -1) ∧ ((x 1 = -1 ∧ x 2 = 0) ∧ x 0 = -1) ∧ x 0 = x 1
  exact ⟨fun ⟨h0, h1, h2⟩ => ⟨⟨by nlinarith, by nlinarith, by linarith⟩,
      ⟨⟨h0, h2⟩, h1⟩, ⟨⟨h1, h2⟩, h0⟩, by linarith⟩,
    fun ⟨_, ⟨⟨h0, h2⟩, h1⟩, _⟩ => ⟨h0, h1, h2⟩⟩

private lemma fEB_mem : fEB ∈ myP := by
  refine mk_face_mem ⟨_, pEB_mem⟩ sOpen sPm ds_open ds_pm _ _ is_neg is_oo _ hs_gt fun x => ?_
  rw [mem_myX_iff]
  change (x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 = -1 ∧ x 2 = 0) ↔
    (x 0 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ≤ x 0) ∧
    (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 = -1) ∧
    ((x 1 = -1 ∧ x 2 = 0) ∧ x 0 ∈ Set.Ioo (-1 : ℝ) 1) ∧ x 1 < x 0
  exact ⟨fun ⟨h0, h1, h2⟩ => ⟨⟨by nlinarith [h0.1, h0.2], by nlinarith, by linarith [h0.1]⟩,
      ⟨by nlinarith [h0.1, h0.2], h1⟩, ⟨⟨h1, h2⟩, h0⟩, by linarith [h0.1]⟩,
    fun ⟨_, _, ⟨⟨h1, h2⟩, h0⟩, _⟩ => ⟨h0, h1, h2⟩⟩

private lemma fEdp_mem : fEdp ∈ myP := by
  refine mk_face_mem ⟨_, pEdp_mem⟩ sSp sSp ds_sp ds_sp _ _ is_oo is_oo _ hs_eq fun x => ?_
  rw [mem_myX_iff]
  change (x 0 = x 1 ∧ x 0 ^ 2 + x 2 ^ 2 = 1 ∧ 0 < x 2) ↔
    (x 0 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ≤ x 0) ∧
    ((x 0 ^ 2 + x 2 ^ 2 = 1 ∧ 0 < x 2) ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1) ∧
    ((x 1 ^ 2 + x 2 ^ 2 = 1 ∧ 0 < x 2) ∧ x 0 ∈ Set.Ioo (-1 : ℝ) 1) ∧ x 0 = x 1
  refine ⟨fun ⟨heq, hsq, hz⟩ => ?_, fun ⟨_, ⟨⟨hsq, hz⟩, _⟩, _, heq⟩ => ⟨heq, hsq, hz⟩⟩
  have hx0 := ioo_of_sq_eq_ne hsq (ne_of_gt hz)
  have hsq1 : x 1 ^ 2 + x 2 ^ 2 = 1 := heq ▸ hsq
  exact ⟨⟨le_of_eq hsq, le_of_eq hsq1, le_of_eq heq.symm⟩,
    ⟨⟨hsq, hz⟩, heq ▸ hx0⟩, ⟨⟨hsq1, hz⟩, hx0⟩, heq⟩

private lemma fEdm_mem : fEdm ∈ myP := by
  refine mk_face_mem ⟨_, pEdm_mem⟩ sSm sSm ds_sm ds_sm _ _ is_oo is_oo _ hs_eq fun x => ?_
  rw [mem_myX_iff]
  change (x 0 = x 1 ∧ x 0 ^ 2 + x 2 ^ 2 = 1 ∧ x 2 < 0) ↔
    (x 0 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ≤ x 0) ∧
    ((x 0 ^ 2 + x 2 ^ 2 = 1 ∧ x 2 < 0) ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1) ∧
    ((x 1 ^ 2 + x 2 ^ 2 = 1 ∧ x 2 < 0) ∧ x 0 ∈ Set.Ioo (-1 : ℝ) 1) ∧ x 0 = x 1
  refine ⟨fun ⟨heq, hsq, hz⟩ => ?_, fun ⟨_, ⟨⟨hsq, hz⟩, _⟩, _, heq⟩ => ⟨heq, hsq, hz⟩⟩
  have hx0 := ioo_of_sq_eq_ne hsq (ne_of_lt hz)
  have hsq1 : x 1 ^ 2 + x 2 ^ 2 = 1 := heq ▸ hsq
  exact ⟨⟨le_of_eq hsq, le_of_eq hsq1, le_of_eq heq.symm⟩,
    ⟨⟨hsq, hz⟩, heq ▸ hx0⟩, ⟨⟨hsq1, hz⟩, hx0⟩, heq⟩

private lemma fF2p_mem : fF2p ∈ myP := by
  refine mk_face_mem ⟨_, pF2p_mem⟩ sOpen sSp ds_open ds_sp _ _ is_oo is_oo _ hs_gt fun x => ?_
  rw [mem_myX_iff]
  change (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 ^ 2 + x 2 ^ 2 = 1 ∧ 0 < x 2 ∧ x 1 < x 0) ↔
    (x 0 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ≤ x 0) ∧
    (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1) ∧
    ((x 1 ^ 2 + x 2 ^ 2 = 1 ∧ 0 < x 2) ∧ x 0 ∈ Set.Ioo (-1 : ℝ) 1) ∧ x 1 < x 0
  exact ⟨fun ⟨h1, h2, hz, h3⟩ => ⟨⟨le_of_lt h1, le_of_eq h2, le_of_lt h3⟩,
      ⟨h1, ioo_of_sq_eq_ne h2 (ne_of_gt hz)⟩, ⟨⟨h2, hz⟩, ioo_of_sq_lt h1⟩, h3⟩,
    fun ⟨_, ⟨h1, _⟩, ⟨⟨h2, hz⟩, _⟩, h3⟩ => ⟨h1, h2, hz, h3⟩⟩

private lemma fF2m_mem : fF2m ∈ myP := by
  refine mk_face_mem ⟨_, pF2m_mem⟩ sOpen sSm ds_open ds_sm _ _ is_oo is_oo _ hs_gt fun x => ?_
  rw [mem_myX_iff]
  change (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 ^ 2 + x 2 ^ 2 = 1 ∧ x 2 < 0 ∧ x 1 < x 0) ↔
    (x 0 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ≤ x 0) ∧
    (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1) ∧
    ((x 1 ^ 2 + x 2 ^ 2 = 1 ∧ x 2 < 0) ∧ x 0 ∈ Set.Ioo (-1 : ℝ) 1) ∧ x 1 < x 0
  exact ⟨fun ⟨h1, h2, hz, h3⟩ => ⟨⟨le_of_lt h1, le_of_eq h2, le_of_lt h3⟩,
      ⟨h1, ioo_of_sq_eq_ne h2 (ne_of_lt hz)⟩, ⟨⟨h2, hz⟩, ioo_of_sq_lt h1⟩, h3⟩,
    fun ⟨_, ⟨h1, _⟩, ⟨⟨h2, hz⟩, _⟩, h3⟩ => ⟨h1, h2, hz, h3⟩⟩

private lemma fFeq_mem : fFeq ∈ myP := by
  refine mk_face_mem ⟨_, pFeq_mem⟩ sOpen sOpen ds_open ds_open _ _ is_oo is_oo _ hs_eq fun x => ?_
  rw [mem_myX_iff]
  change (x 0 = x 1 ∧ x 0 ^ 2 + x 2 ^ 2 < 1) ↔
    (x 0 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ≤ x 0) ∧
    (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1) ∧
    (x 1 ^ 2 + x 2 ^ 2 < 1 ∧ x 0 ∈ Set.Ioo (-1 : ℝ) 1) ∧ x 0 = x 1
  refine ⟨fun ⟨heq, h1⟩ => ?_, fun ⟨_, ⟨h1, _⟩, _, heq⟩ => ⟨heq, h1⟩⟩
  have hx0 := ioo_of_sq_lt h1
  have h2 : x 1 ^ 2 + x 2 ^ 2 < 1 := heq ▸ h1
  exact ⟨⟨le_of_lt h1, le_of_lt h2, le_of_eq heq.symm⟩, ⟨h1, heq ▸ hx0⟩, ⟨h2, hx0⟩, heq⟩

private lemma fInt_mem : fInt ∈ myP := by
  refine mk_face_mem ⟨_, pInt_mem⟩ sOpen sOpen ds_open ds_open _ _ is_oo is_oo _ hs_gt fun x => ?_
  rw [mem_myX_iff]
  change (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 < x 0) ↔
    (x 0 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ≤ x 0) ∧
    (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1) ∧
    (x 1 ^ 2 + x 2 ^ 2 < 1 ∧ x 0 ∈ Set.Ioo (-1 : ℝ) 1) ∧ x 1 < x 0
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩,
      ⟨h1, ioo_of_sq_lt h2⟩, ⟨h2, ioo_of_sq_lt h1⟩, h3⟩,
    fun ⟨_, ⟨h1, _⟩, ⟨h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

private lemma not_vmm_le_of_x0_nonneg {F : Set (Fin 3 → ℝ)} (h : ∀ x ∈ F, 0 ≤ x 0) :
    ¬ faceLE fVmm F := by
  intro hle
  have : (0 : ℝ) ≤ pt3 (-1) (-1) 0 0 :=
    closure_minimal h (isClosed_le continuous_const (continuous_apply 0)) (hle pVmm_mem)
  norm_num [pt3_0] at this

private lemma not_vmm_le_of_x1_nonneg {F : Set (Fin 3 → ℝ)} (h : ∀ x ∈ F, 0 ≤ x 1) :
    ¬ faceLE fVmm F := by
  intro hle
  have : (0 : ℝ) ≤ pt3 (-1) (-1) 0 1 :=
    closure_minimal h (isClosed_le continuous_const (continuous_apply 1)) (hle pVmm_mem)
  norm_num [pt3_1] at this

private lemma mem_sOpen (f : Fin 3 → ℝ) (ax : Fin 2 ↪ Fin 3) :
    (fun j => f (ax j)) ∈ sOpen ↔ f (ax 0) ^ 2 + f (ax 1) ^ 2 < 1 := Iff.rfl
private lemma mem_sPp (f : Fin 3 → ℝ) (ax : Fin 2 ↪ Fin 3) :
    (fun j => f (ax j)) ∈ sPp ↔ f (ax 0) = 1 ∧ f (ax 1) = 0 := Iff.rfl
private lemma mem_sPm (f : Fin 3 → ℝ) (ax : Fin 2 ↪ Fin 3) :
    (fun j => f (ax j)) ∈ sPm ↔ f (ax 0) = -1 ∧ f (ax 1) = 0 := Iff.rfl
private lemma mem_sSp (f : Fin 3 → ℝ) (ax : Fin 2 ↪ Fin 3) :
    (fun j => f (ax j)) ∈ sSp ↔ f (ax 0) ^ 2 + f (ax 1) ^ 2 = 1 ∧ 0 < f (ax 1) := Iff.rfl
private lemma mem_sSm (f : Fin 3 → ℝ) (ax : Fin 2 ↪ Fin 3) :
    (fun j => f (ax j)) ∈ sSm ↔ f (ax 0) ^ 2 + f (ax 1) ^ 2 = 1 ∧ f (ax 1) < 0 := Iff.rfl

private lemma classify_above_vmm {F : Set (Fin 3 → ℝ)} (hF : F ∈ myP) (hle : faceLE fVmm F) :
    F = fVmm ∨ F = fEB ∨ F = fEdp ∨ F = fEdm ∨
      F = fF2p ∨ F = fF2m ∨ F = fFeq ∨ F = fInt := by
  rcases hF with ⟨hne, sc, sh, hsc, hsh, rfl⟩
  have hsc0 : sc ⟨0, Nat.zero_lt_succ 1⟩ ∈ cyl1.strata := hsc ⟨0, by simp [myCyls]⟩
  have hsc1 : sc ⟨1, Nat.succ_lt_succ (Nat.zero_lt_one)⟩ ∈ cyl2.strata := hsc ⟨1, by simp [myCyls]⟩
  have hsh0 : sh ⟨0, Nat.zero_lt_one⟩ ∈ halfSpaceStrata (0 : Fin 3) 1 := hsh ⟨0, by simp [myHs]⟩
  rcases hsc0 with ⟨S1, τ1, hS1, hτ1, hsc0_eq⟩
  rcases hsc1 with ⟨S2, τ2, hS2, hτ2, hsc1_eq⟩
  change Set (Fin 2 → ℝ) at S1 S2
  change S1 ∈ diskStrata 2 at hS1
  change S2 ∈ diskStrata 2 at hS2
  have ht1 : τ1 1 ∈ intervalStrata := hτ1 1 ((range_axes02 1).mpr rfl)
  have ht2 : τ2 0 ∈ intervalStrata := hτ2 0 ((range_axes12 0).mpr rfl)
  let H : Set (Fin 3 → ℝ) := sh ⟨0, by simp [myHs]⟩
  have hH0 : H = {x | x 0 = x 1} ∨ H = {x | x 1 < x 0} := hsh0
  let G : Set (Fin 3 → ℝ) := {x |
    (x 0 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ≤ x 0) ∧
    ((fun j : Fin 2 => x (axes02 j)) ∈ S1 ∧ x 1 ∈ τ1 1) ∧
    ((fun j : Fin 2 => x (axes12 j)) ∈ S2 ∧ x 0 ∈ τ2 0) ∧
    x ∈ H}
  have hFG : {x ∈ myX | (∀ a : Fin myCyls.length, x ∈ sc a) ∧
      (∀ b : Fin myHs.length, x ∈ sh b)} = G := by
    ext x
    change (x ∈ myX ∧ (∀ a : Fin 2, x ∈ sc a) ∧ (∀ b : Fin 1, x ∈ sh b)) ↔ x ∈ G
    rw [mem_myX_iff, Fin.forall_fin_two, Fin.forall_fin_one]
    have ha0 : x ∈ sc (0 : Fin 2) ↔ (fun j => x (axes02 j)) ∈ S1 ∧ x 1 ∈ τ1 1 := by
      rw [show sc (0 : Fin 2) = _ from hsc0_eq]
      change ((fun j => x (axes02 j)) ∈ S1 ∧ ∀ i, i ∉ Set.range axes02 → x i ∈ τ1 i) ↔ _
      simp only [range_axes02, forall_eq]
    have ha1 : x ∈ sc (1 : Fin 2) ↔
        (fun j => x (axes12 j)) ∈ S2 ∧ x 0 ∈ τ2 0 := by
      rw [show sc (1 : Fin 2) = _ from hsc1_eq]
      change ((fun j => x (axes12 j)) ∈ S2 ∧ ∀ i, i ∉ Set.range axes12 → x i ∈ τ2 i) ↔ _
      simp only [range_axes12, forall_eq]
    change (x 0 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ≤ x 0) ∧
        (x ∈ sc (0 : Fin 2) ∧ x ∈ sc (1 : Fin 2)) ∧ x ∈ H ↔
      (x 0 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 1 ≤ x 0) ∧
        ((fun j => x (axes02 j)) ∈ S1 ∧ x 1 ∈ τ1 1) ∧
        ((fun j => x (axes12 j)) ∈ S2 ∧ x 0 ∈ τ2 0) ∧ x ∈ H
    rw [ha0, ha1]
    simp only [and_assoc]
  rw [hFG] at hne hle ⊢
  have excl_t : ∀ {t : Set ℝ} {v : ℝ}, t ∈ intervalStrata → v ∈ t → v ∈ Set.Ioo (-1 : ℝ) 1 →
      t = Set.Ioo (-1 : ℝ) 1 := by
    intro t v ht hv hioo
    rcases ht with rfl | rfl | rfl
    · rw [Set.mem_singleton_iff] at hv; linarith [hioo.1]
    · rfl
    · rw [Set.mem_singleton_iff] at hv; linarith [hioo.2]
  have s1_cases : S1 = sOpen ∨ S1 = sPp ∨ S1 = sPm ∨ S1 = sSp ∨ S1 = sSm :=
    diskStrata_two_cases hS1
  have s2_cases : S2 = sOpen ∨ S2 = sPp ∨ S2 = sPm ∨ S2 = sSp ∨ S2 = sSm :=
    diskStrata_two_cases hS2
  rcases hne with ⟨w, hw⟩
  rcases s1_cases with rfl | rfl | rfl | rfl | rfl
  · have hw1 : w 0 ^ 2 + w 2 ^ 2 < 1 := hw.2.1.1
    have ht2_eq : τ2 0 = Set.Ioo (-1 : ℝ) 1 := excl_t ht2 hw.2.2.1.2 (ioo_of_sq_lt hw1)
    rcases s2_cases with rfl | rfl | rfl | rfl | rfl
    · have hw2 : w 1 ^ 2 + w 2 ^ 2 < 1 := hw.2.2.1.1
      have ht1_eq : τ1 1 = Set.Ioo (-1 : ℝ) 1 := excl_t ht1 hw.2.1.2 (ioo_of_sq_lt hw2)
      rcases hH0 with hH | hH
      · right; right; right; right; right; right; left
        ext x; dsimp only [G, fFeq]; rw [ht1_eq, ht2_eq, hH]
        change (_ ∧ (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ _) ∧ (x 1 ^ 2 + x 2 ^ 2 < 1 ∧ _) ∧ x 0 = x 1) ↔
          (x 0 = x 1 ∧ x 0 ^ 2 + x 2 ^ 2 < 1)
        refine ⟨fun ⟨_, ⟨h1, _⟩, _, heq⟩ => ⟨heq, h1⟩, fun ⟨heq, h1⟩ => ?_⟩
        have h2 : x 1 ^ 2 + x 2 ^ 2 < 1 := heq ▸ h1
        exact ⟨⟨le_of_lt h1, le_of_lt h2, le_of_eq heq.symm⟩,
          ⟨h1, ioo_of_sq_lt h2⟩, ⟨h2, ioo_of_sq_lt h1⟩, heq⟩
      · right; right; right; right; right; right; right
        ext x; dsimp only [G, fInt]; rw [ht1_eq, ht2_eq, hH]
        change (_ ∧ (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ _) ∧ (x 1 ^ 2 + x 2 ^ 2 < 1 ∧ _) ∧ x 1 < x 0) ↔
          (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 < x 0)
        exact ⟨fun ⟨_, ⟨h1, _⟩, ⟨h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩,
          fun ⟨h1, h2, h3⟩ => ⟨⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩,
            ⟨h1, ioo_of_sq_lt h2⟩, ⟨h2, ioo_of_sq_lt h1⟩, h3⟩⟩
    · exact absurd hle (not_vmm_le_of_x1_nonneg fun x hx => by
        have : x 1 = 1 := hx.2.2.1.1.1; linarith)
    · right; left
      have hwp : w 1 = -1 ∧ w 2 = 0 := hw.2.2.1.1
      have ht1_eq : τ1 1 = {-1} := by
        have hv : w 1 ∈ τ1 1 := hw.2.1.2
        rcases ht1 with ht | ht | ht
        · exact ht
        · rw [ht] at hv; linarith [hv.1, hwp.1]
        · rw [ht, Set.mem_singleton_iff] at hv; linarith [hwp.1]
      have hH_eq : H = {x | x 1 < x 0} := by
        have hv : w ∈ H := hw.2.2.2
        rcases hH0 with hH | hH
        · rw [hH] at hv; have : w 0 = w 1 := hv; linarith [(ioo_of_sq_lt hw1).1, hwp.1]
        · exact hH
      ext x; dsimp only [G, fEB]; rw [ht1_eq, ht2_eq, hH_eq]
      change (_ ∧ (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 ∈ ({-1} : Set ℝ)) ∧
        ((x 1 = -1 ∧ x 2 = 0) ∧ x 0 ∈ Set.Ioo (-1 : ℝ) 1) ∧ x 1 < x 0) ↔
        (x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 = -1 ∧ x 2 = 0)
      exact ⟨fun ⟨_, _, ⟨⟨h1, h2⟩, h0⟩, _⟩ => ⟨h0, h1, h2⟩,
        fun ⟨h0, h1, h2⟩ => ⟨⟨by nlinarith [h0.1, h0.2], by nlinarith, by linarith [h0.1]⟩,
          ⟨by nlinarith [h0.1, h0.2], Set.mem_singleton_iff.mpr h1⟩,
          ⟨⟨h1, h2⟩, h0⟩, by linarith [h0.1]⟩⟩
    · right; right; right; right; left
      have hws : w 1 ^ 2 + w 2 ^ 2 = 1 ∧ 0 < w 2 := hw.2.2.1.1
      have ht1_eq := excl_t ht1 hw.2.1.2 (ioo_of_sq_eq_ne hws.1 (ne_of_gt hws.2))
      have hH_eq : H = {x | x 1 < x 0} := by
        have hv : w ∈ H := hw.2.2.2
        rcases hH0 with hH | hH
        · rw [hH] at hv; have heq : w 0 = w 1 := hv; rw [heq] at hw1; linarith [hws.1]
        · exact hH
      ext x; dsimp only [G, fF2p]; rw [ht1_eq, ht2_eq, hH_eq]
      change (_ ∧ (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ _) ∧
        ((x 1 ^ 2 + x 2 ^ 2 = 1 ∧ 0 < x 2) ∧ _) ∧ x 1 < x 0) ↔
        (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 ^ 2 + x 2 ^ 2 = 1 ∧ 0 < x 2 ∧ x 1 < x 0)
      exact ⟨fun ⟨_, ⟨h1, _⟩, ⟨⟨h2, hz⟩, _⟩, h3⟩ => ⟨h1, h2, hz, h3⟩,
        fun ⟨h1, h2, hz, h3⟩ => ⟨⟨le_of_lt h1, le_of_eq h2, le_of_lt h3⟩,
          ⟨h1, ioo_of_sq_eq_ne h2 (ne_of_gt hz)⟩, ⟨⟨h2, hz⟩, ioo_of_sq_lt h1⟩, h3⟩⟩
    · right; right; right; right; right; left
      have hws : w 1 ^ 2 + w 2 ^ 2 = 1 ∧ w 2 < 0 := hw.2.2.1.1
      have ht1_eq := excl_t ht1 hw.2.1.2 (ioo_of_sq_eq_ne hws.1 (ne_of_lt hws.2))
      have hH_eq : H = {x | x 1 < x 0} := by
        have hv : w ∈ H := hw.2.2.2
        rcases hH0 with hH | hH
        · rw [hH] at hv; have heq : w 0 = w 1 := hv; rw [heq] at hw1; linarith [hws.1]
        · exact hH
      ext x; dsimp only [G, fF2m]; rw [ht1_eq, ht2_eq, hH_eq]
      change (_ ∧ (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ _) ∧
        ((x 1 ^ 2 + x 2 ^ 2 = 1 ∧ x 2 < 0) ∧ _) ∧ x 1 < x 0) ↔
        (x 0 ^ 2 + x 2 ^ 2 < 1 ∧ x 1 ^ 2 + x 2 ^ 2 = 1 ∧ x 2 < 0 ∧ x 1 < x 0)
      exact ⟨fun ⟨_, ⟨h1, _⟩, ⟨⟨h2, hz⟩, _⟩, h3⟩ => ⟨h1, h2, hz, h3⟩,
        fun ⟨h1, h2, hz, h3⟩ => ⟨⟨le_of_lt h1, le_of_eq h2, le_of_lt h3⟩,
          ⟨h1, ioo_of_sq_eq_ne h2 (ne_of_lt hz)⟩, ⟨⟨h2, hz⟩, ioo_of_sq_lt h1⟩, h3⟩⟩
  · exact absurd hle (not_vmm_le_of_x0_nonneg fun x hx => by
      have : x 0 = 1 := hx.2.1.1.1; linarith)
  · left
    have sub : ∀ x ∈ G, x ∈ fVmm := fun x hx => by
      have hp : x 0 = -1 ∧ x 2 = 0 := hx.2.1.1
      exact ⟨hp.1, by nlinarith [hx.1.2.1, hx.1.2.2, hp.1, hp.2], hp.2⟩
    ext x
    refine ⟨sub x, fun hx => ?_⟩
    have hxw : x = w := by
      rcases hx with ⟨a0, a1, a2⟩; rcases sub w hw with ⟨b0, b1, b2⟩
      ext i; fin_cases i
      · exact a0.trans b0.symm
      · exact a1.trans b1.symm
      · exact a2.trans b2.symm
    exact hxw ▸ hw
  · rcases hH0 with hH | hH
    · right; right; left
      have hws : w 0 ^ 2 + w 2 ^ 2 = 1 ∧ 0 < w 2 := hw.2.1.1
      have hweq : w 0 = w 1 := by have hv := hw.2.2.2; rw [hH] at hv; exact hv
      have hx0w := ioo_of_sq_eq_ne hws.1 (ne_of_gt hws.2)
      have ht2_eq := excl_t ht2 hw.2.2.1.2 hx0w
      have ht1_eq := excl_t ht1 hw.2.1.2 (hweq ▸ hx0w)
      have hwsq1 : w 1 ^ 2 + w 2 ^ 2 = 1 := hweq ▸ hws.1
      have hS2_eq : S2 = sSp := by
        have hv := hw.2.2.1.1
        rcases s2_cases with hs | hs | hs | hs | hs
        · rw [hs] at hv; change w 1 ^ 2 + w 2 ^ 2 < 1 at hv; linarith
        · rw [hs] at hv; change w 1 = 1 ∧ w 2 = 0 at hv; linarith [hv.2, hws.2]
        · rw [hs] at hv; change w 1 = -1 ∧ w 2 = 0 at hv; linarith [hv.2, hws.2]
        · exact hs
        · rw [hs] at hv; change w 1 ^ 2 + w 2 ^ 2 = 1 ∧ w 2 < 0 at hv; linarith [hv.2, hws.2]
      ext x; dsimp only [G, fEdp]; rw [ht1_eq, ht2_eq, hS2_eq, hH]
      change (_ ∧ ((x 0 ^ 2 + x 2 ^ 2 = 1 ∧ 0 < x 2) ∧ _) ∧
        ((x 1 ^ 2 + x 2 ^ 2 = 1 ∧ 0 < x 2) ∧ _) ∧ x 0 = x 1) ↔
        (x 0 = x 1 ∧ x 0 ^ 2 + x 2 ^ 2 = 1 ∧ 0 < x 2)
      refine ⟨fun ⟨_, ⟨⟨h1, hz⟩, _⟩, _, heq⟩ => ⟨heq, h1, hz⟩, fun ⟨heq, h1, hz⟩ => ?_⟩
      have hx0 := ioo_of_sq_eq_ne h1 (ne_of_gt hz)
      have h2 : x 1 ^ 2 + x 2 ^ 2 = 1 := heq ▸ h1
      exact ⟨⟨le_of_eq h1, le_of_eq h2, le_of_eq heq.symm⟩,
        ⟨⟨h1, hz⟩, heq ▸ hx0⟩, ⟨⟨h2, hz⟩, hx0⟩, heq⟩
    · exact absurd hle (not_vmm_le_of_x0_nonneg fun x hx => by
        have hp : x 0 ^ 2 + x 2 ^ 2 = 1 ∧ 0 < x 2 := hx.2.1.1
        have hlt : x 1 < x 0 := by have hv := hx.2.2.2; rw [hH] at hv; exact hv
        by_contra hn; nlinarith [hx.1.2.1, hp.1])
  · rcases hH0 with hH | hH
    · right; right; right; left
      have hws : w 0 ^ 2 + w 2 ^ 2 = 1 ∧ w 2 < 0 := hw.2.1.1
      have hweq : w 0 = w 1 := by have hv := hw.2.2.2; rw [hH] at hv; exact hv
      have hx0w := ioo_of_sq_eq_ne hws.1 (ne_of_lt hws.2)
      have ht2_eq := excl_t ht2 hw.2.2.1.2 hx0w
      have ht1_eq := excl_t ht1 hw.2.1.2 (hweq ▸ hx0w)
      have hwsq1 : w 1 ^ 2 + w 2 ^ 2 = 1 := hweq ▸ hws.1
      have hS2_eq : S2 = sSm := by
        have hv := hw.2.2.1.1
        rcases s2_cases with hs | hs | hs | hs | hs
        · rw [hs] at hv; change w 1 ^ 2 + w 2 ^ 2 < 1 at hv; linarith
        · rw [hs] at hv; change w 1 = 1 ∧ w 2 = 0 at hv; linarith [hv.2, hws.2]
        · rw [hs] at hv; change w 1 = -1 ∧ w 2 = 0 at hv; linarith [hv.2, hws.2]
        · rw [hs] at hv; change w 1 ^ 2 + w 2 ^ 2 = 1 ∧ 0 < w 2 at hv; linarith [hv.2, hws.2]
        · exact hs
      ext x; dsimp only [G, fEdm]; rw [ht1_eq, ht2_eq, hS2_eq, hH]
      change (_ ∧ ((x 0 ^ 2 + x 2 ^ 2 = 1 ∧ x 2 < 0) ∧ _) ∧
        ((x 1 ^ 2 + x 2 ^ 2 = 1 ∧ x 2 < 0) ∧ _) ∧ x 0 = x 1) ↔
        (x 0 = x 1 ∧ x 0 ^ 2 + x 2 ^ 2 = 1 ∧ x 2 < 0)
      refine ⟨fun ⟨_, ⟨⟨h1, hz⟩, _⟩, _, heq⟩ => ⟨heq, h1, hz⟩, fun ⟨heq, h1, hz⟩ => ?_⟩
      have hx0 := ioo_of_sq_eq_ne h1 (ne_of_lt hz)
      have h2 : x 1 ^ 2 + x 2 ^ 2 = 1 := heq ▸ h1
      exact ⟨⟨le_of_eq h1, le_of_eq h2, le_of_eq heq.symm⟩,
        ⟨⟨h1, hz⟩, heq ▸ hx0⟩, ⟨⟨h2, hz⟩, hx0⟩, heq⟩
    · exact absurd hle (not_vmm_le_of_x0_nonneg fun x hx => by
        have hp : x 0 ^ 2 + x 2 ^ 2 = 1 ∧ x 2 < 0 := hx.2.1.1
        have hlt : x 1 < x 0 := by have hv := hx.2.2.2; rw [hH] at hv; exact hv
        by_contra hn; nlinarith [hx.1.2.1, hp.1])

private lemma dist_pt3_le {x : Fin 3 → ℝ} {a b c r : ℝ} (hr : 0 ≤ r)
    (h0 : |x 0 - a| ≤ r) (h1 : |x 1 - b| ≤ r) (h2 : |x 2 - c| ≤ r) :
    dist x (pt3 a b c) ≤ r := by
  refine (dist_pi_le_iff hr).mpr fun i => ?_
  fin_cases i <;> simpa [Real.dist_eq, abs_sub_comm]

private lemma mem_closure_of_approx {F : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ y ∈ F, dist x y < ε) : x ∈ closure F :=
  Metric.mem_closure_iff.mpr fun ε hε => h ε hε

private lemma sqrt_one_sub_sq_close {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    1 - Real.sqrt (1 - δ ^ 2) ≤ δ := by
  have hnn : 0 ≤ 1 - δ := by linarith
  have hsq : (1 - δ) ^ 2 ≤ 1 - δ ^ 2 := by nlinarith
  have := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hnn] at this
  linarith

private lemma vmm_eq_singleton : fVmm = {pt3 (-1) (-1) 0} := by
  ext x; simp only [fVmm, Set.mem_ofPred, Set.mem_singleton_iff]
  refine ⟨fun ⟨h0, h1, h2⟩ => ?_, fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩
  ext i; fin_cases i <;> simp [pt3, h0, h1, h2]

private lemma le_vmm_eq {F : Set (Fin 3 → ℝ)} (hne : F.Nonempty) (hle : faceLE F fVmm) :
    F = fVmm := by
  unfold faceLE at hle
  rw [vmm_eq_singleton] at hle ⊢
  rw [closure_singleton] at hle
  rcases hne with ⟨x, hx⟩
  refine Set.Subset.antisymm hle (Set.singleton_subset_iff.mpr ?_)
  have hx' : x = pt3 (-1) (-1) 0 := Set.mem_singleton_iff.mp (hle hx)
  exact hx' ▸ hx

private lemma vmm_le_EB : faceLE fVmm fEB := by
  unfold faceLE
  rw [vmm_eq_singleton, Set.singleton_subset_iff]
  refine mem_closure_of_approx fun ε hε => ?_
  let δ := min (ε / 2) 1
  have hδ0 : 0 < δ := lt_min (half_pos hε) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  refine ⟨pt3 (-1 + δ) (-1) 0,
    ⟨⟨by simp only [pt3_0]; linarith, by simp only [pt3_0]; linarith⟩, rfl, rfl⟩,
    lt_of_le_of_lt (dist_pt3_le (le_of_lt hδ0) ?_ ?_ ?_) hδε⟩
  · simp only [pt3_0]; rw [show (-1 : ℝ) - (-1 + δ) = -δ by ring, abs_neg, abs_of_pos hδ0]
  · simp only [pt3_1, sub_self, abs_zero]; exact le_of_lt hδ0
  · simp only [pt3_2, sub_self, abs_zero]; exact le_of_lt hδ0

private lemma vmm_le_Edp : faceLE fVmm fEdp := by
  unfold faceLE
  rw [vmm_eq_singleton, Set.singleton_subset_iff]
  refine mem_closure_of_approx fun ε hε => ?_
  let δ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let s := Real.sqrt (1 - δ ^ 2)
  have hs2 : s ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hcl : 1 - s ≤ δ := sqrt_one_sub_sq_close hδ0 hδ1
  refine ⟨pt3 (-s) (-s) δ, ⟨rfl, by simp only [pt3_0, pt3_2]; nlinarith, hδ0⟩,
    lt_of_le_of_lt (dist_pt3_le (le_of_lt hδ0) ?_ ?_ ?_) hδε⟩
  · simp only [pt3_0]; rw [show (-1 : ℝ) - -s = -(1 - s) by ring, abs_neg,
      abs_of_nonneg (by linarith)]; exact hcl
  · simp only [pt3_1]; rw [show (-1 : ℝ) - -s = -(1 - s) by ring, abs_neg,
      abs_of_nonneg (by linarith)]; exact hcl
  · simp only [pt3_2, zero_sub, abs_neg, abs_of_pos hδ0]; exact le_rfl

private lemma vmm_le_Edm : faceLE fVmm fEdm := by
  unfold faceLE
  rw [vmm_eq_singleton, Set.singleton_subset_iff]
  refine mem_closure_of_approx fun ε hε => ?_
  let δ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let s := Real.sqrt (1 - δ ^ 2)
  have hs2 : s ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hcl : 1 - s ≤ δ := sqrt_one_sub_sq_close hδ0 hδ1
  refine ⟨pt3 (-s) (-s) (-δ),
    ⟨rfl, by simp only [pt3_0, pt3_2]; nlinarith, by simp only [pt3_2]; linarith⟩,
    lt_of_le_of_lt (dist_pt3_le (le_of_lt hδ0) ?_ ?_ ?_) hδε⟩
  · simp only [pt3_0]; rw [show (-1 : ℝ) - -s = -(1 - s) by ring, abs_neg,
      abs_of_nonneg (by linarith)]; exact hcl
  · simp only [pt3_1]; rw [show (-1 : ℝ) - -s = -(1 - s) by ring, abs_neg,
      abs_of_nonneg (by linarith)]; exact hcl
  · simp only [pt3_2, sub_neg_eq_add, zero_add, abs_of_pos hδ0]; exact le_rfl

private lemma EB_le_F2p : faceLE fEB fF2p := by
  rintro x ⟨⟨ha, hb⟩, h1, h2⟩
  have hgap : 0 < 1 - x 0 ^ 2 := by nlinarith
  refine mem_closure_of_approx fun ε hε => ?_
  let δ := min (min (ε / 2) (1 / 2)) (min ((x 0 + 1) / 2) (Real.sqrt ((1 - x 0 ^ 2) / 2)))
  have hδ0 : 0 < δ := lt_min (lt_min (half_pos hε)
      (by norm_num [pt3_0, pt3_1, pt3_2]))
    (lt_min (by linarith) (Real.sqrt_pos.mpr (half_pos hgap)))
  have hδ1 : δ < 1 :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
  have hδε : δ < ε :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hε)
  have hδa : δ < x 0 + 1 :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  have hδsq : δ ^ 2 < 1 - x 0 ^ 2 := by
    have hle : δ ≤ Real.sqrt ((1 - x 0 ^ 2) / 2) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have := mul_self_le_mul_self (le_of_lt hδ0) hle
    rw [← sq, ← sq, Real.sq_sqrt (le_of_lt (half_pos hgap))] at this
    linarith
  let s := Real.sqrt (1 - δ ^ 2)
  have hs2 : s ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hcl : 1 - s ≤ δ := sqrt_one_sub_sq_close hδ0 hδ1
  refine ⟨pt3 (x 0) (-s) δ,
    ⟨by simp only [pt3_0, pt3_2]; nlinarith, by simp only [pt3_1, pt3_2]; nlinarith,
      hδ0, by simp only [pt3_0, pt3_1]; linarith⟩,
    lt_of_le_of_lt (dist_pt3_le (le_of_lt hδ0) ?_ ?_ ?_) hδε⟩
  · simp [le_of_lt hδ0]
  · simp only [h1]; rw [show (-1 : ℝ) - -s = -(1 - s) by ring, abs_neg,
      abs_of_nonneg (by linarith)]; exact hcl
  · simp [h2, abs_of_pos hδ0]

private lemma EB_le_F2m : faceLE fEB fF2m := by
  rintro x ⟨⟨ha, hb⟩, h1, h2⟩
  have hgap : 0 < 1 - x 0 ^ 2 := by nlinarith
  refine mem_closure_of_approx fun ε hε => ?_
  let δ := min (min (ε / 2) (1 / 2)) (min ((x 0 + 1) / 2) (Real.sqrt ((1 - x 0 ^ 2) / 2)))
  have hδ0 : 0 < δ := lt_min (lt_min (half_pos hε)
      (by norm_num [pt3_0, pt3_1, pt3_2]))
    (lt_min (by linarith) (Real.sqrt_pos.mpr (half_pos hgap)))
  have hδ1 : δ < 1 :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
  have hδε : δ < ε :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hε)
  have hδa : δ < x 0 + 1 :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  have hδsq : δ ^ 2 < 1 - x 0 ^ 2 := by
    have hle : δ ≤ Real.sqrt ((1 - x 0 ^ 2) / 2) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have := mul_self_le_mul_self (le_of_lt hδ0) hle
    rw [← sq, ← sq, Real.sq_sqrt (le_of_lt (half_pos hgap))] at this
    linarith
  let s := Real.sqrt (1 - δ ^ 2)
  have hs2 : s ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hcl : 1 - s ≤ δ := sqrt_one_sub_sq_close hδ0 hδ1
  refine ⟨pt3 (x 0) (-s) (-δ),
    ⟨by simp only [pt3_0, pt3_2]; nlinarith, by simp only [pt3_1, pt3_2]; nlinarith,
      by simp only [pt3_2]; linarith, by simp only [pt3_0, pt3_1]; linarith⟩,
    lt_of_le_of_lt (dist_pt3_le (le_of_lt hδ0) ?_ ?_ ?_) hδε⟩
  · simp [le_of_lt hδ0]
  · simp only [h1]; rw [show (-1 : ℝ) - -s = -(1 - s) by ring, abs_neg,
      abs_of_nonneg (by linarith)]; exact hcl
  · simp [h2, abs_of_pos hδ0]

private lemma Edp_le_Feq : faceLE fEdp fFeq := by
  rintro x ⟨heq, hsq, _⟩
  refine mem_closure_of_approx fun ε hε => ?_
  let δ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε)
      (by norm_num [pt3_0, pt3_1, pt3_2])
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _)
      (by norm_num [pt3_0, pt3_1, pt3_2])
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hsc : (1 - δ) ^ 2 < 1 := by nlinarith
  have hx0 : |x 0| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (x 2)], by nlinarith [sq_nonneg (x 2)]⟩
  have hx2 : |x 2| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith [sq_nonneg (x 0)]⟩
  refine ⟨pt3 ((1 - δ) * x 0) ((1 - δ) * x 0) ((1 - δ) * x 2),
    ⟨rfl, by calc ((1 - δ) * x 0) ^ 2 + ((1 - δ) * x 2) ^ 2
        = (1 - δ) ^ 2 * (x 0 ^ 2 + x 2 ^ 2) := by ring
      _ = (1 - δ) ^ 2 := by rw [hsq, mul_one]
      _ < 1 := hsc⟩,
    lt_of_le_of_lt (dist_pt3_le (le_of_lt hδ0) ?_ ?_ ?_) hδε⟩
  · rw [show x 0 - (1 - δ) * x 0 = δ * x 0 by ring, abs_mul, abs_of_pos hδ0]
    exact mul_le_of_le_one_right (le_of_lt hδ0) hx0
  · rw [← heq, show x 0 - (1 - δ) * x 0 = δ * x 0 by ring, abs_mul, abs_of_pos hδ0]
    exact mul_le_of_le_one_right (le_of_lt hδ0) hx0
  · rw [show x 2 - (1 - δ) * x 2 = δ * x 2 by ring, abs_mul, abs_of_pos hδ0]
    exact mul_le_of_le_one_right (le_of_lt hδ0) hx2

private lemma Edm_le_Feq : faceLE fEdm fFeq := by
  rintro x ⟨heq, hsq, _⟩
  refine mem_closure_of_approx fun ε hε => ?_
  let δ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε)
      (by norm_num [pt3_0, pt3_1, pt3_2])
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _)
      (by norm_num [pt3_0, pt3_1, pt3_2])
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hsc : (1 - δ) ^ 2 < 1 := by nlinarith
  have hx0 : |x 0| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (x 2)], by nlinarith [sq_nonneg (x 2)]⟩
  have hx2 : |x 2| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith [sq_nonneg (x 0)]⟩
  refine ⟨pt3 ((1 - δ) * x 0) ((1 - δ) * x 0) ((1 - δ) * x 2),
    ⟨rfl, by calc ((1 - δ) * x 0) ^ 2 + ((1 - δ) * x 2) ^ 2
        = (1 - δ) ^ 2 * (x 0 ^ 2 + x 2 ^ 2) := by ring
      _ = (1 - δ) ^ 2 := by rw [hsq, mul_one]
      _ < 1 := hsc⟩,
    lt_of_le_of_lt (dist_pt3_le (le_of_lt hδ0) ?_ ?_ ?_) hδε⟩
  · rw [show x 0 - (1 - δ) * x 0 = δ * x 0 by ring, abs_mul, abs_of_pos hδ0]
    exact mul_le_of_le_one_right (le_of_lt hδ0) hx0
  · rw [← heq, show x 0 - (1 - δ) * x 0 = δ * x 0 by ring, abs_mul, abs_of_pos hδ0]
    exact mul_le_of_le_one_right (le_of_lt hδ0) hx0
  · rw [show x 2 - (1 - δ) * x 2 = δ * x 2 by ring, abs_mul, abs_of_pos hδ0]
    exact mul_le_of_le_one_right (le_of_lt hδ0) hx2

private lemma myX_le_Int : faceLE myX fInt := by
  intro x hx
  rcases (mem_myX_iff x).mp hx with ⟨h1, h2, h3⟩
  refine mem_closure_of_approx fun ε hε => ?_
  let δ := min (ε / 4) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by linarith)
      (by norm_num [pt3_0, pt3_1, pt3_2])
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  have h2δ : 2 * δ < ε := by
    have : δ ≤ ε / 4 := min_le_left _ _; linarith
  have hx0 : |x 0| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (x 2)], by nlinarith [sq_nonneg (x 2)]⟩
  have hx1 : |x 1| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (x 2)], by nlinarith [sq_nonneg (x 2)]⟩
  have hx2 : |x 2| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith [sq_nonneg (x 0)]⟩
  let a := (1 - 2 * δ) * x 0 + δ / 2
  let b := (1 - 2 * δ) * x 1 - δ / 2
  let c := (1 - 2 * δ) * x 2
  have ha2 : a ^ 2 + c ^ 2 < 1 := by
    have hbd : |(1 - 2 * δ) * x 0| ≤ 1 - 2 * δ := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) hx0
    have hsum : ((1 - 2 * δ) * x 0) ^ 2 + c ^ 2 ≤ (1 - 2 * δ) ^ 2 := by
      calc ((1 - 2 * δ) * x 0) ^ 2 + ((1 - 2 * δ) * x 2) ^ 2
          = (1 - 2 * δ) ^ 2 * (x 0 ^ 2 + x 2 ^ 2) := by ring
        _ ≤ (1 - 2 * δ) ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (1 - 2 * δ) ^ 2 := mul_one _
    rcases abs_le.mp hbd with ⟨hl, hr⟩
    dsimp only [a, b, c] at hsum ⊢
    nlinarith [sq_nonneg δ]
  have hb2 : b ^ 2 + c ^ 2 < 1 := by
    have hbd : |(1 - 2 * δ) * x 1| ≤ 1 - 2 * δ := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) hx1
    have hsum : ((1 - 2 * δ) * x 1) ^ 2 + c ^ 2 ≤ (1 - 2 * δ) ^ 2 := by
      calc ((1 - 2 * δ) * x 1) ^ 2 + ((1 - 2 * δ) * x 2) ^ 2
          = (1 - 2 * δ) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) := by ring
        _ ≤ (1 - 2 * δ) ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = (1 - 2 * δ) ^ 2 := mul_one _
    rcases abs_le.mp hbd with ⟨hl, hr⟩
    dsimp only [a, b, c] at hsum ⊢
    nlinarith [sq_nonneg δ]
  have hba : b < a := by
    have : (1 - 2 * δ) * x 1 ≤ (1 - 2 * δ) * x 0 := mul_le_mul_of_nonneg_left h3 (by linarith)
    dsimp only [a, b]; linarith
  refine ⟨pt3 a b c, ⟨ha2, hb2, hba⟩,
    lt_of_le_of_lt (dist_pt3_le (by linarith : 0 ≤ 3 * δ) ?_ ?_ ?_) (by
      have : δ ≤ ε / 4 := min_le_left _ _; linarith)⟩
  · have : |x 0 - a| = |2 * δ * x 0 - δ / 2| := by dsimp only [a]; congr 1; ring
    rw [this]; rcases abs_le.mp hx0 with ⟨l, r⟩; rw [abs_le]; constructor <;> nlinarith
  · have : |x 1 - b| = |2 * δ * x 1 + δ / 2| := by dsimp only [b]; congr 1; ring
    rw [this]; rcases abs_le.mp hx1 with ⟨l, r⟩; rw [abs_le]; constructor <;> nlinarith
  · have : |x 2 - c| = |2 * δ * x 2| := by dsimp only [c]; congr 1; ring
    rw [this]; rcases abs_le.mp hx2 with ⟨l, r⟩; rw [abs_le]; constructor <;> nlinarith

private lemma faceLE_trans {A B C : Set (Fin 3 → ℝ)} (h1 : faceLE A B) (h2 : faceLE B C) :
    faceLE A C :=
  h1.trans (closure_minimal h2 isClosed_closure)

private lemma faceLE_refl (A : Set (Fin 3 → ℝ)) : faceLE A A := subset_closure

private lemma sub_myX_of_mem {F : Set (Fin 3 → ℝ)} (hF : F ∈ myP) : F ⊆ myX := by
  rcases hF with ⟨_, _, _, _, _, rfl⟩; exact fun _ hx => hx.1

private lemma le_fInt_of_mem {F : Set (Fin 3 → ℝ)} (hF : F ∈ myP) : faceLE F fInt :=
  (sub_myX_of_mem hF).trans myX_le_Int

private lemma not_le_of_closed {A B K : Set (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (hp : p ∈ A) (hK : IsClosed K) (hB : B ⊆ K) (hnot : p ∉ K) : ¬ faceLE A B :=
  fun h => hnot (closure_minimal hB hK (h hp))

private lemma cl_eq01 : IsClosed {x : Fin 3 → ℝ | x 0 = x 1} :=
  isClosed_eq (continuous_apply 0) (continuous_apply 1)
private lemma cl_x1_le0 : IsClosed {x : Fin 3 → ℝ | x 1 ≤ 0} :=
  isClosed_le (continuous_apply 1) continuous_const
private lemma cl_x2_eq0 : IsClosed {x : Fin 3 → ℝ | x 2 = 0} :=
  isClosed_eq (continuous_apply 2) continuous_const
private lemma cl_x2_le0 : IsClosed {x : Fin 3 → ℝ | x 2 ≤ 0} :=
  isClosed_le (continuous_apply 2) continuous_const
private lemma cl_x2_ge0 : IsClosed {x : Fin 3 → ℝ | 0 ≤ x 2} :=
  isClosed_le continuous_const (continuous_apply 2)
private lemma cl_s0_eq1 : IsClosed {x : Fin 3 → ℝ | x 0 ^ 2 + x 2 ^ 2 = 1} :=
  isClosed_eq (((continuous_apply 0).pow 2).add ((continuous_apply 2).pow 2)) continuous_const
private lemma cl_s1_eq1 : IsClosed {x : Fin 3 → ℝ | x 1 ^ 2 + x 2 ^ 2 = 1} :=
  isClosed_eq (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)) continuous_const

private lemma f2p_x1_le0 : fF2p ⊆ {x : Fin 3 → ℝ | x 1 ≤ 0} := by
  rintro x ⟨h1, h2, _, h3⟩; change x 1 ≤ 0; by_contra h; nlinarith
private lemma f2m_x1_le0 : fF2m ⊆ {x : Fin 3 → ℝ | x 1 ≤ 0} := by
  rintro x ⟨h1, h2, _, h3⟩; change x 1 ≤ 0; by_contra h; nlinarith

-- Incomparability across the two components {fEB, fF2p, fF2m} and {fEdp, fEdm, fFeq}
private lemma not_left_le_right {A B : Set (Fin 3 → ℝ)}
    (hA : A = fEB ∨ A = fF2p ∨ A = fF2m) (hB : B = fEdp ∨ B = fEdm ∨ B = fFeq) :
    ¬ faceLE A B := by
  have hBsub : B ⊆ {x : Fin 3 → ℝ | x 0 = x 1} := by
    rcases hB with rfl | rfl | rfl <;> exact fun x hx => hx.1
  rcases hA with rfl | rfl | rfl
  · exact not_le_of_closed pEB_mem cl_eq01 hBsub (by norm_num [pt3_0, pt3_1])
  · exact not_le_of_closed pF2p_mem cl_eq01 hBsub (by norm_num [pt3_0, pt3_1, pt3_2])
  · exact not_le_of_closed pF2m_mem cl_eq01 hBsub (by norm_num [pt3_0, pt3_1, pt3_2])

private lemma not_right_le_left {A B : Set (Fin 3 → ℝ)}
    (hA : A = fEdp ∨ A = fEdm ∨ A = fFeq) (hB : B = fEB ∨ B = fF2p ∨ B = fF2m) :
    ¬ faceLE A B := by
  have hBsub : B ⊆ {x : Fin 3 → ℝ | x 1 ≤ 0} := by
    rcases hB with rfl | rfl | rfl
    · exact fun x hx => le_of_lt (by linarith [hx.2.1] : x 1 < 0)
    · exact f2p_x1_le0
    · exact f2m_x1_le0
  rcases hA with rfl | rfl | rfl
  · exact not_le_of_closed pEdp_mem cl_x1_le0 hBsub (by norm_num [pt3_0, pt3_1, pt3_2])
  · exact not_le_of_closed pEdm_mem cl_x1_le0 hBsub (by norm_num [pt3_0, pt3_1, pt3_2])
  · exact not_le_of_closed pFeq_mem cl_x1_le0 hBsub (by norm_num [pt3_0, pt3_1, pt3_2])

private lemma not_cmp {A B : Set (Fin 3 → ℝ)} (h1 : ¬ faceLE A B) (h2 : ¬ faceLE B A) :
    ¬ (faceLE A B ∨ faceLE B A) := fun h => h.elim h1 h2

private lemma not_Edp_le_Edm : ¬ faceLE fEdp fEdm :=
  not_le_of_closed pEdp_mem cl_x2_le0 (fun _ h => le_of_lt h.2.2)
      (by norm_num [pt3_0, pt3_1, pt3_2])
private lemma not_Edm_le_Edp : ¬ faceLE fEdm fEdp :=
  not_le_of_closed pEdm_mem cl_x2_ge0 (fun _ h => le_of_lt h.2.2)
      (by norm_num [pt3_0, pt3_1, pt3_2])
private lemma not_F2p_le_F2m : ¬ faceLE fF2p fF2m :=
  not_le_of_closed pF2p_mem cl_x2_le0 (fun _ h => le_of_lt h.2.2.1)
      (by norm_num [pt3_0, pt3_1, pt3_2])
private lemma not_F2m_le_F2p : ¬ faceLE fF2m fF2p :=
  not_le_of_closed pF2m_mem cl_x2_ge0 (fun _ h => le_of_lt h.2.2.1)
      (by norm_num [pt3_0, pt3_1, pt3_2])
private lemma not_Feq_le_Edp : ¬ faceLE fFeq fEdp :=
  not_le_of_closed pFeq_mem cl_s0_eq1 (fun _ h => h.2.1)
      (by norm_num [pt3_0, pt3_1, pt3_2])
private lemma not_F2p_le_EB : ¬ faceLE fF2p fEB :=
  not_le_of_closed pF2p_mem cl_x2_eq0 (fun _ h => h.2.2)
      (by norm_num [pt3_0, pt3_1, pt3_2])
private lemma not_Int_le_Feq : ¬ faceLE fInt fFeq :=
  not_le_of_closed pInt_mem cl_eq01 (fun _ h => h.1)
      (by norm_num [pt3_0, pt3_1, pt3_2])
private lemma not_Int_le_F2p : ¬ faceLE fInt fF2p :=
  not_le_of_closed pInt_mem cl_s1_eq1 (fun _ h => h.2.1)
      (by norm_num [pt3_0, pt3_1, pt3_2])
private lemma not_EB_le_Vmm : ¬ faceLE fEB fVmm :=
  not_le_of_closed pEB_mem cl_eq01 (fun _ (h : _ ∧ _ ∧ _) => h.1.trans h.2.1.symm)
      (by norm_num [pt3_0, pt3_1, pt3_2])
private lemma not_Edp_le_Vmm : ¬ faceLE fEdp fVmm :=
  not_le_of_closed pEdp_mem cl_x2_eq0 (fun _ h => h.2.2)
      (by norm_num [pt3_0, pt3_1, pt3_2])

private lemma ne_of_nle {A B : Set (Fin 3 → ℝ)} (h : ¬ faceLE A B) : A ≠ B :=
  fun heq => h (heq ▸ faceLE_refl A)

private noncomputable def chainT1 : Finset (Set (Fin 3 → ℝ)) := {fVmm, fEdp, fFeq, fInt}
private noncomputable def chainT2 : Finset (Set (Fin 3 → ℝ)) := {fVmm, fEdm, fFeq, fInt}
private noncomputable def chainT3 : Finset (Set (Fin 3 → ℝ)) := {fVmm, fEB, fF2p, fInt}
private noncomputable def chainT4 : Finset (Set (Fin 3 → ℝ)) := {fVmm, fEB, fF2m, fInt}

private lemma mk_chain4 {a b : Set (Fin 3 → ℝ)} (ha : a ∈ myP) (hb : b ∈ myP)
    (hva : faceLE fVmm a) (hab : faceLE a b) :
    IsFaceChain myP ({fVmm, a, b, fInt} : Finset (Set (Fin 3 → ℝ))) := by
  have hbi : faceLE b fInt := le_fInt_of_mem hb
  have hvb : faceLE fVmm b := faceLE_trans hva hab
  have hvi : faceLE fVmm fInt := le_fInt_of_mem fVmm_mem
  have hai : faceLE a fInt := le_fInt_of_mem ha
  refine ⟨⟨fVmm, by simp⟩, ?_, ?_⟩
  · intro F hF
    rw [Finset.mem_coe] at hF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl | rfl
    exacts [fVmm_mem, ha, hb, fInt_mem]
  · intro F1 h1 F2 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl (faceLE_refl _)
      | exact Or.inl hva | exact Or.inr hva
      | exact Or.inl hab | exact Or.inr hab
      | exact Or.inl hbi | exact Or.inr hbi
      | exact Or.inl hvb | exact Or.inr hvb
      | exact Or.inl hvi | exact Or.inr hvi
      | exact Or.inl hai | exact Or.inr hai

private lemma chainT1_isChain : IsFaceChain myP chainT1 :=
  mk_chain4 fEdp_mem fFeq_mem vmm_le_Edp Edp_le_Feq
private lemma chainT2_isChain : IsFaceChain myP chainT2 :=
  mk_chain4 fEdm_mem fFeq_mem vmm_le_Edm Edm_le_Feq
private lemma chainT3_isChain : IsFaceChain myP chainT3 :=
  mk_chain4 fEB_mem fF2p_mem vmm_le_EB EB_le_F2p
private lemma chainT4_isChain : IsFaceChain myP chainT4 :=
  mk_chain4 fEB_mem fF2m_mem vmm_le_EB EB_le_F2m

private lemma chain_with_vmm_sub {C : Finset (Set (Fin 3 → ℝ))}
    (hC : IsFaceChain myP C) (hv : fVmm ∈ C) :
    C ⊆ chainT1 ∨ C ⊆ chainT2 ∨ C ⊆ chainT3 ∨ C ⊆ chainT4 := by
  rcases hC with ⟨_, hsub, hcmp⟩
  have mem8 : ∀ F ∈ C, F = fVmm ∨ F = fEB ∨ F = fEdp ∨ F = fEdm ∨
      F = fF2p ∨ F = fF2m ∨ F = fFeq ∨ F = fInt := by
    intro F hF
    have hFP : F ∈ myP := hsub hF
    rcases hcmp fVmm hv F hF with hle | hle
    · exact classify_above_vmm hFP hle
    · exact Or.inl (le_vmm_eq hFP.1 hle)
  by_cases hL : ∃ F ∈ C, F = fEB ∨ F = fF2p ∨ F = fF2m
  · rcases hL with ⟨L, hLC, hL3⟩
    have noR : ∀ F ∈ C, ¬ (F = fEdp ∨ F = fEdm ∨ F = fFeq) := fun F hFC hR =>
      not_cmp (not_left_le_right hL3 hR) (not_right_le_left hR hL3) (hcmp L hLC F hFC)
    by_cases hp : fF2p ∈ C
    · right; right; left
      intro F hFC
      rcases mem8 F hFC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [chainT3]
      · simp [chainT3]
      · exact absurd (Or.inl rfl) (noR _ hFC)
      · exact absurd (Or.inr (Or.inl rfl)) (noR _ hFC)
      · simp [chainT3]
      · exact absurd (hcmp fF2p hp fF2m hFC) (not_cmp not_F2p_le_F2m not_F2m_le_F2p)
      · exact absurd (Or.inr (Or.inr rfl)) (noR _ hFC)
      · simp [chainT3]
    · right; right; right
      intro F hFC
      rcases mem8 F hFC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [chainT4]
      · simp [chainT4]
      · exact absurd (Or.inl rfl) (noR _ hFC)
      · exact absurd (Or.inr (Or.inl rfl)) (noR _ hFC)
      · exact absurd hFC hp
      · simp [chainT4]
      · exact absurd (Or.inr (Or.inr rfl)) (noR _ hFC)
      · simp [chainT4]
  · by_cases hp : fEdp ∈ C
    · left
      intro F hFC
      rcases mem8 F hFC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [chainT1]
      · exact absurd ⟨_, hFC, Or.inl rfl⟩ hL
      · simp [chainT1]
      · exact absurd (hcmp fEdp hp fEdm hFC) (not_cmp not_Edp_le_Edm not_Edm_le_Edp)
      · exact absurd ⟨_, hFC, Or.inr (Or.inl rfl)⟩ hL
      · exact absurd ⟨_, hFC, Or.inr (Or.inr rfl)⟩ hL
      · simp [chainT1]
      · simp [chainT1]
    · right; left
      intro F hFC
      rcases mem8 F hFC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [chainT2]
      · exact absurd ⟨_, hFC, Or.inl rfl⟩ hL
      · exact absurd hFC hp
      · simp [chainT2]
      · exact absurd ⟨_, hFC, Or.inr (Or.inl rfl)⟩ hL
      · exact absurd ⟨_, hFC, Or.inr (Or.inr rfl)⟩ hL
      · simp [chainT2]
      · simp [chainT2]

private lemma not_sub_of_mem {α : Type} {A B : Finset α} {x : α} (hx : x ∈ A) (hnot : x ∉ B) :
    ¬ A ⊆ B := fun h => hnot (h hx)

private lemma fEdp_not_T2 : fEdp ∉ chainT2 := by
  simp only [chainT2, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨ne_of_nle not_Edp_le_Vmm, ne_of_nle not_Edp_le_Edm,
    (ne_of_nle not_Feq_le_Edp).symm,
    (ne_of_nle (not_le_of_closed pInt_mem cl_eq01 (fun _ h => h.1)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm⟩

private lemma fEdm_not_T1 : fEdm ∉ chainT1 := by
  simp only [chainT1, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨?_, ne_of_nle not_Edm_le_Edp, ?_, ?_⟩
  · exact ne_of_nle (not_le_of_closed pEdm_mem cl_x2_eq0 (fun _ h => h.2.2)
      (by norm_num [pt3_0, pt3_1, pt3_2]))
  · exact (ne_of_nle (not_le_of_closed pFeq_mem cl_s0_eq1 (fun _ h => h.2.1)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm
  · exact (ne_of_nle (not_le_of_closed pInt_mem cl_eq01 (fun _ h => h.1)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm

private lemma fEdp_not_left (B : Finset (Set (Fin 3 → ℝ))) (hB : B = chainT3 ∨ B = chainT4) :
    fEdp ∉ B := by
  rcases hB with rfl | rfl <;>
    simp only [chainT3, chainT4, Finset.mem_insert, Finset.mem_singleton, not_or] <;>
    refine ⟨ne_of_nle not_Edp_le_Vmm,
      ne_of_nle (not_right_le_left (Or.inl rfl) (Or.inl rfl)),
      ne_of_nle (not_right_le_left (Or.inl rfl) (Or.inr ?_)),
      (ne_of_nle (not_le_of_closed pInt_mem cl_eq01 (fun _ h => h.1)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fEdm_not_left (B : Finset (Set (Fin 3 → ℝ))) (hB : B = chainT3 ∨ B = chainT4) :
    fEdm ∉ B := by
  rcases hB with rfl | rfl <;>
    simp only [chainT3, chainT4, Finset.mem_insert, Finset.mem_singleton, not_or] <;>
    refine ⟨ne_of_nle (not_le_of_closed pEdm_mem cl_x2_eq0 (fun _ h => h.2.2)
      (by norm_num [pt3_0, pt3_1, pt3_2])),
      ne_of_nle (not_right_le_left (Or.inr (Or.inl rfl)) (Or.inl rfl)),
      ne_of_nle (not_right_le_left (Or.inr (Or.inl rfl)) (Or.inr ?_)),
      (ne_of_nle (not_le_of_closed pInt_mem cl_eq01 (fun _ h => h.1)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fFeq_not_left (B : Finset (Set (Fin 3 → ℝ))) (hB : B = chainT3 ∨ B = chainT4) :
    fFeq ∉ B := by
  rcases hB with rfl | rfl <;>
    simp only [chainT3, chainT4, Finset.mem_insert, Finset.mem_singleton, not_or] <;>
    refine ⟨ne_of_nle (not_le_of_closed pFeq_mem cl_x1_le0
        (fun _ (h : _ ∧ _ ∧ _) => show _ ≤ (0 : ℝ) by linarith [h.2.1])
      (by norm_num [pt3_0, pt3_1, pt3_2])),
      ne_of_nle (not_right_le_left (Or.inr (Or.inr rfl)) (Or.inl rfl)),
      ne_of_nle (not_right_le_left (Or.inr (Or.inr rfl)) (Or.inr ?_)),
      (ne_of_nle not_Int_le_Feq).symm⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fF2p_not_T4 : fF2p ∉ chainT4 := by
  simp only [chainT4, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨ne_of_nle (not_le_of_closed pF2p_mem cl_x2_eq0 (fun _ h => h.2.2)
      (by norm_num [pt3_0, pt3_1, pt3_2])),
    ne_of_nle not_F2p_le_EB, ne_of_nle not_F2p_le_F2m,
    (ne_of_nle not_Int_le_F2p).symm⟩

private lemma fF2m_not_T3 : fF2m ∉ chainT3 := by
  simp only [chainT3, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨ne_of_nle (not_le_of_closed pF2m_mem cl_x2_eq0 (fun _ h => h.2.2)
      (by norm_num [pt3_0, pt3_1, pt3_2])),
    ne_of_nle (not_le_of_closed pF2m_mem cl_x2_eq0 (fun _ h => h.2.2)
      (by norm_num [pt3_0, pt3_1, pt3_2])),
    ne_of_nle not_F2m_le_F2p,
    (ne_of_nle (not_le_of_closed pInt_mem cl_s1_eq1 (fun _ h => h.2.1)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm⟩

private lemma maxChain_T1 : IsMaxFaceChain myP chainT1 := by
  refine ⟨chainT1_isChain, fun D hD hsub => ?_⟩
  rcases chain_with_vmm_sub hD (hsub (by simp [chainT1])) with h | h | h | h
  · exact Finset.Subset.antisymm hsub h
  · exact absurd (hsub.trans h) (not_sub_of_mem (by simp [chainT1]) fEdp_not_T2)
  · exact absurd (hsub.trans h) (not_sub_of_mem (by simp [chainT1]) (fEdp_not_left _ (Or.inl rfl)))
  · exact absurd (hsub.trans h) (not_sub_of_mem (by simp [chainT1]) (fEdp_not_left _ (Or.inr rfl)))

private lemma maxChain_T2 : IsMaxFaceChain myP chainT2 := by
  refine ⟨chainT2_isChain, fun D hD hsub => ?_⟩
  rcases chain_with_vmm_sub hD (hsub (by simp [chainT2])) with h | h | h | h
  · exact absurd (hsub.trans h) (not_sub_of_mem (by simp [chainT2]) fEdm_not_T1)
  · exact Finset.Subset.antisymm hsub h
  · exact absurd (hsub.trans h) (not_sub_of_mem (by simp [chainT2]) (fEdm_not_left _ (Or.inl rfl)))
  · exact absurd (hsub.trans h) (not_sub_of_mem (by simp [chainT2]) (fEdm_not_left _ (Or.inr rfl)))

private lemma fF2p_not_right {A : Finset (Set (Fin 3 → ℝ))} (hA : A = chainT1 ∨ A = chainT2) :
    fF2p ∉ A := by
  have hv : fF2p ≠ fVmm :=
    ne_of_nle (not_le_of_closed pF2p_mem cl_x2_eq0 (fun _ h => h.2.2) (by norm_num [pt3_2]))
  have hi : fF2p ≠ fInt := (ne_of_nle not_Int_le_F2p).symm
  have hf : fF2p ≠ fFeq :=
    ne_of_nle (not_left_le_right (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
  rcases hA with rfl | rfl <;>
    simp only [chainT1, chainT2, Finset.mem_insert, Finset.mem_singleton, not_or]
  · exact ⟨hv, ne_of_nle (not_left_le_right (Or.inr (Or.inl rfl)) (Or.inl rfl)), hf, hi⟩
  · exact ⟨hv, ne_of_nle (not_left_le_right (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))), hf, hi⟩

private lemma fF2m_not_right {A : Finset (Set (Fin 3 → ℝ))} (hA : A = chainT1 ∨ A = chainT2) :
    fF2m ∉ A := by
  have hv : fF2m ≠ fVmm :=
    ne_of_nle (not_le_of_closed pF2m_mem cl_x2_eq0 (fun _ h => h.2.2) (by norm_num [pt3_2]))
  have hi : fF2m ≠ fInt :=
    (ne_of_nle (not_le_of_closed pInt_mem cl_s1_eq1 (fun _ h => h.2.1)
      (by norm_num [pt3_1, pt3_2]))).symm
  have hf : fF2m ≠ fFeq :=
    ne_of_nle (not_left_le_right (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)))
  rcases hA with rfl | rfl <;>
    simp only [chainT1, chainT2, Finset.mem_insert, Finset.mem_singleton, not_or]
  · exact ⟨hv, ne_of_nle (not_left_le_right (Or.inr (Or.inr rfl)) (Or.inl rfl)), hf, hi⟩
  · exact ⟨hv, ne_of_nle (not_left_le_right (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))), hf, hi⟩

private lemma maxChain_T3 : IsMaxFaceChain myP chainT3 := by
  refine ⟨chainT3_isChain, fun D hD hsub => ?_⟩
  rcases chain_with_vmm_sub hD (hsub (by simp [chainT3])) with h | h | h | h
  · exact absurd (hsub.trans h) (not_sub_of_mem (by simp [chainT3]) (fF2p_not_right (Or.inl rfl)))
  · exact absurd (hsub.trans h) (not_sub_of_mem (by simp [chainT3]) (fF2p_not_right (Or.inr rfl)))
  · exact Finset.Subset.antisymm hsub h
  · exact absurd (hsub.trans h) (not_sub_of_mem (by simp [chainT3]) fF2p_not_T4)

private lemma maxChain_T4 : IsMaxFaceChain myP chainT4 := by
  refine ⟨chainT4_isChain, fun D hD hsub => ?_⟩
  rcases chain_with_vmm_sub hD (hsub (by simp [chainT4])) with h | h | h | h
  · exact absurd (hsub.trans h) (not_sub_of_mem (by simp [chainT4]) (fF2m_not_right (Or.inl rfl)))
  · exact absurd (hsub.trans h) (not_sub_of_mem (by simp [chainT4]) (fF2m_not_right (Or.inr rfl)))
  · exact absurd (hsub.trans h) (not_sub_of_mem (by simp [chainT4]) fF2m_not_T3)
  · exact Finset.Subset.antisymm hsub h

private lemma maxChain_with_vmm_cases {C : Finset (Set (Fin 3 → ℝ))}
    (hC : IsMaxFaceChain myP C) (hv : fVmm ∈ C) :
    (C = chainT1 ∨ C = chainT2) ∨ (C = chainT3 ∨ C = chainT4) := by
  rcases chain_with_vmm_sub hC.1 hv with h | h | h | h
  · exact Or.inl (Or.inl (hC.2 chainT1 chainT1_isChain h))
  · exact Or.inl (Or.inr (hC.2 chainT2 chainT2_isChain h))
  · exact Or.inr (Or.inl (hC.2 chainT3 chainT3_isChain h))
  · exact Or.inr (Or.inr (hC.2 chainT4 chainT4_isChain h))

private lemma inter_right_left {A B : Finset (Set (Fin 3 → ℝ))}
    (hA : A = chainT1 ∨ A = chainT2) (hB : B = chainT3 ∨ B = chainT4) :
    A ∩ B = {fVmm, fInt} := by
  ext F
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hmA, hmB⟩
    rcases hA with rfl | rfl
    · simp only [chainT1, Finset.mem_insert, Finset.mem_singleton] at hmA
      rcases hmA with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hmB (fEdp_not_left B hB)
      · exact absurd hmB (fFeq_not_left B hB)
      · exact Or.inr rfl
    · simp only [chainT2, Finset.mem_insert, Finset.mem_singleton] at hmA
      rcases hmA with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hmB (fEdm_not_left B hB)
      · exact absurd hmB (fFeq_not_left B hB)
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨by rcases hA with rfl | rfl <;> simp [chainT1, chainT2],
        by rcases hB with rfl | rfl <;> simp [chainT3, chainT4]⟩
    · exact ⟨by rcases hA with rfl | rfl <;> simp [chainT1, chainT2],
        by rcases hB with rfl | rfl <;> simp [chainT3, chainT4]⟩

private lemma card_pair_le : ({fVmm, fInt} : Finset (Set (Fin 3 → ℝ))).card ≤ 2 :=
  le_trans (Finset.card_insert_le _ _) (by simp)

private lemma card_four {a b c d : Set (Fin 3 → ℝ)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset (Set (Fin 3 → ℝ))).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_insert_of_notMem (by simp [hcd]),
    Finset.card_singleton]

private lemma card_right {A : Finset (Set (Fin 3 → ℝ))} (hA : A = chainT1 ∨ A = chainT2) :
    A.card = 4 := by
  have hvi : fVmm ≠ fInt :=
    (ne_of_nle (not_le_of_closed pInt_mem cl_eq01
      (fun _ (h : _ ∧ _ ∧ _) => h.1.trans h.2.1.symm)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm
  have hvf : fVmm ≠ fFeq :=
    (ne_of_nle (not_le_of_closed pFeq_mem cl_x1_le0
      (fun _ (h : _ ∧ _ ∧ _) => show _ ≤ (0 : ℝ) by linarith [h.2.1])
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm
  have hfi : fFeq ≠ fInt := (ne_of_nle not_Int_le_Feq).symm
  rcases hA with rfl | rfl
  · exact card_four (ne_of_nle not_Edp_le_Vmm).symm hvf hvi
      (ne_of_nle not_Feq_le_Edp).symm
      (ne_of_nle (not_le_of_closed pInt_mem cl_eq01 (fun _ h => h.1)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm hfi
  · exact card_four
      (ne_of_nle (not_le_of_closed pEdm_mem cl_x2_eq0 (fun _ h => h.2.2)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm
      hvf hvi
      (ne_of_nle (not_le_of_closed pFeq_mem cl_s0_eq1 (fun _ h => h.2.1)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm
      (ne_of_nle (not_le_of_closed pInt_mem cl_eq01 (fun _ h => h.1)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm hfi

private lemma card_left {B : Finset (Set (Fin 3 → ℝ))} (hB : B = chainT3 ∨ B = chainT4) :
    B.card = 4 := by
  have hvi : fVmm ≠ fInt :=
    (ne_of_nle (not_le_of_closed pInt_mem cl_eq01
      (fun _ (h : _ ∧ _ ∧ _) => h.1.trans h.2.1.symm)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm
  have hve : fVmm ≠ fEB := (ne_of_nle not_EB_le_Vmm).symm
  have hei : fEB ≠ fInt :=
    (ne_of_nle (not_le_of_closed pInt_mem cl_s1_eq1
      (fun x h => show x 1 ^ 2 + x 2 ^ 2 = 1 by rw [h.2.1, h.2.2]; norm_num)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm
  rcases hB with rfl | rfl
  · exact card_four hve
      (ne_of_nle (not_le_of_closed pF2p_mem cl_x2_eq0 (fun _ h => h.2.2)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm
      hvi (ne_of_nle not_F2p_le_EB).symm hei (ne_of_nle not_Int_le_F2p).symm
  · exact card_four hve
      (ne_of_nle (not_le_of_closed pF2m_mem cl_x2_eq0 (fun _ h => h.2.2)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm
      hvi
      (ne_of_nle (not_le_of_closed pF2m_mem cl_x2_eq0 (fun _ h => h.2.2)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm
      hei
      (ne_of_nle (not_le_of_closed pInt_mem cl_s1_eq1 (fun _ h => h.2.1)
      (by norm_num [pt3_0, pt3_1, pt3_2]))).symm

private lemma not_shellable_myP : ¬ IsShellableFacePoset myP := by
  rintro ⟨m, order, hmax, _, hsurj, hshell⟩
  let setR : Set (Fin m) := {k | order k = chainT1 ∨ order k = chainT2}
  let setL : Set (Fin m) := {k | order k = chainT3 ∨ order k = chainT4}
  obtain ⟨k1, hk1⟩ := hsurj chainT1 maxChain_T1
  obtain ⟨k3, hk3⟩ := hsurj chainT3 maxChain_T3
  have hRne : setR.Nonempty := ⟨k1, Or.inl hk1⟩
  have hLne : setL.Nonempty := ⟨k3, Or.inl hk3⟩
  let r0 : Fin m := WellFounded.min wellFounded_lt setR hRne
  let l0 : Fin m := WellFounded.min wellFounded_lt setL hLne
  have hr0 : r0 ∈ setR := WellFounded.min_mem wellFounded_lt setR hRne
  have hl0 : l0 ∈ setL := WellFounded.min_mem wellFounded_lt setL hLne
  have hr_min : ∀ i : Fin m, i < r0 → i ∉ setR :=
    fun i hi hmem => WellFounded.not_lt_min wellFounded_lt setR hmem hi
  have hl_min : ∀ i : Fin m, i < l0 → i ∉ setL :=
    fun i hi hmem => WellFounded.not_lt_min wellFounded_lt setL hmem hi
  rcases lt_trichotomy r0 l0 with hlt | heq | hgt
  · obtain ⟨i, hil, hsub, hcard⟩ := hshell r0 l0 hlt
    have hinter : order r0 ∩ order l0 = {fVmm, fInt} := inter_right_left hr0 hl0
    rw [hinter] at hsub
    have hv : fVmm ∈ order i := (Finset.mem_inter.mp (hsub (by simp))).1
    have hiR : i ∈ setR := by
      rcases maxChain_with_vmm_cases (hmax i) hv with hR | hL
      · exact hR
      · exact absurd hL (hl_min i hil)
    rw [inter_right_left hiR hl0, card_left hl0] at hcard
    linarith [card_pair_le]
  · have hinter : order r0 ∩ order l0 = {fVmm, fInt} := inter_right_left hr0 hl0
    rw [heq, Finset.inter_self] at hinter
    have hc4 : (order l0).card = 4 := card_left hl0
    rw [hinter] at hc4
    linarith [card_pair_le]
  · obtain ⟨i, hir, hsub, hcard⟩ := hshell l0 r0 hgt
    have hinter : order l0 ∩ order r0 = {fVmm, fInt} := by
      rw [Finset.inter_comm]; exact inter_right_left hr0 hl0
    rw [hinter] at hsub
    have hv : fVmm ∈ order i := (Finset.mem_inter.mp (hsub (by simp))).1
    have hiL : i ∈ setL := by
      rcases maxChain_with_vmm_cases (hmax i) hv with hR | hL
      · exact absurd hR (hr_min i hir)
      · exact hL
    have hi_eq : order i ∩ order r0 = {fVmm, fInt} := by
      rw [Finset.inter_comm]; exact inter_right_left hr0 hiL
    rw [hi_eq, card_right hr0] at hcard
    linarith [card_pair_le]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439222.main) := by
  intro h
  refine not_shellable_myP (h 3 myCyls myHs ?_ ?_)
  · intro p hp
    simp only [myHs, List.mem_singleton] at hp
    subst hp
    intro h01
    exact absurd (congrArg Fin.val h01) (by norm_num)
  · exact ⟨pt3 0 0 0, (mem_myX_iff _).mpr
      ⟨by norm_num [pt3_0, pt3_2], by norm_num [pt3_1, pt3_2], by norm_num [pt3_0, pt3_1]⟩⟩
