import OMAStatements.S_mo_167669
import Mathlib.Tactic.FinCases

namespace OMA.P_mo_167669

open OMA.S_mo_167669

private def cdist (n : ℕ) (x y : Fin n) : ℕ :=
  if x.1 ≤ y.1 then min (y.1 - x.1) (n + x.1 - y.1)
  else min (x.1 - y.1) (n + y.1 - x.1)

private def shiftAdd {n : ℕ} (x : Fin n) (k : ℕ) (hk : k < n) : Fin n :=
  if h : x.1 + k < n then ⟨x.1 + k, h⟩ else ⟨x.1 + k - n, by omega⟩

private def shiftSub {n : ℕ} (x : Fin n) (k : ℕ) (hk : k < n) : Fin n :=
  if h : k ≤ x.1 then ⟨x.1 - k, by omega⟩ else ⟨x.1 + n - k, by omega⟩

private lemma shiftAdd_val {n : ℕ} (x : Fin n) (k : ℕ) (hk : k < n) :
    (shiftAdd x k hk).1 = if x.1 + k < n then x.1 + k else x.1 + k - n := by
  dsimp [shiftAdd]; split_ifs <;> rfl

private lemma shiftSub_val {n : ℕ} (x : Fin n) (k : ℕ) (hk : k < n) :
    (shiftSub x k hk).1 = if k ≤ x.1 then x.1 - k else x.1 + n - k := by
  dsimp [shiftSub]; split_ifs <;> rfl

private lemma cdist_shiftAdd {m : ℕ} (x : Fin (4 * m + 1)) {k : ℕ} (hk : k ≤ 2 * m) :
    cdist (4 * m + 1) x (shiftAdd x k (by omega)) = k := by
  have hx := x.2
  rw [cdist, shiftAdd_val]
  split_ifs <;> omega

private lemma cdist_shiftSub {m : ℕ} (x : Fin (4 * m + 1)) {k : ℕ} (hk : k ≤ 2 * m) :
    cdist (4 * m + 1) x (shiftSub x k (by omega)) = k := by
  have hx := x.2
  rw [cdist, shiftSub_val]
  split_ifs <;> omega

private lemma cdist_comm {n : ℕ} (x y : Fin n) : cdist n x y = cdist n y x := by
  have hx := x.2; have hy := y.2
  simp only [cdist]
  split_ifs <;> omega

private lemma cdist_self {n : ℕ} (x : Fin n) : cdist n x x = 0 := by
  simp [cdist]

private lemma cdist_eq_zero_iff {n : ℕ} {x y : Fin n} : cdist n x y = 0 ↔ x = y := by
  have hx := x.2; have hy := y.2
  constructor
  · intro h
    simp only [cdist] at h
    apply Fin.ext
    split_ifs at h <;> omega
  · rintro rfl; exact cdist_self x

private lemma cdist_triangle {n : ℕ} (x y z : Fin n) :
    cdist n x z ≤ cdist n x y + cdist n y z := by
  have hx := x.2; have hy := y.2; have hz := z.2
  simp only [cdist]
  split_ifs <;> omega

private lemma cdist_le_half {m : ℕ} (x y : Fin (4 * m + 1)) :
    cdist (4 * m + 1) x y ≤ 2 * m := by
  have hx := x.2; have hy := y.2
  simp only [cdist]
  split_ifs <;> omega

private def circGraph (m : ℕ) : SimpleGraph (Fin (4 * m + 1)) where
  Adj x y := cdist (4 * m + 1) x y = 1 ∨ cdist (4 * m + 1) x y = 2
  symm := ⟨fun x y h => by rwa [cdist_comm]⟩
  loopless := ⟨fun x h => by simp [cdist_self] at h⟩

private lemma cdist_eq_k_iff {m : ℕ} (x y : Fin (4 * m + 1)) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * m) :
    cdist (4 * m + 1) x y = k ↔
      y = shiftAdd x k (by omega) ∨ y = shiftSub x k (by omega) := by
  have hx := x.2; have hy := y.2
  constructor
  · intro h
    simp only [cdist] at h
    by_cases hxy : x.1 ≤ y.1
    · rw [if_pos hxy] at h
      by_cases h1 : y.1 - x.1 = k
      · left; apply Fin.ext; rw [shiftAdd_val]; split_ifs <;> omega
      · right; apply Fin.ext; rw [shiftSub_val]; split_ifs <;> omega
    · rw [if_neg hxy] at h
      by_cases h1 : x.1 - y.1 = k
      · right; apply Fin.ext; rw [shiftSub_val]; split_ifs <;> omega
      · left; apply Fin.ext; rw [shiftAdd_val]; split_ifs <;> omega
  · rintro (rfl | rfl)
    · exact cdist_shiftAdd x hk2
    · exact cdist_shiftSub x hk2

private lemma cdist_shiftAdd_two {m : ℕ} (x y : Fin (4 * m + 1)) {d : ℕ}
    (hd : 3 ≤ d) (hdm : d ≤ 2 * m) (hy : y = shiftAdd x d (by omega)) :
    cdist (4 * m + 1) (shiftAdd x 2 (by omega)) y = d - 2 := by
  have hx := x.2
  rw [hy, cdist, shiftAdd_val, shiftAdd_val]
  by_cases h1 : x.1 + 2 < 4 * m + 1 <;> by_cases h2 : x.1 + d < 4 * m + 1 <;>
    simp only [h1, h2, ↓reduceIte] <;> split_ifs <;> omega

private lemma cdist_shiftSub_two {m : ℕ} (x y : Fin (4 * m + 1)) {d : ℕ}
    (hd : 3 ≤ d) (hdm : d ≤ 2 * m) (hy : y = shiftSub x d (by omega)) :
    cdist (4 * m + 1) (shiftSub x 2 (by omega)) y = d - 2 := by
  have hx := x.2
  rw [hy, cdist, shiftSub_val, shiftSub_val]
  by_cases h1 : 2 ≤ x.1 <;> by_cases h2 : d ≤ x.1 <;>
    simp only [h1, h2, ↓reduceIte] <;> split_ifs <;> omega

private lemma walk_cdist_le {m : ℕ} {x y : Fin (4 * m + 1)}
    (w : (circGraph m).Walk x y) : cdist (4 * m + 1) x y ≤ 2 * w.length := by
  induction w with
  | nil => simp [cdist_self]
  | @cons u v w' h rest ih =>
    have htri := cdist_triangle u v w'
    have huv : cdist (4 * m + 1) u v ≤ 2 := by
      rcases h with h1 | h2 <;> omega
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma exists_walk_of_cdist {m : ℕ} (hm : 2 ≤ m) :
    ∀ d : ℕ, ∀ x y : Fin (4 * m + 1), cdist (4 * m + 1) x y = d →
      ∃ w : (circGraph m).Walk x y, w.length = (d + 1) / 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x y hxy
    by_cases hd0 : d = 0
    · subst hd0
      have : x = y := cdist_eq_zero_iff.mp hxy
      subst this
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · by_cases hd2 : d ≤ 2
      · have hadj : (circGraph m).Adj x y := by
          change cdist (4 * m + 1) x y = 1 ∨ cdist (4 * m + 1) x y = 2
          omega
        refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_⟩
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
        omega
      · have hx := x.2; have hy := y.2
        have hdm : d ≤ 2 * m := hxy ▸ cdist_le_half x y
        let xPlus : Fin (4 * m + 1) := shiftAdd x 2 (by omega)
        let xMinus : Fin (4 * m + 1) := shiftSub x 2 (by omega)
        rcases (cdist_eq_k_iff x y (by omega) hdm).mp hxy with hy_eq | hy_eq
        · have hadj : (circGraph m).Adj x xPlus := Or.inr (cdist_shiftAdd x (by omega))
          have hdir : cdist (4 * m + 1) xPlus y = d - 2 :=
            cdist_shiftAdd_two x y (by omega) hdm hy_eq
          obtain ⟨w, hw⟩ := ih (d - 2) (by omega) xPlus y hdir
          refine ⟨SimpleGraph.Walk.cons hadj w, ?_⟩
          simp only [SimpleGraph.Walk.length_cons, hw]
          omega
        · have hadj : (circGraph m).Adj x xMinus := Or.inr (cdist_shiftSub x (by omega))
          have hdir2 : cdist (4 * m + 1) xMinus y = d - 2 :=
            cdist_shiftSub_two x y (by omega) hdm hy_eq
          obtain ⟨w, hw⟩ := ih (d - 2) (by omega) xMinus y hdir2
          refine ⟨SimpleGraph.Walk.cons hadj w, ?_⟩
          simp only [SimpleGraph.Walk.length_cons, hw]
          omega

private lemma circGraph_connected {m : ℕ} (hm : 2 ≤ m) : (circGraph m).Connected where
  preconnected x y := by
    obtain ⟨w, _⟩ := exists_walk_of_cdist hm (cdist (4 * m + 1) x y) x y rfl
    exact ⟨w⟩
  nonempty := ⟨⟨0, by omega⟩⟩

private lemma circGraph_dist {m : ℕ} (hm : 2 ≤ m) (x y : Fin (4 * m + 1)) :
    (circGraph m).dist x y = (cdist (4 * m + 1) x y + 1) / 2 := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_of_cdist hm (cdist (4 * m + 1) x y) x y rfl
    calc (circGraph m).dist x y ≤ w.length := SimpleGraph.dist_le w
      _ = (cdist (4 * m + 1) x y + 1) / 2 := hw
  · have hreach := (circGraph_connected hm).preconnected x y
    obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
    have hle := walk_cdist_le w
    omega

private lemma layerSize_zero {m : ℕ} (hm : 2 ≤ m) (x : Fin (4 * m + 1)) :
    layerSize (circGraph m) x 0 = 1 := by
  unfold layerSize
  have e : {y : Fin (4 * m + 1) // (circGraph m).dist x y = 0} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨x, by simp⟩
      left_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        rw [circGraph_dist hm] at hy
        have h0 : cdist (4 * m + 1) x y = 0 := by omega
        exact cdist_eq_zero_iff.mp h0
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]

private lemma shiftAdd_ne_shiftAdd {n : ℕ} (x : Fin n) {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    shiftAdd x a ha ≠ shiftAdd x b hb := by
  intro h
  have hv := congrArg Fin.val h
  rw [shiftAdd_val, shiftAdd_val] at hv
  have hx := x.2
  split_ifs at hv <;> omega

private lemma shiftSub_ne_shiftSub {n : ℕ} (x : Fin n) {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    shiftSub x a ha ≠ shiftSub x b hb := by
  intro h
  have hv := congrArg Fin.val h
  rw [shiftSub_val, shiftSub_val] at hv
  have hx := x.2
  split_ifs at hv <;> omega

private lemma shiftAdd_ne_shiftSub {n : ℕ} (x : Fin n) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha' : a < n) (hb' : b < n) (hsum : a + b < n) :
    shiftAdd x a ha' ≠ shiftSub x b hb' := by
  intro h
  have hv := congrArg Fin.val h
  rw [shiftAdd_val, shiftSub_val] at hv
  have hx := x.2
  split_ifs at hv <;> omega

private lemma layerSize_pos {m : ℕ} (hm : 2 ≤ m) (x : Fin (4 * m + 1)) {i : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m) :
    layerSize (circGraph m) x i = 4 := by
  unfold layerSize
  let p0 : Fin (4 * m + 1) := shiftAdd x (2 * i - 1) (by omega)
  let p1 : Fin (4 * m + 1) := shiftAdd x (2 * i) (by omega)
  let p2 : Fin (4 * m + 1) := shiftSub x (2 * i) (by omega)
  let p3 : Fin (4 * m + 1) := shiftSub x (2 * i - 1) (by omega)
  have h01 : p0 ≠ p1 := shiftAdd_ne_shiftAdd x _ _ (by omega)
  have h02 : p0 ≠ p2 := shiftAdd_ne_shiftSub x (by omega) (by omega) _ _ (by omega)
  have h03 : p0 ≠ p3 := shiftAdd_ne_shiftSub x (by omega) (by omega) _ _ (by omega)
  have h12 : p1 ≠ p2 := shiftAdd_ne_shiftSub x (by omega) (by omega) _ _ (by omega)
  have h13 : p1 ≠ p3 := shiftAdd_ne_shiftSub x (by omega) (by omega) _ _ (by omega)
  have h23 : p2 ≠ p3 := shiftSub_ne_shiftSub x _ _ (by omega)
  let f : Fin 4 → {y : Fin (4 * m + 1) // (circGraph m).dist x y = i} := fun k =>
    match k with
    | ⟨0, _⟩ => ⟨p0, by rw [circGraph_dist hm, cdist_shiftAdd x (by omega)]; omega⟩
    | ⟨1, _⟩ => ⟨p1, by rw [circGraph_dist hm, cdist_shiftAdd x (by omega)]; omega⟩
    | ⟨2, _⟩ => ⟨p2, by rw [circGraph_dist hm, cdist_shiftSub x (by omega)]; omega⟩
    | ⟨3, _⟩ => ⟨p3, by rw [circGraph_dist hm, cdist_shiftSub x (by omega)]; omega⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
      fin_cases a <;> fin_cases b <;> dsimp [f] at hval <;>
        first
        | rfl | exact absurd hval h01 | exact absurd hval h02 | exact absurd hval h03
        | exact absurd hval h12 | exact absurd hval h13 | exact absurd hval h23
        | exact absurd hval.symm h01 | exact absurd hval.symm h02 | exact absurd hval.symm h03
        | exact absurd hval.symm h12 | exact absurd hval.symm h13 | exact absurd hval.symm h23
    · rintro ⟨y, hy⟩
      rw [circGraph_dist hm] at hy
      have hcd : cdist (4 * m + 1) x y = 2 * i - 1 ∨ cdist (4 * m + 1) x y = 2 * i := by omega
      rcases hcd with h1 | h2
      · rcases (cdist_eq_k_iff x y (by omega) (by omega)).mp h1 with hy_eq | hy_eq
        · exact ⟨0, Subtype.ext hy_eq.symm⟩
        · exact ⟨3, Subtype.ext hy_eq.symm⟩
      · rcases (cdist_eq_k_iff x y (by omega) (by omega)).mp h2 with hy_eq | hy_eq
        · exact ⟨1, Subtype.ext hy_eq.symm⟩
        · exact ⟨2, Subtype.ext hy_eq.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma circGraph_diam {m : ℕ} (hm : 2 ≤ m) : (circGraph m).diam = m := by
  have hconn := circGraph_connected hm
  haveI : Nonempty (Fin (4 * m + 1)) := ⟨⟨0, by omega⟩⟩
  have hne : (circGraph m).ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := (circGraph m).exists_dist_eq_diam
    rw [← huv, circGraph_dist hm]
    have hle := cdist_le_half u v
    omega
  · have hle := SimpleGraph.dist_le_diam hne (u := ⟨0, by omega⟩) (v := ⟨2 * m, by omega⟩)
    rw [circGraph_dist hm] at hle
    have hcd : cdist (4 * m + 1) ⟨0, by omega⟩ ⟨2 * m, by omega⟩ = 2 * m := by
      simp only [cdist]; split_ifs <;> omega
    rw [hcd] at hle
    omega

private lemma circGraph_unimodal {m : ℕ} (hm : 2 ≤ m) :
    HasUnimodalSubdegrees (circGraph m) := by
  intro x
  rw [circGraph_diam hm]
  refine ⟨1, by omega, ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [layerSize_zero hm x, layerSize_pos hm x (by omega) (by omega)]
    omega
  · intro i hi1 him
    rw [layerSize_pos hm x hi1 (by omega), layerSize_pos hm x (by omega) (by omega)]

private lemma circGraph_not_distanceRegular {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsDistanceRegular (circGraph m) := by
  intro hdr
  let v0 : Fin (4 * m + 1) := ⟨0, by omega⟩
  let v1 : Fin (4 * m + 1) := ⟨1, by omega⟩
  let v2 : Fin (4 * m + 1) := ⟨2, by omega⟩
  have hd1 : (circGraph m).dist v0 v1 = 1 := by
    rw [circGraph_dist hm]; simp only [cdist, v0, v1]; split_ifs <;> omega
  have hd2 : (circGraph m).dist v0 v2 = 1 := by
    rw [circGraph_dist hm]; simp only [cdist, v0, v2]; split_ifs <;> omega
  have heq := hdr v0 v1 v0 v2 (hd1.trans hd2.symm) 1
  have hcard1 : Nat.card {z : Fin (4 * m + 1) // (circGraph m).Adj v1 z ∧ (circGraph m).dist v0 z = 1} = 2 := by
    let f : Fin 2 → {z : Fin (4 * m + 1) // (circGraph m).Adj v1 z ∧ (circGraph m).dist v0 z = 1} := fun k =>
      match k with
      | ⟨0, _⟩ => ⟨v2, ⟨Or.inl (by simp only [cdist, v1, v2]; split_ifs <;> omega), hd2⟩⟩
      | ⟨1, _⟩ => ⟨⟨4 * m, by omega⟩, by
          constructor
          · right; simp only [cdist, v1]; split_ifs <;> omega
          · rw [circGraph_dist hm]; simp only [cdist, v0]; split_ifs <;> omega⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro a b hab
        have hval : (f a).1.1 = (f b).1.1 := congrArg (fun z => z.1.1) hab
        fin_cases a <;> fin_cases b <;> simp only [f, v2] at hval <;> first | rfl | omega
      · rintro ⟨z, hadj, hdist⟩
        have hz := z.2
        rw [circGraph_dist hm] at hdist
        have hcd0 : cdist (4 * m + 1) v0 z = 1 ∨ cdist (4 * m + 1) v0 z = 2 := by omega
        have hcd1 : cdist (4 * m + 1) v1 z = 1 ∨ cdist (4 * m + 1) v1 z = 2 := hadj
        simp only [cdist, v0, v1] at hcd0 hcd1
        by_cases hz2 : z.1 = 2
        · exact ⟨0, Subtype.ext (Fin.ext hz2.symm)⟩
        · refine ⟨1, Subtype.ext (Fin.ext ?_)⟩
          change 4 * m = z.1
          split_ifs at hcd0 hcd1 <;> omega
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard2 : Nat.card {z : Fin (4 * m + 1) // (circGraph m).Adj v2 z ∧ (circGraph m).dist v0 z = 1} = 1 := by
    let e : Unit ≃ {z : Fin (4 * m + 1) // (circGraph m).Adj v2 z ∧ (circGraph m).dist v0 z = 1} :=
      { toFun := fun _ => ⟨v1, ⟨Or.inl (by simp only [cdist, v1, v2]; split_ifs <;> omega), hd1⟩⟩
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun ⟨z, hadj, hdist⟩ => by
          apply Subtype.ext
          apply Fin.ext
          have hz := z.2
          rw [circGraph_dist hm] at hdist
          have hcd0 : cdist (4 * m + 1) v0 z = 1 ∨ cdist (4 * m + 1) v0 z = 2 := by omega
          have hcd2 : cdist (4 * m + 1) v2 z = 1 ∨ cdist (4 * m + 1) v2 z = 2 := hadj
          simp only [cdist, v0, v2] at hcd0 hcd2
          change 1 = z.1
          split_ifs at hcd0 hcd2 <;> omega }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]
  omega

end OMA.P_mo_167669

theorem OMA.solution : type_of% @OMA.S_mo_167669.main := by
  intro N
  let m := max N 2
  have hm : 2 ≤ m := le_max_right N 2
  refine ⟨Fin (4 * m + 1), inferInstance, OMA.P_mo_167669.circGraph m, ?_,
    OMA.P_mo_167669.circGraph_connected hm,
    ⟨4, fun x => OMA.P_mo_167669.layerSize_pos hm x (by omega) (by omega)⟩,
    OMA.P_mo_167669.circGraph_unimodal hm,
    OMA.P_mo_167669.circGraph_not_distanceRegular hm⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have : N ≤ m := le_max_left N 2
  omega
