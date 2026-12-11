import OMAStatements.S_mo_449594
import Mathlib.Tactic.FinCases

open OMA.S_mo_449594

namespace OMA.MO449594

-- The formulas for complements of principal downsets adapt Emil Jeřábek’s answer at
-- https://mathoverflow.net/a/449306 to the extra complete link in each A frame.

private theorem level_le {n : ℕ} {full : ℕ → Prop} {u v : Point n}
    (h : access full u v) : v.1.val ≤ u.1.val := by
  rcases h with rfl | h | ⟨h, _⟩ <;> omega

private theorem same_level {n : ℕ} {full : ℕ → Prop} {u v : Point n}
    (h : access full u v) (he : v.1.val = u.1.val) : u = v := by
  rcases h with h | h | ⟨h, _⟩
  · exact h
  · omega
  · omega

private theorem access_trans {n : ℕ} {full : ℕ → Prop} {u v w : Point n}
    (huv : access full u v) (hvw : access full v w) : access full u w := by
  rcases huv with rfl | h | ⟨h, hbranch⟩
  · exact hvw
  · exact Or.inr (Or.inl (by have := level_le hvw; omega))
  · rcases hvw with rfl | h' | ⟨h', _⟩
    · exact Or.inr (Or.inr ⟨h, hbranch⟩)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))

private def point {n i : ℕ} (hi : i < n) (j : Fin 4)
    (top : i = 0 → j.val < 2) (bottom : i + 1 = n → j.val = 0) : A n :=
  ⟨(⟨i, hi⟩, j), top, bottom⟩

private def inner {n : ℕ} (i : ℕ) (hi : 0 < i) (hn : i + 1 < n)
    (j : Fin 4) : A n :=
  point (i := i) (by omega) j (by omega) (by omega)

private def root (n : ℕ) (hn : 5 ≤ n) : A n :=
  point (i := n - 1) (by omega) 0 (by omega) (fun _ => rfl)

private theorem access_root {n x : ℕ} (hn : 5 ≤ n) (u : A n) :
    aRel x (root n hn) u := by
  have hu := u.val.1.isLt
  change _ ∨ u.val.1.val + 1 < n - 1 ∨
    (u.val.1.val + 1 = n - 1 ∧ _)
  by_cases h : u.val.1.val = n - 1
  · left
    exact Prod.ext (Fin.ext h.symm) (Fin.ext (u.property.2 (by omega)).symm)
  by_cases h' : u.val.1.val + 1 < n - 1
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr ⟨by omega, Or.inr (Or.inl (by change n - 1 + 1 = n; omega))⟩)

abbrev Atom := Fin 3 × Fin 4

private def designated (n x : ℕ) (hn : 5 ≤ n) (hx : x ≤ n - 2)
    (a : Atom) : Point n :=
  (⟨if a.1 = 0 then 0 else if a.1 = 1 then 1 else x, by split <;> first | omega | split <;> omega⟩, a.2)

private def value (n x : ℕ) (hn : 5 ≤ n) (hx : x ≤ n - 2)
    (a : Atom) (u : A n) : Prop :=
  ¬ access (· = x) u.val (designated n x hn hx a)

private def alpha (n x : ℕ) : ℕ → Fin 4 → Formula Atom
  | 0, j => .atom (0, j)
  | i + 1, j =>
    if i = 0 then .atom (1, j)
    else if i + 1 = x then .atom (2, j)
    else if i + 2 = n then .any (fun k : Fin 4 => alpha n x i k)
    else .imp (alpha n x i j)
      (.any (fun k : {k : Fin 4 // k ≠ j} => alpha n x i k.val))

private theorem exists_other (j : Fin 4) : ∃ k : Fin 4, k ≠ j := by
  by_cases h : j = 0
  · exact ⟨1, by simp [h]⟩
  · exact ⟨0, Ne.symm h⟩

private theorem exists_third (j k : Fin 4) : ∃ l : Fin 4, l ≠ j ∧ l ≠ k := by
  fin_cases j <;> fin_cases k <;> decide

private theorem alpha_spec {n x : ℕ} (hn : 5 ≤ n) (hx0 : 2 ≤ x)
    (hx : x ≤ n - 2) (v u : A n) :
    forces (aRel x) (value n x hn hx) u (alpha n x v.val.1.val v.val.2) ↔
      ¬ aRel x u v := by
  classical
  generalize hi : v.val.1.val = l
  induction l using Nat.strong_induction_on generalizing v u with
  | h l ih =>
    cases l with
    | zero =>
      change (¬ access (· = x) u.val (designated n x hn hx (0, v.val.2))) ↔ _
      have he : designated n x hn hx (0, v.val.2) = v.val :=
        Prod.ext (Fin.ext hi.symm) rfl
      rw [he]
    | succ i =>
      rw [alpha]
      by_cases hi0 : i = 0
      · simp only [if_pos hi0, forces, value]
        have he : designated n x hn hx (1, v.val.2) = v.val :=
          Prod.ext (Fin.ext (by simpa [designated, hi0] using hi.symm)) rfl
        rw [he]
      simp only [if_neg hi0]
      by_cases hix : i + 1 = x
      · simp only [if_pos hix, forces, value]
        have he : designated n x hn hx (2, v.val.2) = v.val :=
          Prod.ext (Fin.ext (by simpa [designated, hix] using hi.symm)) rfl
        rw [he]
      simp only [if_neg hix]
      have hv := v.val.1.isLt
      have hin : i + 1 < n := by omega
      let q (k : Fin 4) := inner i (by omega) hin k
      have eval (k : Fin 4) (y : A n) :
          forces (aRel x) (value n x hn hx) y (alpha n x i k) ↔ ¬ aRel x y (q k) :=
        ih i (by omega) (q k) y rfl
      by_cases hir : i + 2 = n
      · simp only [if_pos hir, forces, eval]
        have ev : v = root n hn := Subtype.ext
          (Prod.ext (Fin.ext (by change v.val.1.val = n - 1; omega))
            (Fin.ext (v.property.2 (by omega))))
        subst v
        constructor
        · rintro ⟨k, hk⟩ hu
          have eu : u = root n hn := Subtype.ext <|
            same_level hu (by have := level_le hu; have := u.val.1.isLt; change n - 1 = u.val.1.val; omega)
          exact hk (eu ▸ access_root hn (q k))
        · intro hu
          obtain ⟨k, hk⟩ := exists_other u.val.2
          refine ⟨k, fun hreach => ?_⟩
          have hle := level_le hreach
          have hlt := u.val.1.isLt
          change i ≤ u.val.1.val at hle
          by_cases hu' : u.val.1.val = i
          · exact hk (congrArg Prod.snd (same_level hreach hu'.symm)).symm
          · exact hu (Or.inl (Prod.ext (Fin.ext (by change u.val.1.val = n - 1; omega))
              (Fin.ext (u.property.2 (by omega)))))
      simp only [if_neg hir, forces, eval]
      have witness (z : A n) :
          (¬ aRel x z (q v.val.2) ∧ ∀ k : {k : Fin 4 // k ≠ v.val.2}, aRel x z (q k.val)) ↔
            z = v := by
        constructor
        · rintro ⟨hne, hall⟩
          obtain ⟨a, ha⟩ := exists_other v.val.2
          obtain ⟨b, hb, hb'⟩ := exists_third v.val.2 a
          have hza := hall ⟨a, ha⟩
          have hzb := hall ⟨b, hb⟩
          have hle := level_le hza
          change i ≤ z.val.1.val at hle
          have hupper : z.val.1.val ≤ i + 1 := by
            by_contra! h
            exact hne (Or.inr (Or.inl (show i + 1 < z.val.1.val from h)))
          have hlower : i < z.val.1.val := by
            by_contra! h
            have hzai := congrArg Prod.snd (same_level hza (show i = z.val.1.val by omega))
            have hzbi := congrArg Prod.snd (same_level hzb (show i = z.val.1.val by omega))
            exact hb' (hzbi.symm.trans hzai)
          have hlevel : z.val.1.val = i + 1 := by omega
          refine Subtype.ext (Prod.ext (Fin.ext (hlevel.trans hi.symm)) ?_)
          by_contra hc
          exact hne (Or.inr (Or.inr ⟨hlevel.symm, Or.inr (Or.inr (Or.inr hc))⟩))
        · intro hz
          subst z
          constructor
          · rintro (he | hgap | ⟨_, hbranch⟩)
            · have := congrArg (fun a : Point n => a.1.val) he
              change v.val.1.val = i at this
              omega
            · change i + 1 < v.val.1.val at hgap
              omega
            · change i = 0 ∨ v.val.1.val + 1 = n ∨ v.val.1.val = x ∨ v.val.2 ≠ v.val.2 at hbranch
              rcases hbranch with hh | hh | hh | hh
              · exact hi0 hh
              · exact hir (by omega)
              · exact hix (by omega)
              · exact hh rfl
          · intro k
            exact Or.inr (Or.inr ⟨hi.symm, Or.inr (Or.inr (Or.inr k.property.symm))⟩)
      constructor
      · intro h huv
        obtain ⟨k, hk⟩ := h v huv ((witness v).2 rfl).1
        exact hk (((witness v).2 rfl).2 k)
      · intro huv z huz hnz
        by_contra! hnone
        exact huv (((witness z).1 ⟨hnz, hnone⟩) ▸ huz)

-- This implication fails exactly when a successor realizes the specified type.
private noncomputable def checkType {n : ℕ} (x : ℕ) (u : A n) : Formula Atom := by
  classical
  exact .imp
    (.all (fun v : {v : A n // ¬ aRel x u v} => alpha n x v.val.val.1.val v.val.val.2))
    (.any (fun v : {v : A n // aRel x u v} => alpha n x v.val.val.1.val v.val.val.2))

private noncomputable def separate {n : ℕ} (x : ℕ) : Formula Atom := by
  classical
  exact .any (fun u : A n => checkType x u)

private noncomputable def challenge (n : ℕ) : Formula Atom := by
  classical
  exact .all (fun x : {x : Fin n // 2 ≤ x.val ∧ x.val ≤ n - 2} => separate (n := n) x.val.val)

private def match_type {W : Type} {n : ℕ} (x : ℕ) (r : W → W → Prop)
    (V : Atom → W → Prop) (u : A n) (z : W) : Prop :=
  ∀ v : A n, forces r V z (alpha n x v.val.1.val v.val.2) ↔ ¬ aRel x u v

private theorem match_type_iff {W : Type} {n : ℕ} (x : ℕ) (r : W → W → Prop)
    (V : Atom → W → Prop) (u : A n) (z : W) :
    match_type x r V u z ↔
      (∀ v : {v : A n // ¬ aRel x u v},
        forces r V z (alpha n x v.val.val.1.val v.val.val.2)) ∧
      (∀ v : {v : A n // aRel x u v},
        ¬ forces r V z (alpha n x v.val.val.1.val v.val.val.2)) := by
  constructor
  · intro h
    exact ⟨fun v => (h v.val).2 v.property, fun v hv => (h v.val).1 hv v.property⟩
  · rintro ⟨pos, neg⟩ v
    by_cases h : aRel x u v
    · exact iff_of_false (neg ⟨v, h⟩) (not_not_intro h)
    · exact iff_of_true (pos ⟨v, h⟩) h

private theorem separate_false_iff {W : Type} {n : ℕ} (x : ℕ) (r : W → W → Prop)
    (V : Atom → W → Prop) (w : W) :
    ¬ forces r V w (separate (n := n) x) ↔
      ∀ u : A n, ∃ z, r w z ∧ match_type x r V u z := by
  classical
  simp only [separate, checkType, forces, not_exists, not_forall]
  constructor
  · intro h u
    obtain ⟨z, hz, hpos, hneg⟩ := h u
    exact ⟨z, hz, (match_type_iff x r V u z).2 ⟨hpos, hneg⟩⟩
  · intro h u
    obtain ⟨z, hz, hmatch⟩ := h u
    obtain ⟨hpos, hneg⟩ := (match_type_iff x r V u z).1 hmatch
    exact ⟨z, hz, hpos, hneg⟩

private theorem c_card_lt {n s : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ n - 2)
    [Fintype (C n s)] [Fintype (A n)] :
    Fintype.card (C n s) < Fintype.card (A n) := by
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro surj
  let v := inner s (by omega) (show s + 1 < n by omega) (1 : Fin 4)
  obtain ⟨u, hu⟩ := surj v
  have bad := u.property
  rw [hu] at bad
  exact (by decide : ¬ (1 : ℕ) = 0) (bad (show v.val.1.val = s from rfl))

private theorem valid_challenge {n s : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ n - 2) :
    Valid (@cRel n s) (challenge n) := by
  classical
  intro V _ w
  change ∀ x : {x : Fin n // 2 ≤ x.val ∧ x.val ≤ n - 2},
    forces _ _ _ (separate (n := n) x.val.val)
  intro x
  by_contra h
  obtain ⟨pick, hpick⟩ := Classical.skolem.mp ((separate_false_iff (n := n) x.val.val _ _ _).1 h)
  let _ : Fintype (C n s) := Fintype.ofFinite _
  let _ : Fintype (A n) := Fintype.ofFinite _
  have inj : Function.Injective pick := by
    intro a b hab
    have ha := (hpick a).2 b
    have hb := (hpick b).2 b
    rw [hab] at ha
    have hab' : aRel x.val.val a b := by
      by_contra hne
      exact hb.mp (ha.mpr hne) (Or.inl rfl)
    have ha' := (hpick a).2 a
    have hb' := (hpick b).2 a
    rw [hab] at ha'
    have hba' : aRel x.val.val b a := by
      by_contra hne
      exact ha'.mp (hb'.mpr hne) (Or.inl rfl)
    exact Subtype.ext (same_level hab' (Nat.le_antisymm (level_le hab') (level_le hba')))
  exact (Nat.not_le_of_lt (c_card_lt hs0 hs)) (Fintype.card_le_of_injective pick inj)

private theorem invalid_challenge {n x : ℕ} (hn : 5 ≤ n) (hx0 : 2 ≤ x)
    (hx : x ≤ n - 2) : ¬ Valid (@aRel n x) (challenge n) := by
  intro h
  have hv : Persistent (@aRel n x) (value n x hn hx) :=
    fun _ _ _ huv hv hv' => hv (access_trans huv hv')
  have hall := h _ hv (root n hn)
  let ix : {x : Fin n // 2 ≤ x.val ∧ x.val ≤ n - 2} := ⟨⟨x, by omega⟩, hx0, hx⟩
  have hs : forces (aRel x) (value n x hn hx) (root n hn) (separate (n := n) x) :=
    hall ix
  exact ((separate_false_iff (n := n) x _ _ _).2
    (fun u => ⟨u, access_root hn u, fun v => alpha_spec hn hx0 hx v u⟩)) hs

private theorem prefix_closed {n : ℕ} {hn : 5 ≤ n} (u : Prefix n hn) (v : C n (n - 2))
    (h : cRel u.val v) : v.val.val.1.val < n - 3 ∨
      (v.val.val.1.val = n - 3 ∧ v.val.val.2.val = 0) := by
  have hl := level_le h
  rcases u.property with hu | ⟨hu, hc⟩
  · exact Or.inl (by omega)
  · by_cases hv : v.val.val.1.val = n - 3
    · right
      exact ⟨hv, (congrArg Prod.snd (same_level h (hv.trans hu.symm))).symm ▸ hc⟩
    · exact Or.inl (by omega)

private theorem prefix_forces {n : ℕ} {hn : 5 ≤ n} {I : Type}
    (V : I → Prefix n hn → Prop) (u : Prefix n hn) (f : Formula I) :
    forces prefixRel V u f ↔
      forces (@cRel n (n - 2))
        (fun i v => ∃ h, V i ⟨v, h⟩) u.val f := by
  induction f generalizing u with
  | atom i =>
    exact ⟨fun h => ⟨u.property, h⟩, fun ⟨_, h⟩ => h⟩
  | all f ih => exact forall_congr' (fun i => ih i u)
  | any f ih => exact exists_congr (fun i => ih i u)
  | imp f g ihf ihg =>
    constructor
    · intro h v hv
      let v' : Prefix n hn := ⟨v, prefix_closed u v hv⟩
      exact fun hf => (ihg v').mp (h v' hv ((ihf v').mpr hf))
    · intro h v hv hf
      exact (ihg v).mpr (h v.val hv ((ihf v).mp hf))

private theorem prefix_valid {n : ℕ} {hn : 5 ≤ n} {I : Type} (f : Formula I)
    (h : Valid (@cRel n (n - 2)) f) : Valid (@prefixRel n hn) f := by
  intro V hv u
  apply (prefix_forces V u f).mpr
  apply h
  intro i a b hab
  rintro ⟨ha, hV⟩
  let a' : Prefix n hn := ⟨a, ha⟩
  let b' : Prefix n hn := ⟨b, prefix_closed a' b hab⟩
  exact ⟨b'.property, hv i a' b' hab hV⟩

private def prefixPoint {n : ℕ} {hn : 5 ≤ n} (i : ℕ) (hi : i < n - 3)
    (j : Fin 4) (ht : i = 0 → j.val < 2) : Prefix n hn :=
  ⟨⟨point (i := i) (by omega) j ht (by omega), by simp only [point]; omega⟩, Or.inl hi⟩

private theorem prefix_rel_of_adj {n : ℕ} {hn : 5 ≤ n} {u v : Prefix n hn}
    (h : v.val.val.val.1.val + 1 = u.val.val.val.1.val)
    (hb : v.val.val.val.1.val = 0 ∨ u.val.val.val.2 ≠ v.val.val.val.2) : prefixRel u v := by
  exact Or.inr (Or.inr ⟨h, hb.elim Or.inl (fun h' => Or.inr (Or.inr (Or.inr h')))⟩)

private theorem prefix_adj_cover {n : ℕ} {hn : 5 ≤ n} {u v : Prefix n hn}
    (ha : v.val.val.val.1.val + 1 = u.val.val.val.1.val)
    (h : prefixRel u v) : Covers prefixRel u v := by
  refine ⟨h, ?_, ?_⟩
  · rintro rfl
    omega
  · intro z huz hzv
    have hzu := level_le huz
    have hvz := level_le hzv
    by_cases hEq : z.val.val.val.1.val = u.val.val.val.1.val
    · exact Or.inl (Subtype.ext (Subtype.ext (Subtype.ext (same_level huz hEq).symm)))
    · exact Or.inr (Subtype.ext (Subtype.ext (Subtype.ext (same_level hzv (by omega)))))

private theorem prefix_cover_adj {n : ℕ} {hn : 5 ≤ n} {u v : Prefix n hn}
    (h : Covers prefixRel u v) :
    v.val.val.val.1.val + 1 = u.val.val.val.1.val := by
  have hle := level_le h.1
  have hlt : v.val.val.val.1.val < u.val.val.val.1.val := by
    by_contra! hh
    exact h.2.1 (Subtype.ext (Subtype.ext (Subtype.ext (same_level h.1 (by omega)))))
  by_contra hg
  have hu : u.val.val.val.1.val ≤ n - 3 := u.property.elim (by omega) (by omega)
  let i := u.val.val.val.1.val - 1
  have hpos : 0 < i := by dsimp [i]; omega
  have hi : i < n - 3 := by dsimp [i]; omega
  obtain ⟨j, hju, hjv⟩ := exists_third u.val.val.val.2 v.val.val.val.2
  let z : Prefix n hn := prefixPoint i hi j (by omega)
  have hzi : z.val.val.val.1.val = i := rfl
  have hzu : prefixRel u z := prefix_rel_of_adj (by dsimp [i] at hzi; omega)
    (Or.inr hju.symm)
  have hzv : prefixRel z v := by
    by_cases hh : v.val.val.val.1.val + 1 = i
    · exact prefix_rel_of_adj (hh.trans hzi.symm) (Or.inr hjv)
    · exact Or.inr (Or.inl (by dsimp [i] at hzi; omega))
  rcases h.2.2 z hzu hzv with he | he
  · rw [he] at hzi
    dsimp [i] at hzi
    omega
  · rw [he] at hzi
    dsimp [i] at hzi
    omega

private theorem prefix_branch {n : ℕ} (hn : 5 ≤ n) (u : Prefix n hn) :
    (u.val.val.val.1.val = 1 → Nonempty ({v // Covers prefixRel u v} ≃ Fin 2)) ∧
    (2 ≤ u.val.val.val.1.val → Nonempty (Fin 3 ↪ {v // Covers prefixRel u v})) := by
  have hu : u.val.val.val.1.val ≤ n - 3 := u.property.elim (by omega) (by omega)
  constructor
  · intro h
    let lift (j : Fin 2) : Prefix n hn := prefixPoint 0 (by omega) ⟨j.val, by omega⟩
      (fun _ => j.isLt)
    let liftCover (j : Fin 2) : {v // Covers prefixRel u v} :=
      ⟨lift j, prefix_adj_cover (by simpa [lift, prefixPoint, point] using h.symm)
        (prefix_rel_of_adj (by simpa [lift, prefixPoint, point] using h.symm) (Or.inl rfl))⟩
    refine ⟨(Equiv.ofBijective liftCover ⟨?_, ?_⟩).symm⟩
    · intro a b hab
      exact Fin.ext (congrArg (fun p : {v // Covers prefixRel u v} => p.val.val.val.val.2.val) hab)
    · intro v
      have hv := prefix_cover_adj v.property
      have hz : v.val.val.val.val.1.val = 0 := by omega
      exact ⟨⟨v.val.val.val.val.2.val, v.val.val.val.property.1 hz⟩,
        Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext
          (Fin.ext hz.symm) (Fin.ext rfl)))))⟩
  · intro h
    let i := u.val.val.val.1.val - 1
    have hi : i < n - 3 := by dsimp [i]; omega
    let lift (j : Fin 3) : Prefix n hn :=
      prefixPoint i hi (u.val.val.val.2.succAbove j) (by dsimp [i]; omega)
    have hlevel (j : Fin 3) : (lift j).val.val.val.1.val + 1 = u.val.val.val.1.val := by
      change i + 1 = _
      dsimp [i]
      omega
    let liftCover (j : Fin 3) : {v // Covers prefixRel u v} :=
      ⟨lift j, prefix_adj_cover (hlevel j) (prefix_rel_of_adj (hlevel j)
        (Or.inr (Fin.succAbove_ne _ _).symm))⟩
    refine ⟨⟨liftCover, ?_⟩⟩
    intro a b hab
    exact Fin.succAbove_right_injective
      (congrArg (fun p : {v // Covers prefixRel u v} => p.val.val.val.val.2) hab)

end OMA.MO449594

open OMA.MO449594

theorem OMA.solution : type_of% @OMA.S_mo_449594.main := by
  constructor
  · intro n hn
    exact ⟨challenge n, fun _ => valid_challenge, fun _ => invalid_challenge hn⟩
  · intro n hn
    exact ⟨prefix_branch hn, fun _ => prefix_valid⟩
