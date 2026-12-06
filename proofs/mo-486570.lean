import OMAStatements.S_mo_486570
import Mathlib

/-!
# Structural completeness of Gödel–Dummett logic

We formalize Dzik and Wroński's semantic proof of the structural completeness of
Gödel–Dummett logic over finite linear Heyting algebras `C n = Fin (n + 2)`.

Given a finite context `Γ : List F`, formula `a : F`, and valuation `v : Nat → C n`
with `ev v P = ⊤` where `P = ⋀ Γ`, we define the substitution
`s x := if v x = 0 then (¬¬P) ∧ (P → x) else (P → x)`.
For any valuation `w : Nat → C m`:
- if `ev w P ≠ 0`, `z ↦ gi (ev w P) z` is an exact Heyting endomorphism sending `ev w P ↦ ⊤`,
  so `ev w (sub s P) = ⊤`;
- if `ev w P = 0`, then `ev w (sub s x) = (if v x = 0 then 0 else ⊤)`, which is a Heyting
  homomorphism `C n → C m` preserving `⊤`, so again `ev w (sub s P) = ⊤`.
Thus every `p ∈ Γ` is valid under `sub s`, whence `sub s a` is valid; evaluating at `v`
recovers `ev v (sub s a) = ev v a = ⊤`.
-/

namespace OMA.Mo486570

open OMA.S_mo_486570

lemma zero_lt_top (n : ℕ) : (0 : C n) < ⊤ := by
  change (0 : ℕ) < n + 1
  exact Nat.zero_lt_succ n

lemma top_ne_zero (n : ℕ) : (⊤ : C n) ≠ 0 :=
  ne_of_gt (zero_lt_top n)

lemma not_top_le_zero (n : ℕ) : ¬ ((⊤ : C n) ≤ 0) :=
  not_le_of_gt (zero_lt_top n)

lemma gi_zero (n : ℕ) (a : C n) : gi 0 a = ⊤ := by
  unfold gi
  simp

lemma gi_top (n : ℕ) (a : C n) : gi ⊤ a = a := by
  unfold gi
  split_ifs with h
  · exact le_antisymm h le_top
  · rfl

lemma gi_self (n : ℕ) (a : C n) : gi a a = ⊤ := by
  unfold gi
  simp

lemma min_eq_top_iff {n : ℕ} {a b : C n} : min a b = ⊤ ↔ a = ⊤ ∧ b = ⊤ := by
  constructor
  · intro h
    exact ⟨le_antisymm le_top (h ▸ min_le_left a b), le_antisymm le_top (h ▸ min_le_right a b)⟩
  · rintro ⟨rfl, rfl⟩
    simp

lemma min_eq_zero_iff {n : ℕ} {a b : C n} : min a b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    rcases min_cases a b with ⟨hm, _⟩ | ⟨hm, _⟩
    · left; exact hm ▸ h
    · right; exact hm ▸ h
  · rintro (rfl | rfl)
    · exact le_antisymm (min_le_left 0 _) (Fin.zero_le _)
    · exact le_antisymm (min_le_right _ 0) (Fin.zero_le _)

lemma max_eq_zero_iff {n : ℕ} {a b : C n} : max a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨le_antisymm (h ▸ le_max_left a b) (Fin.zero_le a),
      le_antisymm (h ▸ le_max_right a b) (Fin.zero_le b)⟩
  · rintro ⟨rfl, rfl⟩
    simp

def negF (p : F) : F := F.imp p F.bot

def topF : F := F.imp F.bot F.bot

def conjList : List F → F
  | [] => topF
  | p :: ps => F.conj p (conjList ps)

lemma ev_topF {n : ℕ} (v : Nat → C n) : ev v topF = ⊤ := by
  simp [topF, ev, gi_self]

lemma ev_conjList_iff {n : ℕ} (v : Nat → C n) (L : List F) :
    ev v (conjList L) = ⊤ ↔ ∀ p ∈ L, ev v p = ⊤ := by
  induction L with
  | nil => simp [conjList, ev_topF]
  | cons p ps ih =>
    simp [conjList, ev, ih]

lemma ev_negF {n : ℕ} (v : Nat → C n) (p : F) :
    ev v (negF p) = if ev v p = 0 then ⊤ else 0 := by
  simp only [negF, ev, gi]
  by_cases h : ev v p = 0
  · simp [h]
  · have hnot : ¬ (ev v p ≤ 0) := fun hle => h (le_antisymm hle (Fin.zero_le _))
    simp [h, hnot]

lemma ev_negF_negF {n : ℕ} (v : Nat → C n) (p : F) :
    ev v (negF (negF p)) = if ev v p = 0 then 0 else ⊤ := by
  rw [ev_negF, ev_negF]
  by_cases h : ev v p = 0
  · simp [h, top_ne_zero]
  · simp [h]

lemma ev_sub {n : ℕ} (w : Nat → C n) (s : Nat → F) (φ : F) :
    ev w (sub s φ) = ev (fun x => ev w (s x)) φ := by
  induction φ with
  | var x => rfl
  | bot => rfl
  | conj a b iha ihb => simp [sub, ev, iha, ihb]
  | disj a b iha ihb => simp [sub, ev, iha, ihb]
  | imp a b iha ihb => simp [sub, ev, iha, ihb]

lemma sub_conjList (s : Nat → F) (L : List F) :
    sub s (conjList L) = conjList (L.map (sub s)) := by
  induction L with
  | nil => simp [conjList, topF, sub]
  | cons p ps ih => simp [conjList, sub, ih]

lemma gi_pos_hom {m : ℕ} {c : C m} (hc : c ≠ 0) (w : Nat → C m) (φ : F) :
    ev (fun x => gi c (w x)) φ = gi c (ev w φ) := by
  induction φ with
  | var x => rfl
  | bot =>
    change 0 = gi c 0
    unfold gi
    split_ifs with h
    · exfalso; exact hc (le_antisymm h (Fin.zero_le _))
    · rfl
  | conj a b iha ihb =>
    simp only [ev, iha, ihb]
    unfold gi
    by_cases ha : c ≤ ev w a <;> by_cases hb : c ≤ ev w b
    · have hab : c ≤ min (ev w a) (ev w b) := le_min ha hb
      simp [ha, hb, hab]
    · have hab : ¬ c ≤ min (ev w a) (ev w b) := fun h => hb (h.trans (min_le_right _ _))
      have hmin' : min (ev w a) (ev w b) = ev w b := min_eq_right (le_trans (le_of_lt (lt_of_not_ge hb)) ha)
      simp [ha, hb, hmin']
    · have hab : ¬ c ≤ min (ev w a) (ev w b) := fun h => ha (h.trans (min_le_left _ _))
      have hmin' : min (ev w a) (ev w b) = ev w a := min_eq_left (le_trans (le_of_lt (lt_of_not_ge ha)) hb)
      simp [ha, hb, hmin']
    · have hab : ¬ c ≤ min (ev w a) (ev w b) := fun h => ha (h.trans (min_le_left _ _))
      simp [ha, hb, hab]
  | disj a b iha ihb =>
    simp only [ev, iha, ihb]
    unfold gi
    by_cases ha : c ≤ ev w a <;> by_cases hb : c ≤ ev w b
    · have hab : c ≤ max (ev w a) (ev w b) := le_trans ha (le_max_left _ _)
      simp [ha, hb, hab]
    · have hab : c ≤ max (ev w a) (ev w b) := le_trans ha (le_max_left _ _)
      simp [ha, hb, hab]
    · have hab : c ≤ max (ev w a) (ev w b) := le_trans hb (le_max_right _ _)
      simp [ha, hb, hab]
    · have hab : ¬ c ≤ max (ev w a) (ev w b) := by
        intro h
        rcases le_max_iff.mp h with h1 | h2
        · exact ha h1
        · exact hb h2
      simp [ha, hb, hab]
  | imp a b iha ihb =>
    simp only [ev, iha, ihb]
    by_cases hab : ev w a ≤ ev w b
    · have h1 : gi (ev w a) (ev w b) = ⊤ := if_pos hab
      rw [h1]
      by_cases ha : c ≤ ev w a <;> by_cases hb : c ≤ ev w b
      · simp [gi, ha, hb]
      · exfalso; exact hb (le_trans ha hab)
      · have hga : gi c (ev w a) = ev w a := by unfold gi; simp [ha]
        have hgb : gi c (ev w b) = ⊤ := by unfold gi; simp [hb]
        rw [hga, hgb]
        simp [gi]
      · have hga : gi c (ev w a) = ev w a := by unfold gi; simp [ha]
        have hgb : gi c (ev w b) = ev w b := by unfold gi; simp [hb]
        rw [hga, hgb]
        simp [gi, hab]
    · have hba : ev w b < ev w a := lt_of_not_ge hab
      have h1 : gi (ev w a) (ev w b) = ev w b := by unfold gi; simp [hab]
      rw [h1]
      by_cases hb : c ≤ ev w b
      · have ha : c ≤ ev w a := le_trans hb (le_of_lt hba)
        have hga : gi c (ev w a) = ⊤ := by unfold gi; simp [ha]
        have hgb : gi c (ev w b) = ⊤ := by unfold gi; simp [hb]
        rw [hga, hgb, gi_self]
      · by_cases ha : c ≤ ev w a
        · have hga : gi c (ev w a) = ⊤ := by unfold gi; simp [ha]
          have hgb : gi c (ev w b) = ev w b := by unfold gi; simp [hb]
          rw [hga, hgb, gi_top]
        · have hga : gi c (ev w a) = ev w a := by unfold gi; simp [ha]
          have hgb : gi c (ev w b) = ev w b := by unfold gi; simp [hb]
          rw [hga, hgb, h1]

lemma collapse_hom {n m : ℕ} (v : Nat → C n) (φ : F) :
    ev (fun x => if v x = 0 then (0 : C m) else ⊤) φ =
      if ev v φ = 0 then (0 : C m) else ⊤ := by
  induction φ with
  | var x => rfl
  | bot => simp [ev]
  | conj a b iha ihb =>
    simp only [ev, iha, ihb, min_eq_zero_iff]
    by_cases ha : ev v a = 0 <;> by_cases hb : ev v b = 0 <;> simp [ha, hb]
  | disj a b iha ihb =>
    simp only [ev, iha, ihb, max_eq_zero_iff]
    by_cases ha : ev v a = 0 <;> by_cases hb : ev v b = 0 <;> simp [ha, hb]
  | imp a b iha ihb =>
    simp only [ev, iha, ihb]
    by_cases ha : ev v a = 0
    · have hle : ev v a ≤ ev v b := ha ▸ Fin.zero_le _
      have hgi : gi (ev v a) (ev v b) = ⊤ := by unfold gi; simp [hle]
      simp [ha, gi_zero, top_ne_zero, hgi]
    · by_cases hb : ev v b = 0
      · have hnot : ¬ (ev v a ≤ ev v b) := by
          intro h
          exact ha (le_antisymm (hb ▸ h) (Fin.zero_le _))
        have hgi : gi (ev v a) (ev v b) = 0 := by unfold gi; rw [if_neg hnot, hb]
        have hnot' : ¬ ((⊤ : C m) ≤ 0) := not_top_le_zero m
        simp [ha, hb, gi, hnot', hgi]
      · have hgi_nz : gi (ev v a) (ev v b) ≠ 0 := by
          unfold gi
          split_ifs
          · exact top_ne_zero n
          · exact hb
        simp [ha, hb, hgi_nz, gi_self]

def projSubst {n : ℕ} (v : Nat → C n) (P : F) (x : Nat) : F :=
  if v x = 0 then F.conj (negF (negF P)) (F.imp P (F.var x))
  else F.imp P (F.var x)

lemma valid_sub_conjList {n : ℕ} (v : Nat → C n) (P : F) (hvP : ev v P = ⊤) :
    Valid (sub (projSubst v P) P) := by
  intro m w
  rw [ev_sub]
  by_cases hwP : ev w P = 0
  · have hfn : (fun x => ev w (projSubst v P x)) = fun x => if v x = 0 then (0 : C m) else ⊤ := by
      funext x
      unfold projSubst
      by_cases hx : v x = 0
      · simp only [hx, ↓reduceIte, ev, ev_negF_negF, hwP, gi_zero]
        exact le_antisymm (min_le_left 0 _) (Fin.zero_le _)
      · simp only [hx, ↓reduceIte, ev, hwP, gi_zero]
    rw [hfn, collapse_hom, hvP]
    simp [top_ne_zero]
  · have hfn : (fun x => ev w (projSubst v P x)) = fun x => gi (ev w P) (w x) := by
      funext x
      unfold projSubst
      by_cases hx : v x = 0
      · simp only [hx, ↓reduceIte, ev, ev_negF_negF, hwP]
        exact min_eq_right le_top
      · simp only [hx, ↓reduceIte, ev]
    rw [hfn, gi_pos_hom hwP, gi_self]

lemma ev_self_sub {n : ℕ} (v : Nat → C n) (P : F) (hvP : ev v P = ⊤) (a : F) :
    ev v (sub (projSubst v P) a) = ev v a := by
  rw [ev_sub]
  have hfn : (fun x => ev v (projSubst v P x)) = v := by
    funext x
    unfold projSubst
    by_cases hx : v x = 0
    · simp only [hx, ↓reduceIte, ev, ev_negF_negF, hvP, top_ne_zero, gi_top]
      exact min_eq_right le_top
    · simp only [hx, ↓reduceIte, ev, hvP, gi_top]
  rw [hfn]

end OMA.Mo486570

theorem OMA.solution : type_of% @OMA.S_mo_486570.main := by
  intro Γ a hadm n v hvΓ
  let P := OMA.Mo486570.conjList Γ
  have hvP : OMA.S_mo_486570.ev v P = ⊤ :=
    (OMA.Mo486570.ev_conjList_iff v Γ).mpr hvΓ
  let s := OMA.Mo486570.projSubst v P
  have hvalidP : OMA.S_mo_486570.Valid (OMA.S_mo_486570.sub s P) :=
    OMA.Mo486570.valid_sub_conjList v P hvP
  have hvalidΓ : ∀ p ∈ Γ, OMA.S_mo_486570.Valid (OMA.S_mo_486570.sub s p) := by
    intro p hp m w
    have hconj := hvalidP m w
    rw [OMA.Mo486570.sub_conjList, OMA.Mo486570.ev_conjList_iff] at hconj
    exact hconj (OMA.S_mo_486570.sub s p) (List.mem_map_of_mem hp)
  have hvalida : OMA.S_mo_486570.Valid (OMA.S_mo_486570.sub s a) := hadm s hvalidΓ
  have hev := hvalida n v
  rwa [OMA.Mo486570.ev_self_sub v P hvP a] at hev
