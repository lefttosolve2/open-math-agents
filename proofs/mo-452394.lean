import OMAStatements.S_mo_452394

open CategoryTheory
open OMA.S_mo_452394

namespace Mo452394Disproof

/-!
### A `5`-element `2`-coskeletally strong symmetric monoidal `Γ₂`-set whose right Kan extension
admits no lax monoidal structure

Define `counterX : Fin_*^{≤ 2} ⥤ Set_*` on `k ∈ {0, 1, 2}` by `counterX(0_+) = {pt}` (size `1`),
`counterX(1_+) = {pt, sing 0}` (size `2`), and
`counterX(2_+) = {pt, sing 0, sing 1, wxor, wand}` (size `5`), where `pr₁(wxor) = pr₂(wxor) =
sing 0`, `∇(wxor) = pt`, `pr₁(wand) = pr₂(wand) = pt`, and `∇(wand) = sing 0`. Since every partial
smash product `p * q ≤ 2` satisfies `p = 0`, `q = 0`, `p = 1`, or `q = 1`, `counterX` carries a
unique `2`-coskeletally strong symmetric monoidal structure (`counterXMonoidal`).

For any right Kan extension `(F, α)` of `counterX` along `incl : Fin_*^{≤ 2} ↪ Fin_*` equipped with
any `F.LaxMonoidal` (neither symmetry nor compatibility with `counterXMonoidal` is required), the
universal property of `F.IsRightKanExtension α` shows `α_{1_+}` is bijective and `α_{2_+}` is
surjective. Evaluating the induced `{pt, sing 0}`-functional of `Z = μ_{F,2,2}(x̃, ã) ∈ F(4_+)` on
row `0`, `{(1, 0)}`, `{(1, 1)}`, and `Fin 2 × Fin 2` yields a contradiction in two disjoint unions.
-/

private inductive XCarrier (k : ℕ) : Type
  | pt : XCarrier k
  | sing (i : Fin k) : XCarrier k
  | wxor (hk : k = 2) : XCarrier k
  | wand (hk : k = 2) : XCarrier k

private def ofOpt {l : ℕ} : Option (Fin l) → XCarrier l
  | none => .pt
  | some j => .sing j

private def xXor {l : ℕ} : Option (Fin l) → Option (Fin l) → XCarrier l
  | none, v => ofOpt v
  | some j, none => .sing j
  | some j₁, some j₂ =>
      if j₁.1 = j₂.1 then .pt
      else if hl : l = 2 then .wxor hl else .pt

private def xAnd {l : ℕ} : Option (Fin l) → Option (Fin l) → XCarrier l
  | some j₁, some j₂ =>
      if j₁.1 = j₂.1 then .sing j₁
      else if hl : l = 2 then .wand hl else .pt
  | _, _ => .pt

private def xAct {k l : ℕ} (f : Option (Fin k) → Option (Fin l)) : XCarrier k → XCarrier l
  | .pt => .pt
  | .sing i => ofOpt (f (some i))
  | .wxor hk => xXor (f (some ⟨0, by omega⟩)) (f (some ⟨1, by omega⟩))
  | .wand hk => xAnd (f (some ⟨0, by omega⟩)) (f (some ⟨1, by omega⟩))

private lemma xAct_ofOpt {l m : ℕ} (g : Option (Fin l) → Option (Fin m)) (hg : g none = none)
    (u : Option (Fin l)) : xAct g (ofOpt u) = ofOpt (g u) := by
  cases u with
  | none => simp [ofOpt, xAct, hg]
  | some j => rfl

private lemma xXor_self {m : ℕ} (w : Option (Fin m)) : xXor w w = .pt := by
  cases w with
  | none => rfl
  | some j => simp [xXor]

private lemma xXor_comm {m : ℕ} (w₁ w₂ : Option (Fin m)) : xXor w₁ w₂ = xXor w₂ w₁ := by
  cases w₁ with
  | none => cases w₂ <;> rfl
  | some j₁ =>
    cases w₂ with
    | none => rfl
    | some j₂ =>
      by_cases h : j₁.1 = j₂.1
      · simp [xXor, h]
      · have h' : j₂.1 ≠ j₁.1 := Ne.symm h
        simp [xXor, h, h']

private lemma xAnd_self {m : ℕ} (w : Option (Fin m)) : xAnd w w = ofOpt w := by
  cases w with
  | none => rfl
  | some j => simp [xAnd, ofOpt]

private lemma xAnd_comm {m : ℕ} (w₁ w₂ : Option (Fin m)) : xAnd w₁ w₂ = xAnd w₂ w₁ := by
  cases w₁ with
  | none => cases w₂ <;> rfl
  | some j₁ =>
    cases w₂ with
    | none => rfl
    | some j₂ =>
      by_cases h : j₁.1 = j₂.1
      · have he : j₁ = j₂ := Fin.ext h
        subst he; simp [xAnd]
      · have h' : j₂.1 ≠ j₁.1 := Ne.symm h
        simp [xAnd, h, h']

private lemma two_vals_of_ne {j₁ j₂ : Fin 2} (h : j₁.1 ≠ j₂.1) :
    (j₁ = ⟨0, by omega⟩ ∧ j₂ = ⟨1, by omega⟩) ∨
      (j₁ = ⟨1, by omega⟩ ∧ j₂ = ⟨0, by omega⟩) := by
  rcases j₁ with ⟨_ | _ | n₁, h1⟩ <;> rcases j₂ with ⟨_ | _ | n₂, h2⟩
  · exact False.elim (h rfl)
  · exact Or.inl ⟨rfl, rfl⟩
  · omega
  · exact Or.inr ⟨rfl, rfl⟩
  · exact False.elim (h rfl)
  · omega
  · omega
  · omega
  · omega

private lemma xAct_id {k : ℕ} (z : XCarrier k) : xAct id z = z := by
  rcases z with _ | _ | rfl | rfl
  · rfl
  · rfl
  · simp [xAct, xXor]
  · simp [xAct, xAnd]

private lemma xAct_comp {k l m : ℕ} (hl : l ≤ 2)
    (f : Option (Fin k) → Option (Fin l)) (g : Option (Fin l) → Option (Fin m))
    (hg : g none = none) (z : XCarrier k) :
    xAct g (xAct f z) = xAct (g ∘ f) z := by
  cases z with
  | pt => rfl
  | sing i => exact xAct_ofOpt g hg (f (some i))
  | wxor hk =>
    simp only [xAct, Function.comp_apply]
    rcases f (some ⟨0, by omega⟩) with _ | j₁ <;> rcases f (some ⟨1, by omega⟩) with _ | j₂
    · simp [xXor, ofOpt, hg]
    · simp [xXor, ofOpt, hg]
    · simp only [xXor, hg]; cases g (some j₁) <;> rfl
    · by_cases h : j₁.1 = j₂.1
      · have he : j₁ = j₂ := Fin.ext h
        subst he; simp only [xXor, ↓reduceIte]; exact (xXor_self _).symm
      · have hl2 : l = 2 := by have := j₁.2; have := j₂.2; omega
        subst hl2
        simp only [xXor, h, ↓reduceIte, ↓reduceDIte]
        rcases two_vals_of_ne h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact xXor_comm _ _
  | wand hk =>
    simp only [xAct, Function.comp_apply]
    rcases f (some ⟨0, by omega⟩) with _ | j₁ <;> rcases f (some ⟨1, by omega⟩) with _ | j₂
    · simp [xAnd, hg]
    · simp [xAnd, hg]
    · simp only [xAnd, hg]; cases g (some j₁) <;> rfl
    · by_cases h : j₁.1 = j₂.1
      · have he : j₁ = j₂ := Fin.ext h
        subst he; simp only [xAnd, ↓reduceIte]; exact (xAnd_self _).symm
      · have hl2 : l = 2 := by have := j₁.2; have := j₂.2; omega
        subst hl2
        simp only [xAnd, h, ↓reduceIte, ↓reduceDIte]
        rcases two_vals_of_ne h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact xAnd_comm _ _

private def counterX : FinPtLe2 ⥤ Pointed.{0} where
  obj p := Pointed.mk (XCarrier p.obj) .pt
  map f := ⟨xAct f.hom.toFun, rfl⟩
  map_id _ := Pointed.Hom.ext (funext xAct_id)
  map_comp {_ q _} f g :=
    Pointed.Hom.ext (funext fun z =>
      (xAct_comp q.2 f.hom.toFun g.hom.toFun g.hom.map_point z).symm)

private lemma xcarrier0_eq_pt (z : XCarrier 0) : z = .pt := by
  cases z with
  | pt => rfl
  | sing i => exact Fin.elim0 i
  | wxor hk => omega
  | wand hk => omega

private lemma counterX_pointed : IsPointedGamma2Set counterX :=
  ⟨fun Y => ⟨⟨⟨fun _ => Y.point, rfl⟩, fun f =>
      Pointed.Hom.ext (funext fun z => (congrArg f.toFun (xcarrier0_eq_pt z)).trans f.map_point)⟩⟩,
   fun _ => ⟨⟨⟨fun _ => .pt, rfl⟩, fun f =>
      Pointed.Hom.ext (funext fun y => xcarrier0_eq_pt (f.toFun y))⟩⟩⟩

private lemma mul_eq_two_left {p q : ℕ} (h : p * q ≤ 2) (i : Fin p) (hq : q = 2) :
    p * q = 2 := by
  subst hq
  have hp1 : 1 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)
  omega

private lemma mul_eq_two_right {p q : ℕ} (h : p * q ≤ 2) (hp : p = 2) (j : Fin q) :
    p * q = 2 := by
  subst hp
  have hq1 : 1 ≤ q := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2)
  omega

private lemma not_two_two {p q : ℕ} (h : p * q ≤ 2) (hp : p = 2) (hq : q = 2) : False := by
  subst hp; subst hq; omega

private lemma eq_one_of_mul_two_left {p q : ℕ} (h : p * q ≤ 2) (i : Fin p) (hq : q = 2) :
    p = 1 := by
  subst hq; have : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2; omega

private lemma eq_one_of_mul_two_right {p q : ℕ} (h : p * q ≤ 2) (hp : p = 2) (j : Fin q) :
    q = 1 := by
  subst hp; have : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2; omega

private def xMul {p q : ℕ} (h : p * q ≤ 2) : XCarrier p → XCarrier q → XCarrier (p * q)
  | .pt, _ => .pt
  | _, .pt => .pt
  | .sing i, .sing j => .sing (finProdFinEquiv (i, j))
  | .sing i, .wxor hq => .wxor (mul_eq_two_left h i hq)
  | .sing i, .wand hq => .wand (mul_eq_two_left h i hq)
  | .wxor hp, .sing j => .wxor (mul_eq_two_right h hp j)
  | .wand hp, .sing j => .wand (mul_eq_two_right h hp j)
  | .wxor hp, .wxor hq => False.elim (not_two_two h hp hq)
  | .wxor hp, .wand hq => False.elim (not_two_two h hp hq)
  | .wand hp, .wxor hq => False.elim (not_two_two h hp hq)
  | .wand hp, .wand hq => False.elim (not_two_two h hp hq)

private lemma xMul_pt_right {p q : ℕ} (h : p * q ≤ 2) (x : XCarrier p) :
    xMul h x (.pt : XCarrier q) = .pt := by
  cases x <;> rfl

private lemma xMul_ofOpt {p q : ℕ} (h : p * q ≤ 2) (u : Option (Fin p)) (v : Option (Fin q)) :
    xMul h (ofOpt u) (ofOpt v) = ofOpt (finSmashPair u v) := by
  cases u <;> cases v <;> rfl

private lemma eq_two_of_two_fin {q p : ℕ} (h : p * q ≤ 2) (a : Fin p)
    {b₁ b₂ : Fin q} (hb : b₁.1 ≠ b₂.1) : q = 2 := by
  have hp : 1 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le a.1) a.2)
  have hq : q ≤ p * q := Nat.le_mul_of_pos_left q hp
  have := b₁.2; have := b₂.2; omega

private lemma xMul_ofOpt_xXor {p q : ℕ} (h : p * q ≤ 2) (u : Option (Fin p))
    (v₁ v₂ : Option (Fin q)) :
    xMul h (ofOpt u) (xXor v₁ v₂) = xXor (finSmashPair u v₁) (finSmashPair u v₂) := by
  cases u with
  | none => rfl
  | some a =>
    cases v₁ with
    | none => exact xMul_ofOpt h (some a) v₂
    | some b₁ =>
      cases v₂ with
      | none => rfl
      | some b₂ =>
        by_cases hb : b₁.1 = b₂.1
        · have he : b₁ = b₂ := Fin.ext hb
          subst he; simp [ofOpt, xXor, xMul, finSmashPair]
        · have hq2 : q = 2 := eq_two_of_two_fin h a hb
          have hne : (finProdFinEquiv (a, b₁)).1 ≠ (finProdFinEquiv (a, b₂)).1 := fun hc =>
            hb (congrArg (fun x => x.2.1) (finProdFinEquiv.injective (Fin.ext hc)))
          subst hq2
          simp only [ofOpt, xXor, hb, ↓reduceIte, ↓reduceDIte, xMul, finSmashPair, hne]
          rw [dif_pos (mul_eq_two_left h a rfl)]

private lemma xMul_xXor_ofOpt {p q : ℕ} (h : p * q ≤ 2) (u₁ u₂ : Option (Fin p))
    (v : Option (Fin q)) :
    xMul h (xXor u₁ u₂) (ofOpt v) = xXor (finSmashPair u₁ v) (finSmashPair u₂ v) := by
  cases v with
  | none =>
    rw [ofOpt, xMul_pt_right]
    cases u₁ <;> cases u₂ <;> rfl
  | some b =>
    cases u₁ with
    | none => exact xMul_ofOpt h u₂ (some b)
    | some a₁ =>
      cases u₂ with
      | none => rfl
      | some a₂ =>
        by_cases ha : a₁.1 = a₂.1
        · have he : a₁ = a₂ := Fin.ext ha
          subst he; simp [ofOpt, xXor, xMul, finSmashPair]
        · have hp2 : p = 2 := eq_two_of_two_fin (Nat.mul_comm q p ▸ h) b ha
          have hne : (finProdFinEquiv (a₁, b)).1 ≠ (finProdFinEquiv (a₂, b)).1 := fun hc =>
            ha (congrArg (fun x => x.1.1) (finProdFinEquiv.injective (Fin.ext hc)))
          subst hp2
          simp only [ofOpt, xXor, ha, ↓reduceIte, ↓reduceDIte, xMul, finSmashPair, hne]
          rw [dif_pos (mul_eq_two_right h rfl b)]

private lemma xMul_ofOpt_xAnd {p q : ℕ} (h : p * q ≤ 2) (u : Option (Fin p))
    (v₁ v₂ : Option (Fin q)) :
    xMul h (ofOpt u) (xAnd v₁ v₂) = xAnd (finSmashPair u v₁) (finSmashPair u v₂) := by
  cases u with
  | none => rfl
  | some a =>
    cases v₁ with
    | none => rfl
    | some b₁ =>
      cases v₂ with
      | none => rfl
      | some b₂ =>
        by_cases hb : b₁.1 = b₂.1
        · have he : b₁ = b₂ := Fin.ext hb
          subst he; simp [ofOpt, xAnd, xMul, finSmashPair]
        · have hq2 : q = 2 := eq_two_of_two_fin h a hb
          have hne : (finProdFinEquiv (a, b₁)).1 ≠ (finProdFinEquiv (a, b₂)).1 := fun hc =>
            hb (congrArg (fun x => x.2.1) (finProdFinEquiv.injective (Fin.ext hc)))
          subst hq2
          simp only [ofOpt, xAnd, hb, ↓reduceIte, ↓reduceDIte, xMul, finSmashPair, hne]
          rw [dif_pos (mul_eq_two_left h a rfl)]

private lemma xMul_xAnd_ofOpt {p q : ℕ} (h : p * q ≤ 2) (u₁ u₂ : Option (Fin p))
    (v : Option (Fin q)) :
    xMul h (xAnd u₁ u₂) (ofOpt v) = xAnd (finSmashPair u₁ v) (finSmashPair u₂ v) := by
  cases v with
  | none =>
    rw [ofOpt, xMul_pt_right]
    cases u₁ <;> cases u₂ <;> rfl
  | some b =>
    cases u₁ with
    | none => rfl
    | some a₁ =>
      cases u₂ with
      | none => rfl
      | some a₂ =>
        by_cases ha : a₁.1 = a₂.1
        · have he : a₁ = a₂ := Fin.ext ha
          subst he; simp [ofOpt, xAnd, xMul, finSmashPair]
        · have hp2 : p = 2 := eq_two_of_two_fin (Nat.mul_comm q p ▸ h) b ha
          have hne : (finProdFinEquiv (a₁, b)).1 ≠ (finProdFinEquiv (a₂, b)).1 := fun hc =>
            ha (congrArg (fun x => x.1.1) (finProdFinEquiv.injective (Fin.ext hc)))
          subst hp2
          simp only [ofOpt, xAnd, ha, ↓reduceIte, ↓reduceDIte, xMul, finSmashPair, hne]
          rw [dif_pos (mul_eq_two_right h rfl b)]

private lemma symm_one_two (k : Fin (1 * 2)) :
    finProdFinEquiv.symm k = (0, ⟨k.1, by omega⟩) := by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (by simp [finProdFinEquiv])

private lemma symm_two_one (k : Fin (2 * 1)) :
    finProdFinEquiv.symm k = (⟨k.1, by omega⟩, 0) := by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (by simp [finProdFinEquiv])

private lemma xMul_natural {p p' q q' : ℕ} (h : p * q ≤ 2) (h' : p' * q' ≤ 2)
    (f : (p : FinPt) ⟶ p') (g : (q : FinPt) ⟶ q') (x : XCarrier p) (y : XCarrier q) :
    xMul h' (xAct f.toFun x) (xAct g.toFun y) = xAct (finTensorHom f g).toFun (xMul h x y) := by
  rcases x with _ | i | rfl | rfl
  · rfl
  · rcases y with _ | j | rfl | rfl
    · exact xMul_pt_right h' _
    · change xMul h' (ofOpt (f.toFun (some i))) (ofOpt (g.toFun (some j))) =
        ofOpt ((finTensorHom f g).toFun (some (finProdFinEquiv (i, j))))
      rw [xMul_ofOpt]; simp only [finTensorHom, Equiv.symm_apply_apply]
    · have hp1 : p = 1 := eq_one_of_mul_two_left h i rfl
      subst hp1
      rw [Subsingleton.elim i 0]
      change xMul h' (ofOpt (f.toFun (some 0)))
          (xXor (g.toFun (some ⟨0, by omega⟩)) (g.toFun (some ⟨1, by omega⟩))) =
        xXor ((finTensorHom f g).toFun (some ⟨0, by omega⟩))
          ((finTensorHom f g).toFun (some ⟨1, by omega⟩))
      rw [xMul_ofOpt_xXor]; dsimp only [finTensorHom]
      rw [symm_one_two ⟨0, by omega⟩, symm_one_two ⟨1, by omega⟩]
    · have hp1 : p = 1 := eq_one_of_mul_two_left h i rfl
      subst hp1
      rw [Subsingleton.elim i 0]
      change xMul h' (ofOpt (f.toFun (some 0)))
          (xAnd (g.toFun (some ⟨0, by omega⟩)) (g.toFun (some ⟨1, by omega⟩))) =
        xAnd ((finTensorHom f g).toFun (some ⟨0, by omega⟩))
          ((finTensorHom f g).toFun (some ⟨1, by omega⟩))
      rw [xMul_ofOpt_xAnd]; dsimp only [finTensorHom]
      rw [symm_one_two ⟨0, by omega⟩, symm_one_two ⟨1, by omega⟩]
  · rcases y with _ | j | hq | hq
    · exact xMul_pt_right h' _
    · have hq1 : q = 1 := eq_one_of_mul_two_right h rfl j
      subst hq1
      rw [Subsingleton.elim j 0]
      change xMul h' (xXor (f.toFun (some ⟨0, by omega⟩)) (f.toFun (some ⟨1, by omega⟩)))
          (ofOpt (g.toFun (some 0))) =
        xXor ((finTensorHom f g).toFun (some ⟨0, by omega⟩))
          ((finTensorHom f g).toFun (some ⟨1, by omega⟩))
      rw [xMul_xXor_ofOpt]; dsimp only [finTensorHom]
      rw [symm_two_one ⟨0, by omega⟩, symm_two_one ⟨1, by omega⟩]
    · exact False.elim (not_two_two h rfl hq)
    · exact False.elim (not_two_two h rfl hq)
  · rcases y with _ | j | hq | hq
    · exact xMul_pt_right h' _
    · have hq1 : q = 1 := eq_one_of_mul_two_right h rfl j
      subst hq1
      rw [Subsingleton.elim j 0]
      change xMul h' (xAnd (f.toFun (some ⟨0, by omega⟩)) (f.toFun (some ⟨1, by omega⟩)))
          (ofOpt (g.toFun (some 0))) =
        xAnd ((finTensorHom f g).toFun (some ⟨0, by omega⟩))
          ((finTensorHom f g).toFun (some ⟨1, by omega⟩))
      rw [xMul_xAnd_ofOpt]; dsimp only [finTensorHom]
      rw [symm_two_one ⟨0, by omega⟩, symm_two_one ⟨1, by omega⟩]
    · exact False.elim (not_two_two h rfl hq)
    · exact False.elim (not_two_two h rfl hq)

private lemma xAct_map_id_of_eq2 {k l : ℕ} (hk : k = 2) (hl : l = 2) (e : Fin k ≃ Fin l)
    (he0 : (e ⟨0, by omega⟩).1 = 0) (he1 : (e ⟨1, by omega⟩).1 = 1) :
    (xAct (Option.map e) (.wxor hk) = .wxor hl) ∧
      (xAct (Option.map e) (.wand hk) = .wand hl) := by
  subst hk; subst hl
  simp only [xAct, Option.map_some, xXor, xAnd, he0, he1]
  exact ⟨rfl, rfl⟩

private lemma equiv2_fixes {k l : ℕ} (hk : k = 2) (hl : l = 2) (e : Fin k ≃ Fin l)
    (h0 : (e ⟨0, by omega⟩).1 = 0) :
    (xAct (Option.map e) (.wxor hk) = .wxor hl) ∧
      (xAct (Option.map e) (.wand hk) = .wand hl) := by
  refine xAct_map_id_of_eq2 hk hl e h0 ?_
  have hne : e ⟨1, by omega⟩ ≠ e ⟨0, by omega⟩ := fun hc => by
    have := e.injective hc; simp at this
  have h1lt : (e ⟨1, by omega⟩).1 < 2 := hl ▸ (e ⟨1, by omega⟩).2
  have hne' : (e ⟨1, by omega⟩).1 ≠ 0 := fun hc => hne (Fin.ext (hc.trans h0.symm))
  omega

private lemma finProd_zero (a b : ℕ) (i : Fin a) (j : Fin b) (hi : i.1 = 0) (hj : j.1 = 0) :
    (finProdFinEquiv (i, j)).1 = 0 := by
  simp [finProdFinEquiv, hi, hj]

private lemma finProd_symm_zero {a b : ℕ} (k : Fin (a * b)) (hk : k.1 = 0)
    (ha : 0 < a) (hb : 0 < b) :
    finProdFinEquiv.symm k = (⟨0, ha⟩, ⟨0, hb⟩) :=
  finProdFinEquiv.injective (by
    rw [Equiv.apply_symm_apply]; exact Fin.ext (hk.trans (finProd_zero a b _ _ rfl rfl).symm))

private lemma assoc_zero (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (k : Fin (a * b * c)) (hk : k.1 = 0) :
    (finAssocEquiv a b c k).1 = 0 := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have h1 := finProd_symm_zero k hk hab hc
  have h2 := finProd_symm_zero (⟨0, hab⟩ : Fin (a * b)) rfl ha hb
  dsimp only [finAssocEquiv, Equiv.trans_apply]
  rw [h1]
  dsimp only [Equiv.prodCongrLeft, Equiv.coe_fn_mk, Equiv.prodAssoc_apply, Equiv.prodCongrRight]
  rw [h2]
  exact finProd_zero a (b * c) _ _ rfl (finProd_zero b c _ _ rfl rfl)

private lemma left_zero (b : ℕ) (hb : 0 < b) (k : Fin (1 * b)) (hk : k.1 = 0) :
    (finLeftEquiv b k).1 = 0 := by
  dsimp only [finLeftEquiv, Equiv.trans_apply]
  rw [finProd_symm_zero k hk Nat.zero_lt_one hb]; rfl

private lemma right_zero (a : ℕ) (ha : 0 < a) (k : Fin (a * 1)) (hk : k.1 = 0) :
    (finRightEquiv a k).1 = 0 := by
  dsimp only [finRightEquiv, Equiv.trans_apply]
  rw [finProd_symm_zero k hk ha Nat.zero_lt_one]; rfl

private lemma braid_zero (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (k : Fin (a * b)) (hk : k.1 = 0) :
    (finBraidEquiv a b k).1 = 0 := by
  dsimp only [finBraidEquiv, Equiv.trans_apply]
  rw [finProd_symm_zero k hk ha hb]; exact finProd_zero b a _ _ rfl rfl

private def counterXMonoidal : TwoCoskeletalLaxMonoidal counterX where
  ε := ⟨ofOpt, rfl⟩
  μ p q h :=
    { toFun := Quot.lift (fun xy => xMul h xy.1 xy.2) fun _ _ hr => by
        cases hr with
        | left_pt _ => rfl
        | right_pt a => exact xMul_pt_right h a
      map_point := rfl }
  μ_natural f g h h' := Pointed.Hom.ext <| funext <| Quot.ind fun xy =>
    xMul_natural h h' f.hom g.hom xy.1 xy.2
  associativity p q r hpq hqr hl hr :=
    Pointed.Hom.ext <| funext <| Quot.ind fun ⟨qxy, (z : XCarrier r.obj)⟩ => by
    refine Quot.inductionOn qxy fun ⟨(x : XCarrier p.obj), (y : XCarrier q.obj)⟩ => ?_
    change xAct (Option.map (finAssocEquiv p.obj q.obj r.obj)) (xMul hl (xMul hpq x y) z) =
      xMul hr x (xMul hqr y z)
    cases x with
    | pt => rfl
    | sing i =>
      have hp0 : 0 < p.obj := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
      cases y with
      | pt => rfl
      | sing j =>
        have hq0 : 0 < q.obj := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
        cases z with
        | pt => rw [xMul_pt_right, xMul_pt_right]; rfl
        | sing k => exact congrArg XCarrier.sing (by simp [finAssocEquiv])
        | wxor hr2 =>
          exact (equiv2_fixes _ _ _ (assoc_zero _ _ _ hp0 hq0 (by simp_all) _ rfl)).1
        | wand hr2 =>
          exact (equiv2_fixes _ _ _ (assoc_zero _ _ _ hp0 hq0 (by simp_all) _ rfl)).2
      | wxor hq2 =>
        cases z with
        | pt => rw [xMul_pt_right, xMul_pt_right]; rfl
        | sing k =>
          have hr0 : 0 < r.obj := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
          exact (equiv2_fixes _ _ _ (assoc_zero _ _ _ hp0 (by simp_all) hr0 _ rfl)).1
        | wxor hr2 => exact False.elim (not_two_two hqr hq2 hr2)
        | wand hr2 => exact False.elim (not_two_two hqr hq2 hr2)
      | wand hq2 =>
        cases z with
        | pt => rw [xMul_pt_right, xMul_pt_right]; rfl
        | sing k =>
          have hr0 : 0 < r.obj := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
          exact (equiv2_fixes _ _ _ (assoc_zero _ _ _ hp0 (by simp_all) hr0 _ rfl)).2
        | wxor hr2 => exact False.elim (not_two_two hqr hq2 hr2)
        | wand hr2 => exact False.elim (not_two_two hqr hq2 hr2)
    | wxor hp2 =>
      cases y with
      | pt => rfl
      | sing j =>
        have hq0 : 0 < q.obj := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
        cases z with
        | pt => rw [xMul_pt_right, xMul_pt_right]; rfl
        | sing k =>
          have hr0 : 0 < r.obj := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
          exact (equiv2_fixes _ _ _ (assoc_zero _ _ _ (by simp_all) hq0 hr0 _ rfl)).1
        | wxor hr2 => exact absurd (Nat.le_trans
            (Nat.mul_le_mul_right 2 (Nat.le_mul_of_pos_right 2 hq0)) (hp2 ▸ hr2 ▸ hl)) (by omega)
        | wand hr2 => exact absurd (Nat.le_trans
            (Nat.mul_le_mul_right 2 (Nat.le_mul_of_pos_right 2 hq0)) (hp2 ▸ hr2 ▸ hl)) (by omega)
      | wxor hq2 => exact False.elim (not_two_two hpq hp2 hq2)
      | wand hq2 => exact False.elim (not_two_two hpq hp2 hq2)
    | wand hp2 =>
      cases y with
      | pt => rfl
      | sing j =>
        have hq0 : 0 < q.obj := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
        cases z with
        | pt => rw [xMul_pt_right, xMul_pt_right]; rfl
        | sing k =>
          have hr0 : 0 < r.obj := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
          exact (equiv2_fixes _ _ _ (assoc_zero _ _ _ (by simp_all) hq0 hr0 _ rfl)).2
        | wxor hr2 => exact absurd (Nat.le_trans
            (Nat.mul_le_mul_right 2 (Nat.le_mul_of_pos_right 2 hq0)) (hp2 ▸ hr2 ▸ hl)) (by omega)
        | wand hr2 => exact absurd (Nat.le_trans
            (Nat.mul_le_mul_right 2 (Nat.le_mul_of_pos_right 2 hq0)) (hp2 ▸ hr2 ▸ hl)) (by omega)
      | wxor hq2 => exact False.elim (not_two_two hpq hp2 hq2)
      | wand hq2 => exact False.elim (not_two_two hpq hp2 hq2)
  left_unitality q := Pointed.Hom.ext <| funext <| Quot.ind fun ⟨u, (y : XCarrier q.obj)⟩ => by
    cases u with
    | none => rfl
    | some a =>
      have hq : 1 * q.obj ≤ 2 := (Nat.one_mul q.obj).symm ▸ q.2
      change y = xAct (Option.map (finLeftEquiv q.obj)) (xMul hq (.sing a) y)
      cases y with
      | pt => rfl
      | sing j => exact congrArg XCarrier.sing (by simp [finLeftEquiv])
      | wxor hq2 => exact (equiv2_fixes _ hq2 _ (left_zero _ (by simp_all) _ rfl)).1.symm
      | wand hq2 => exact (equiv2_fixes _ hq2 _ (left_zero _ (by simp_all) _ rfl)).2.symm
  right_unitality p := Pointed.Hom.ext <| funext <| Quot.ind fun ⟨(x : XCarrier p.obj), u⟩ => by
    cases u with
    | none =>
      have hp : p.obj * 1 ≤ 2 := (Nat.mul_one p.obj).symm ▸ p.2
      change .pt = xAct (Option.map (finRightEquiv p.obj)) (xMul hp x .pt)
      rw [xMul_pt_right]; rfl
    | some b =>
      have hp : p.obj * 1 ≤ 2 := (Nat.mul_one p.obj).symm ▸ p.2
      change x = xAct (Option.map (finRightEquiv p.obj)) (xMul hp x (.sing b))
      cases x with
      | pt => rfl
      | sing i => exact congrArg XCarrier.sing (by simp [finRightEquiv])
      | wxor hp2 => exact (equiv2_fixes _ hp2 _ (right_zero _ (by simp_all) _ rfl)).1.symm
      | wand hp2 => exact (equiv2_fixes _ hp2 _ (right_zero _ (by simp_all) _ rfl)).2.symm
  symmetry p q hpq hqp :=
    Pointed.Hom.ext <| funext <| Quot.ind fun ⟨(x : XCarrier p.obj), (y : XCarrier q.obj)⟩ => by
    change xMul hqp y x = xAct (Option.map (finBraidEquiv p.obj q.obj)) (xMul hpq x y)
    cases x with
    | pt => rw [xMul_pt_right]; rfl
    | sing i =>
      have hp0 : 0 < p.obj := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
      cases y with
      | pt => rfl
      | sing j => exact congrArg XCarrier.sing (by simp [finBraidEquiv])
      | wxor hq2 => exact (equiv2_fixes _ _ _ (braid_zero _ _ hp0 (by simp_all) _ rfl)).1.symm
      | wand hq2 => exact (equiv2_fixes _ _ _ (braid_zero _ _ hp0 (by simp_all) _ rfl)).2.symm
    | wxor hp2 =>
      cases y with
      | pt => rfl
      | sing j =>
        have hq0 : 0 < q.obj := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
        exact (equiv2_fixes _ _ _ (braid_zero _ _ (by simp_all) hq0 _ rfl)).1.symm
      | wxor hq2 => exact False.elim (not_two_two hpq hp2 hq2)
      | wand hq2 => exact False.elim (not_two_two hpq hp2 hq2)
    | wand hp2 =>
      cases y with
      | pt => rfl
      | sing j =>
        have hq0 : 0 < q.obj := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
        exact (equiv2_fixes _ _ _ (braid_zero _ _ (by simp_all) hq0 _ rfl)).2.symm
      | wxor hq2 => exact False.elim (not_two_two hpq hp2 hq2)
      | wand hq2 => exact False.elim (not_two_two hpq hp2 hq2)

/-! ### Full-faithfulness consequences of `F.IsRightKanExtension α` and `2 × 2` contradiction -/

private def repPt (k : FinPt) : FinPt ⥤ Pointed.{0} where
  obj n := Pointed.mk (Option (k ⟶ n)) none
  map f := ⟨Option.map (· ≫ f), rfl⟩
  map_id _ := Pointed.Hom.ext <| funext fun | none => rfl | some _ => rfl
  map_comp _ _ := Pointed.Hom.ext <| funext fun | none => rfl | some _ => rfl

private lemma rke_surj {F : FinPt ⥤ Pointed.{0}} {α : incl ⋙ F ⟶ counterX}
    (_ : F.IsRightKanExtension α) (k : FinPtLe2) (w : XCarrier k.obj) :
    ∃ z : (F.obj k.obj).X, (α.app k).toFun z = w := by
  let β : incl ⋙ repPt k.obj ⟶ counterX :=
    { app := fun m => ⟨fun (o : Option (k.obj ⟶ m.obj)) =>
        match o with | none => .pt | some u => xAct u.toFun w, rfl⟩
      naturality := fun {m₁ _} g => Pointed.Hom.ext <| funext fun
        | none => rfl
        | some u => (xAct_comp m₁.2 u.toFun g.hom.toFun g.hom.map_point w).symm }
  let γ : repPt k.obj ⟶ F := F.liftOfIsRightKanExtension α (repPt k.obj) β
  have hγ : Functor.whiskerLeft incl γ ≫ α = β := F.liftOfIsRightKanExtension_fac α (repPt k.obj) β
  refine ⟨(γ.app k.obj).toFun (some (𝟙 k.obj)), ?_⟩
  exact (congrFun (congrArg Pointed.Hom.toFun (congrArg (fun τ => τ.app k) hγ))
    (some (𝟙 k.obj))).trans (xAct_id w)

private lemma rke_inj {F : FinPt ⥤ Pointed.{0}} {α : incl ⋙ F ⟶ counterX}
    (_ : F.IsRightKanExtension α) (k : FinPtLe2) {z₁ z₂ : (F.obj k.obj).X}
    (hz : (α.app k).toFun z₁ = (α.app k).toFun z₂) : z₁ = z₂ := by
  let mkNT : (F.obj k.obj).X → (repPt k.obj ⟶ F) := fun z =>
    { app := fun n => ⟨fun (o : Option (k.obj ⟶ n)) =>
        match o with | none => (F.obj n).point | some u => (F.map u).toFun z, rfl⟩
      naturality := fun {n₁ _} f => Pointed.Hom.ext <| funext fun (o : Option (k.obj ⟶ n₁)) =>
        match o with
        | none => (show (F.obj _).point = (F.map f).toFun (F.obj _).point from
            (F.map f).map_point.symm)
        | some u => by
            change (F.map (u ≫ f)).toFun z = (F.map f).toFun ((F.map u).toFun z)
            rw [F.map_comp]; rfl }
  have hfac : Functor.whiskerLeft incl (mkNT z₁) ≫ α =
      Functor.whiskerLeft incl (mkNT z₂) ≫ α := by
    refine NatTrans.ext (funext fun m => Pointed.Hom.ext (funext fun o => ?_))
    cases o with
    | none => rfl
    | some u =>
      have h1 := congrFun (congrArg Pointed.Hom.toFun
        (α.naturality (ObjectProperty.homMk (P := fun n : FinPt => n ≤ 2) u : k ⟶ m))) z₁
      have h2 := congrFun (congrArg Pointed.Hom.toFun
        (α.naturality (ObjectProperty.homMk (P := fun n : FinPt => n ≤ 2) u : k ⟶ m))) z₂
      exact h1.trans ((congrArg (xAct u.toFun) hz).trans h2.symm)
  have heq : mkNT z₁ = mkNT z₂ := F.hom_ext_of_isRightKanExtension α _ _ hfac
  have h0 := congrFun (congrArg Pointed.Hom.toFun (congrArg (fun τ => τ.app k.obj) heq))
    (some (𝟙 k.obj))
  change (F.map (𝟙 k.obj)).toFun z₁ = (F.map (𝟙 k.obj)).toFun z₂ at h0
  rw [F.map_id] at h0
  exact h0

private abbrev obj1 : FinPtLe2 := ⟨1, Nat.le_succ 1⟩
private abbrev obj2 : FinPtLe2 := ⟨2, Nat.le_refl 2⟩

private def indHom {n : ℕ} (S : Fin n → Bool) : (n : FinPt) ⟶ (1 : FinPt) where
  toFun
    | none => none
    | some i => if S i then some 0 else none
  map_point := rfl

private def pairHom {n : ℕ} (S U : Fin n → Bool) : (n : FinPt) ⟶ (2 : FinPt) where
  toFun
    | none => none
    | some i => if S i then some 0 else if U i then some 1 else none
  map_point := rfl

private lemma finTensorHom_ind {m n : ℕ} (A : Fin m → Bool) (B : Fin n → Bool) :
    finTensorHom (indHom A) (indHom B) =
      indHom (fun k : Fin (m * n) =>
        A (finProdFinEquiv.symm k).1 && B (finProdFinEquiv.symm k).2) := by
  refine Pointed.Hom.ext (funext fun o => ?_)
  cases o with
  | none => rfl
  | some k =>
    change finSmashPair (if A (finProdFinEquiv.symm k).1 then some 0 else none)
        (if B (finProdFinEquiv.symm k).2 then some 0 else none) =
      if (A (finProdFinEquiv.symm k).1 && B (finProdFinEquiv.symm k).2) then some 0 else none
    cases A (finProdFinEquiv.symm k).1 <;> cases B (finProdFinEquiv.symm k).2 <;> rfl

private def isUnit1 : XCarrier 1 → Bool
  | .sing _ => true
  | _ => false

private lemma xcarrier1_dichotomy (w : XCarrier 1) : w = .pt ∨ w = .sing 0 := by
  cases w with
  | pt => exact Or.inl rfl
  | sing i => exact Or.inr (congrArg XCarrier.sing (Subsingleton.elim i 0))
  | wxor hk => omega
  | wand hk => omega

private def sel0 : Fin 2 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false

private def sel1 : Fin 2 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true

private def selAll : Fin 2 → Bool := fun _ => true

private lemma fin2_or (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private theorem not_main : ¬ (type_of% @OMA.S_mo_452394.main) := by
  intro hmain
  obtain ⟨F, α, _, hRKE, ⟨_⟩⟩ := hmain counterX counterX_pointed ⟨counterXMonoidal⟩
  have hobs_nat : ∀ {n : FinPt} {k l : FinPtLe2} (z : (F.obj n).X)
      (h : n ⟶ k.obj) (g : k.obj ⟶ l.obj),
      (α.app l).toFun ((F.map (h ≫ g)).toFun z) =
        xAct g.toFun ((α.app k).toFun ((F.map h).toFun z)) := by
    intro n k l z h g
    rw [F.map_comp]
    exact congrFun (congrArg Pointed.Hom.toFun
      (α.naturality (ObjectProperty.homMk (P := fun m : FinPt => m ≤ 2) g : k ⟶ l)))
      ((F.map h).toFun z)
  -- Unitality and `rke_inj` determine `μ_F` on `F(1_+) ∧ F(1_+)`
  let e : (F.obj 1).X := (Functor.LaxMonoidal.ε F).toFun (some 0)
  have hid1 : (finIsoOfEquiv (finLeftEquiv 1)).hom = 𝟙 (1 : FinPt) := by
    refine Pointed.Hom.ext (funext fun o => ?_)
    cases o with
    | none => rfl
    | some i => exact congrArg some (Fin.ext (by omega))
  have hlu1 : ∀ y : (F.obj 1).X,
      (Functor.LaxMonoidal.μ F (1 : FinPt) (1 : FinPt)).toFun (Quot.mk _ (e, y)) = y := by
    intro y
    have h := (congrFun (congrArg Pointed.Hom.toFun
      (Functor.LaxMonoidal.left_unitality F (1 : FinPt))) (Quot.mk _ (some 0, y))).symm
    change (F.map (finIsoOfEquiv (finLeftEquiv 1)).hom).toFun
      ((Functor.LaxMonoidal.μ F (1 : FinPt) (1 : FinPt)).toFun (Quot.mk _ (e, y))) = y at h
    rw [hid1, F.map_id] at h
    exact h
  obtain ⟨u₁, hu₁⟩ := rke_surj hRKE obj1 (.sing 0)
  have he_obs : (α.app obj1).toFun e = .sing 0 := by
    rcases xcarrier1_dichotomy ((α.app obj1).toFun e) with hpt | hs
    · have hept : e = (F.obj 1).point :=
        rke_inj hRKE obj1 (hpt.trans (α.app obj1).map_point.symm)
      have hμ0 : (Functor.LaxMonoidal.μ F (1 : FinPt) (1 : FinPt)).toFun
          (smashObj (F.obj 1) (F.obj 1)).point = (F.obj (1 : FinPt)).point :=
        (Functor.LaxMonoidal.μ F (1 : FinPt) (1 : FinPt)).map_point
      have h1 := hlu1 u₁
      rw [hept, show Quot.mk (SmashRel (F.obj 1) (F.obj 1)) ((F.obj 1).point, u₁) =
          (smashObj (F.obj 1) (F.obj 1)).point from Quot.sound (SmashRel.left_pt u₁), hμ0] at h1
      have hc : (α.app obj1).toFun u₁ = .pt := by rw [← h1]; exact (α.app obj1).map_point
      rw [hu₁] at hc; cases hc
    · exact hs
  have hmul1 : ∀ x y : (F.obj 1).X,
      isUnit1 ((α.app obj1).toFun
        ((Functor.LaxMonoidal.μ F (1 : FinPt) (1 : FinPt)).toFun (Quot.mk _ (x, y)))) =
        (isUnit1 ((α.app obj1).toFun x) && isUnit1 ((α.app obj1).toFun y)) := by
    intro x y
    rcases xcarrier1_dichotomy ((α.app obj1).toFun x) with hx | hx
    · have hxp : x = (F.obj 1).point :=
        rke_inj hRKE obj1 (hx.trans (α.app obj1).map_point.symm)
      have hμ0 : (Functor.LaxMonoidal.μ F (1 : FinPt) (1 : FinPt)).toFun
          (smashObj (F.obj 1) (F.obj 1)).point = (F.obj (1 : FinPt)).point :=
        (Functor.LaxMonoidal.μ F (1 : FinPt) (1 : FinPt)).map_point
      have hα0 : (α.app obj1).toFun (F.obj (1 : FinPt)).point = .pt := (α.app obj1).map_point
      rw [hx, hxp, show Quot.mk (SmashRel (F.obj 1) (F.obj 1)) ((F.obj 1).point, y) =
          (smashObj (F.obj 1) (F.obj 1)).point from Quot.sound (SmashRel.left_pt y), hμ0, hα0]
      rfl
    · rcases xcarrier1_dichotomy ((α.app obj1).toFun y) with hy | hy
      · have hyp : y = (F.obj 1).point :=
          rke_inj hRKE obj1 (hy.trans (α.app obj1).map_point.symm)
        have hμ0 : (Functor.LaxMonoidal.μ F (1 : FinPt) (1 : FinPt)).toFun
            (smashObj (F.obj 1) (F.obj 1)).point = (F.obj (1 : FinPt)).point :=
          (Functor.LaxMonoidal.μ F (1 : FinPt) (1 : FinPt)).map_point
        have hα0 : (α.app obj1).toFun (F.obj (1 : FinPt)).point = .pt := (α.app obj1).map_point
        rw [hx, hy, hyp, show Quot.mk (SmashRel (F.obj 1) (F.obj 1)) (x, (F.obj 1).point) =
            (smashObj (F.obj 1) (F.obj 1)).point from Quot.sound (SmashRel.right_pt x), hμ0, hα0]
        rfl
      · have hxe : x = e := rke_inj hRKE obj1 (hx.trans he_obs.symm)
        rw [hxe, hlu1 y, he_obs, hy]; rfl
  -- Form `Z = μ_{F,2,2}(zx, za) ∈ F(4_+)` from lifts `zx, za` of `wxor, wand`
  obtain ⟨zx, hzx⟩ := rke_surj hRKE obj2 (.wxor rfl)
  obtain ⟨za, hza⟩ := rke_surj hRKE obj2 (.wand rfl)
  let Z : (F.obj (2 * 2 : FinPt)).X :=
    (Functor.LaxMonoidal.μ F (2 : FinPt) (2 : FinPt)).toFun (Quot.mk _ (zx, za))
  let φ : (Fin (2 * 2) → Bool) → Bool :=
    fun S => isUnit1 ((α.app obj1).toFun ((F.map (indHom S)).toFun Z))
  have hrect : ∀ (A B : Fin 2 → Bool),
      φ (fun k => A (finProdFinEquiv.symm k).1 && B (finProdFinEquiv.symm k).2) =
        (isUnit1 (xAct (indHom A).toFun (.wxor rfl)) &&
          isUnit1 (xAct (indHom B).toFun (.wand rfl))) := by
    intro A B
    dsimp only [φ, Z]
    rw [← finTensorHom_ind A B]
    have hnat := congrFun (congrArg Pointed.Hom.toFun
      (Functor.LaxMonoidal.μ_natural F (indHom A) (indHom B))) (Quot.mk _ (zx, za))
    have hstep : (F.map (finTensorHom (indHom A) (indHom B))).toFun
        ((Functor.LaxMonoidal.μ F (2 : FinPt) (2 : FinPt)).toFun (Quot.mk _ (zx, za))) =
        (Functor.LaxMonoidal.μ F (1 : FinPt) (1 : FinPt)).toFun
          (Quot.mk _ ((F.map (indHom A)).toFun zx, (F.map (indHom B)).toFun za)) :=
      hnat.symm
    rw [hstep, hmul1]
    have hA : (α.app obj1).toFun ((F.map (indHom A)).toFun zx) =
        xAct (indHom A).toFun (.wxor rfl) := by
      have h0 := hobs_nat (k := obj2) (l := obj1) zx (𝟙 (2 : FinPt)) (indHom A)
      rw [Category.id_comp, F.map_id] at h0
      exact h0.trans (congrArg (xAct (indHom A).toFun) hzx)
    have hB : (α.app obj1).toFun ((F.map (indHom B)).toFun za) =
        xAct (indHom B).toFun (.wand rfl) := by
      have h0 := hobs_nat (k := obj2) (l := obj1) za (𝟙 (2 : FinPt)) (indHom B)
      rw [Category.id_comp, F.map_id] at h0
      exact h0.trans (congrArg (xAct (indHom B).toFun) hza)
    rw [hA, hB]
  -- Disjoint union rule: `S ∩ U = ∅`, `φ S = true`, `φ U = false` imply `φ (S ∪ U) = true`
  have hdisj : ∀ (S U : Fin (2 * 2) → Bool),
      (∀ k, S k = true → U k = true → False) →
      φ S = true → φ U = false → φ (fun k => S k || U k) = true := by
    intro S U hd hS hU
    have hc1 : (pairHom S U ≫ indHom sel0 : (2 * 2 : FinPt) ⟶ 1) = indHom S := by
      refine Pointed.Hom.ext (funext fun o => ?_); cases o with
      | none => rfl
      | some k =>
        change (indHom sel0).toFun (if S k then some 0 else if U k then some 1 else none) =
          if S k then some 0 else none
        cases S k <;> cases U k <;> rfl
    have hc2 : (pairHom S U ≫ indHom sel1 : (2 * 2 : FinPt) ⟶ 1) = indHom U := by
      refine Pointed.Hom.ext (funext fun o => ?_); cases o with
      | none => rfl
      | some k =>
        change (indHom sel1).toFun (if S k then some 0 else if U k then some 1 else none) =
          if U k then some 0 else none
        cases hsk : S k <;> cases huk : U k
        · rfl
        · rfl
        · rfl
        · exact False.elim (hd k hsk huk)
    have hcn : (pairHom S U ≫ indHom selAll : (2 * 2 : FinPt) ⟶ 1) =
        indHom (fun k => S k || U k) := by
      refine Pointed.Hom.ext (funext fun o => ?_); cases o with
      | none => rfl
      | some k =>
        change (indHom selAll).toFun (if S k then some 0 else if U k then some 1 else none) =
          if (S k || U k) then some 0 else none
        cases S k <;> cases U k <;> rfl
    have e1 := congrArg isUnit1 (hobs_nat (k := obj2) (l := obj1) Z (pairHom S U) (indHom sel0))
    have e2 := congrArg isUnit1 (hobs_nat (k := obj2) (l := obj1) Z (pairHom S U) (indHom sel1))
    have en := congrArg isUnit1 (hobs_nat (k := obj2) (l := obj1) Z (pairHom S U) (indHom selAll))
    rw [show (pairHom S U ≫ indHom sel0 : (2 * 2 : FinPt) ⟶ obj1.obj) = indHom S from hc1] at e1
    rw [show (pairHom S U ≫ indHom sel1 : (2 * 2 : FinPt) ⟶ obj1.obj) = indHom U from hc2] at e2
    rw [show (pairHom S U ≫ indHom selAll : (2 * 2 : FinPt) ⟶ obj1.obj) =
      indHom (fun k => S k || U k) from hcn] at en
    change φ S = _ at e1; change φ U = _ at e2; change φ (fun k => S k || U k) = _ at en
    rw [hS] at e1; rw [hU] at e2
    have htri : ∀ w : XCarrier 2,
        isUnit1 (xAct (indHom sel0).toFun w) = true →
        isUnit1 (xAct (indHom sel1).toFun w) = false →
        isUnit1 (xAct (indHom selAll).toFun w) = true := by
      intro w h0 h1
      rcases w with _ | i | _ | _
      · cases h0
      · rcases fin2_or i with rfl | rfl
        · rfl
        · cases h0
      · cases h1
      · cases h0
    exact en.trans (htri _ e1.symm e2.symm)
  -- Two disjoint unions convert row 0 into the full `2 × 2` square: `true = false`
  let R0 : Fin (2 * 2) → Bool :=
    fun k => sel0 (finProdFinEquiv.symm k).1 && selAll (finProdFinEquiv.symm k).2
  let P10 : Fin (2 * 2) → Bool :=
    fun k => sel1 (finProdFinEquiv.symm k).1 && sel0 (finProdFinEquiv.symm k).2
  let P11 : Fin (2 * 2) → Bool :=
    fun k => sel1 (finProdFinEquiv.symm k).1 && sel1 (finProdFinEquiv.symm k).2
  let Full : Fin (2 * 2) → Bool :=
    fun k => selAll (finProdFinEquiv.symm k).1 && selAll (finProdFinEquiv.symm k).2
  have hR0 : φ R0 = true := hrect sel0 selAll
  have hP10 : φ P10 = false := hrect sel1 sel0
  have hP11 : φ P11 = false := hrect sel1 sel1
  have hFull : φ Full = false := hrect selAll selAll
  have hd1 : ∀ k, R0 k = true → P10 k = true → False := by
    intro k h1 h2
    rcases fin2_or (finProdFinEquiv.symm k).1 with ha | ha
    · simp [P10, ha, sel1] at h2
    · simp [R0, ha, sel0] at h1
  have hd2 : ∀ k, (R0 k || P10 k) = true → P11 k = true → False := by
    intro k h1 h2
    rcases fin2_or (finProdFinEquiv.symm k).1 with ha | ha <;>
      rcases fin2_or (finProdFinEquiv.symm k).2 with hb | hb
    · simp [P11, ha, hb, sel1] at h2
    · simp [P11, ha, hb, sel1] at h2
    · simp [P11, ha, hb, sel1] at h2
    · simp [R0, P10, ha, hb, sel0, sel1, selAll] at h1
  have hU2 : φ (fun k => (R0 k || P10 k) || P11 k) = true :=
    hdisj _ P11 hd2 (hdisj R0 P10 hd1 hR0 hP10) hP11
  have hcover : (fun k => (R0 k || P10 k) || P11 k) = Full := by
    funext k
    rcases fin2_or (finProdFinEquiv.symm k).1 with ha | ha <;>
      rcases fin2_or (finProdFinEquiv.symm k).2 with hb | hb <;>
      simp [R0, P10, P11, Full, ha, hb, sel0, sel1, selAll]
  rw [hcover, hFull] at hU2
  exact Bool.false_ne_true hU2

end Mo452394Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452394.main) :=
  Mo452394Disproof.not_main
