import OMAStatements.S_mo_82810

noncomputable section

open OMA.S_mo_82810

namespace OMA.Mo82810

private inductive Word
  | a
  | b
  | fork (u v : Word)
  deriving DecidableEq

-- These are the binary words reduced by the two leaf idempotency relations.
private def Word.normal : Word → Prop
  | .a | .b => True
  | .fork u v => u.normal ∧ v.normal ∧ (u, v) ≠ (.a, .a) ∧ (u, v) ≠ (.b, .b)

private def Word.weight : Word → ℕ
  | .a | .b => 1
  | .fork u v => u.weight + v.weight + 1

private abbrev Tree := {w : Word // w.normal}
private def a : Tree := ⟨.a, trivial⟩
private def b : Tree := ⟨.b, trivial⟩

private instance : Mul Tree where
  mul u v :=
    if h : (u.val, v.val) = (.a, .a) then a
    else if k : (u.val, v.val) = (.b, .b) then b
    else ⟨.fork u.val v.val, u.property, v.property, h, k⟩

private theorem mul_tree (u v : Tree)
    (h : (u.val, v.val) ≠ (.a, .a)) (k : (u.val, v.val) ≠ (.b, .b)) :
    u * v = ⟨.fork u.val v.val, u.property, v.property, h, k⟩ := by
  change dite _ _ _ = _
  rw [dif_neg h, dif_neg k]

private abbrev A := MonoidAlgebra (ZMod 2) Tree
private def e (t : Tree) : A := MonoidAlgebra.single t 1

private theorem e_mul (u v : Tree) : e u * e v = e (u * v) := by
  simp [e, MonoidAlgebra.single_mul_single]

private theorem two (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

private theorem induction_A {P : A → Prop} (x : A) (hz : P 0)
    (hs : ∀ t y, P y → P (e t + y)) : P x := by
  change P (MonoidAlgebra.ofCoeff x.coeff)
  induction x.coeff using Finsupp.induction with
  | zero => exact hz
  | single_add t c y _ hc ih =>
    rcases two c with h | rfl
    · exact (hc h).elim
    · exact hs t (MonoidAlgebra.ofCoeff y) ih

private theorem trees_induction {P : Tree → Prop} (t : Tree)
    (ha : P a) (hb : P b) (hm : ∀ u v : Tree, P u → P v → P (u * v)) : P t := by
  obtain ⟨w, hw⟩ := t
  induction w with
  | a => exact ha
  | b => exact hb
  | fork u v ihu ihv =>
    obtain ⟨hu, hv, ha', hb'⟩ := hw
    rw [← mul_tree ⟨u, hu⟩ ⟨v, hv⟩ ha' hb']
    exact hm _ _ (ihu hu) (ihv hv)

private theorem fg : ∃ s : Finset A,
    NonUnitalSubring.closure (s : Set A) = ⊤ := by
  classical
  refine ⟨{e a, e b}, top_unique ?_⟩
  let S := NonUnitalSubring.closure (↑({e a, e b} : Finset A) : Set A)
  have he (t : Tree) : e t ∈ S := by
    induction t using trees_induction with
    | ha => exact NonUnitalSubring.subset_closure (by simp)
    | hb => exact NonUnitalSubring.subset_closure (by simp)
    | hm u v hu hv => rw [← e_mul]; exact S.mul_mem hu hv
  intro x _
  clear * - S he
  change x ∈ S
  induction x using induction_A with
  | hz => exact S.zero_mem
  | hs t y ih => exact S.add_mem (he t) ih

private theorem perfect :
    AddSubgroup.closure (Set.range fun ab : A × A => ab.1 * ab.2) = ⊤ := by
  let S := AddSubgroup.closure (Set.range fun ab : A × A => ab.1 * ab.2)
  have prod_mem (x y : A) : x * y ∈ S := AddSubgroup.subset_closure ⟨(x, y), rfl⟩
  have he (t : Tree) : e t ∈ S := by
    induction t using trees_induction with
    | ha => have h := prod_mem (e a) (e a); rwa [e_mul] at h
    | hb => have h := prod_mem (e b) (e b); rwa [e_mul] at h
    | hm u v _ _ => rw [← e_mul]; exact prod_mem _ _
  apply top_unique
  intro x _
  clear * - S he
  change x ∈ S
  induction x using induction_A with
  | hz => exact S.zero_mem
  | hs t y ih => exact S.add_mem (he t) ih

private def fromBit {B : Type} [AddCommGroup B] (h₂ : ∀ v : B, v + v = 0) (v : B) :
    ZMod 2 →+ B where
  toFun c := if c = 0 then 0 else v
  map_zero' := if_pos rfl
  map_add' c d := by
    rcases two c with rfl | rfl <;> rcases two d with rfl | rfl
    all_goals simp [show (1 : ZMod 2) + 1 = 0 by decide, h₂]

private def extend {B : Type} [AddCommGroup B] (h₂ : ∀ v : B, v + v = 0)
    (f : Tree → B) : A →+ B :=
  (Finsupp.liftAddHom fun t => fromBit h₂ (f t)).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private theorem extend_e {B : Type} [AddCommGroup B] (h₂ : ∀ v : B, v + v = 0)
    (f : Tree → B) (t : Tree) : extend h₂ f (e t) = f t := by
  change (Finsupp.liftAddHom (fun u => fromBit h₂ (f u))) (MonoidAlgebra.single t 1).coeff = _
  simp [MonoidAlgebra.coeff_single, fromBit]

private theorem extend_mul {B : Type} [AddCommGroup B] (h₂ : ∀ v : B, v + v = 0)
    (f : Tree → B) (m : B → B → B)
    (ml : ∀ r s t, m (r + s) t = m r t + m s t)
    (mr : ∀ r s t, m r (s + t) = m r s + m r t)
    (hf : ∀ u v : Tree, f (u * v) = m (f u) (f v))
    (x y : A) : extend h₂ f (x * y) = m (extend h₂ f x) (extend h₂ f y) := by
  have zl (t : B) : m 0 t = 0 := by
    have h : m 0 t + 0 = m 0 t + m 0 t := by simpa using ml 0 0 t
    exact (add_left_cancel h).symm
  have zr (t : B) : m t 0 = 0 := by
    have h : m t 0 + 0 = m t 0 + m t 0 := by simpa using mr t 0 0
    exact (add_left_cancel h).symm
  revert y
  apply induction_A x
  · intro y
    simp [zl]
  · intro u x ih y
    rw [add_mul, map_add, map_add, ml, ih]
    congr 1
    clear ih x
    apply induction_A y
    · simp [zr]
    · intro v y ih
      rw [mul_add, map_add, map_add, mr, ih, e_mul, extend_e, extend_e, extend_e, hf]

private theorem proper_of_zero {B : Type} [AddCommGroup B] (f : A →+ B)
    (m : B → B → B) (ml : ∀ y, m 0 y = 0) (mr : ∀ y, m y 0 = 0)
    (hm : ∀ x y, f (x * y) = m (f x) (f y))
    (x t : A) (hx : f x = 0) (ht : f t ≠ 0) :
    ∃ I : TwoSidedIdeal A, x ∈ I ∧ I ≠ ⊤ := by
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk' {y | f y = 0}
    (map_zero f)
    (fun {y z} hy hz => by
      change f y = 0 at hy
      change f z = 0 at hz
      change f (y + z) = 0
      rw [map_add, hy, hz, zero_add])
    (fun {y} hy => by
      change f y = 0 at hy
      change f (-y) = 0
      rw [map_neg, hy, neg_zero])
    (fun {y z} hz => by
      change f z = 0 at hz
      change f (y * z) = 0
      rw [hm, hz, mr])
    (fun {y z} hy => by
      change f y = 0 at hy
      change f (y * z) = 0
      rw [hm, hy, ml])
  have hmem (y : A) : y ∈ I ↔ f y = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  refine ⟨I, (hmem x).mpr hx, ?_⟩
  intro hI
  have htI : t ∈ I := hI ▸ TwoSidedIdeal.mem_top A
  exact ht ((hmem t).mp htI)

private def Word.eval {B : Type} (m : B → B → B) (r s : B) : Word → B
  | .a => r
  | .b => s
  | .fork u v => m (u.eval m r s) (v.eval m r s)

private theorem eval_mul {B : Type} (m : B → B → B) (r s : B)
    (hr : m r r = r) (hs : m s s = s) (u v : Tree) :
    (u * v).val.eval m r s = m (u.val.eval m r s) (v.val.eval m r s) := by
  by_cases h : (u.val, v.val) = (.a, .a)
  · have hu := congrArg Prod.fst h
    have hv := congrArg Prod.snd h
    change u.val = Word.a at hu
    change v.val = Word.a at hv
    change (if h' : (u.val, v.val) = _ then a else _).val.eval m r s = _
    rw [dif_pos h, hu, hv]
    exact hr.symm
  by_cases k : (u.val, v.val) = (.b, .b)
  · have hu := congrArg Prod.fst k
    have hv := congrArg Prod.snd k
    change u.val = Word.b at hu
    change v.val = Word.b at hv
    change (if h' : (u.val, v.val) = _ then a else _).val.eval m r s = _
    rw [dif_neg h, dif_pos k, hu, hv]
    exact hs.symm
  rw [mul_tree u v h k]
  rfl

private theorem add_self_A (x : A) : x + x = 0 := by
  apply MonoidAlgebra.ext
  ext t
  change x.coeff t + x.coeff t = 0
  exact CharTwo.add_self_eq_zero _

private theorem coeff_e (u v : Tree) :
    (e u).coeff v = if u = v then 1 else 0 := by
  classical
  rw [e, MonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem e_ne_zero (t : Tree) : e t ≠ 0 := by
  intro h
  have hc := congrArg (fun x : A => x.coeff t) h
  simp [coeff_e] at hc

private theorem extend_congr {B : Type} [AddCommGroup B] (h₂ : ∀ v : B, v + v = 0)
    (f g : Tree → B) (x : A) (h : ∀ t ∈ x.coeff.support, f t = g t) :
    extend h₂ f x = extend h₂ g x := by
  change (Finsupp.liftAddHom (fun t => fromBit h₂ (f t))) x.coeff =
    (Finsupp.liftAddHom (fun t => fromBit h₂ (g t))) x.coeff
  revert h
  induction x.coeff using Finsupp.induction with
  | zero => intro _; simp
  | single_add t c y ht hc ih =>
    intro h
    rw [map_add, map_add, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
    have ht' : t ∈ (Finsupp.single t c + y).support := by
      have hy : y t = 0 := by simpa [Finsupp.mem_support_iff] using ht
      simpa [Finsupp.mem_support_iff, hy] using hc
    rw [h t ht', ih]
    intro u hu
    have hne : t ≠ u := fun he => ht (he ▸ hu)
    apply h
    simpa [Finsupp.mem_support_iff, Finsupp.single_apply, hne] using hu

-- Modify the product by replacing the chosen basis vector with the other terms of x.
private def replace (x : A) (t : Tree) : A →+ A :=
  AddMonoidHom.id A +
    (fromBit add_self_A x).comp ((Finsupp.applyAddHom t).comp
      MonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

private theorem replace_at (x y : A) (t : Tree) :
    replace x t y = y + if y.coeff t = 0 then 0 else x := rfl

private theorem replace_e (x : A) {t u : Tree} (h : u ≠ t) :
    replace x t (e u) = e u := by
  simp [replace_at, coeff_e, h]

-- Proper subtrees have smaller weight, so evaluation cannot use the replacement there.
private theorem eval_unchanged (x : A) (t : Tree) (w : Word) (hw : w.normal)
    (hle : w.weight ≤ t.val.weight) (hne : w ≠ t.val) :
    w.eval (fun y z => replace x t (y * z)) (e a) (e b) = e ⟨w, hw⟩ := by
  induction w with
  | a => rfl
  | b => rfl
  | fork u v ihu ihv =>
    obtain ⟨hu, hv, h₁, h₂⟩ := hw
    have hwu : u.weight < t.val.weight := by
      simp only [Word.weight] at hle
      omega
    have hwv : v.weight < t.val.weight := by
      simp only [Word.weight] at hle
      omega
    simp only [Word.eval]
    rw [ihu hu hwu.le (fun h => (h ▸ hwu).false),
      ihv hv hwv.le (fun h => (h ▸ hwv).false), e_mul, mul_tree _ _ h₁ h₂]
    exact replace_e x (fun h => hne (congrArg Subtype.val h))

private theorem high (x : A) (t : Tree) (ht : t ∈ x.coeff.support)
    (hmax : ∀ u ∈ x.coeff.support, u.val.weight ≤ t.val.weight)
    (hta : t ≠ a) (htb : t ≠ b) :
    ∃ I : TwoSidedIdeal A, x ∈ I ∧ I ≠ ⊤ := by
  let m (y z : A) := replace x t (y * z)
  let g (u : Tree) := u.val.eval m (e a) (e b)
  let f := extend add_self_A g
  classical
  have ha : m (e a) (e a) = e a := by
    change replace x t (e a * e a) = e a
    rw [e_mul]
    exact replace_e x hta.symm
  have hb : m (e b) (e b) = e b := by
    change replace x t (e b * e b) = e b
    rw [e_mul]
    exact replace_e x htb.symm
  have hm : ∀ y z, f (y * z) = m (f y) (f z) :=
    extend_mul add_self_A g m
      (fun y z w => by simp [m, add_mul, map_add])
      (fun y z w => by simp [m, mul_add, map_add])
      (eval_mul m (e a) (e b) ha hb)
  have hgt : g t = replace x t (e t) := by
    obtain ⟨w, hw⟩ := t
    cases w with
    | a => exact (hta rfl).elim
    | b => exact (htb rfl).elim
    | fork u v =>
      obtain ⟨hu, hv, h₁, h₂⟩ := hw
      have hwu : u.weight < (Word.fork u v).weight := by simp [Word.weight]
      have hwv : v.weight < (Word.fork u v).weight := by simp [Word.weight]
      change m (u.eval m (e a) (e b)) (v.eval m (e a) (e b)) = _
      rw [eval_unchanged x _ u hu hwu.le (fun h => (ne_of_lt hwu) (congrArg Word.weight h)),
        eval_unchanged x _ v hv hwv.le (fun h => (ne_of_lt hwv) (congrArg Word.weight h))]
      change replace x _ (e ⟨u, hu⟩ * e ⟨v, hv⟩) = _
      rw [e_mul, mul_tree _ _ h₁ h₂]
  have heq (u : Tree) (hu : u ∈ x.coeff.support) : g u = replace x t (e u) := by
    by_cases h : u = t
    · simpa [h] using hgt
    · rw [replace_e x h]
      exact eval_unchanged x t u.val u.property (hmax u hu)
        (fun hv => h (Subtype.ext hv))
  have hreplace (y : A) : extend add_self_A (fun u => replace x t (e u)) y = replace x t y := by
    induction y using induction_A with
    | hz => simp
    | hs u y ih => rw [map_add, map_add, extend_e, ih]
  have hfx : f x = 0 := by
    rw [show f x = _ from extend_congr add_self_A g _ x heq, hreplace, replace_at,
      if_neg (Finsupp.mem_support_iff.mp ht)]
    exact add_self_A x
  have hfa : f (e a) ≠ 0 := by
    change extend add_self_A g (e a) ≠ 0
    rw [extend_e]
    exact e_ne_zero a
  exact proper_of_zero f m (by intro y; simp [m]) (by intro y; simp [m])
    hm x (e a) hfx hfa

private theorem a_ne_b : a ≠ b := by
  intro h
  cases congrArg Subtype.val h

-- An element supported on the two leaves vanishes under a nonzero evaluation in ZMod 2.
private theorem low (x : A) (h : ∀ u ∈ x.coeff.support, u = a ∨ u = b) :
    ∃ I : TwoSidedIdeal A, x ∈ I ∧ I ≠ ⊤ := by
  classical
  have hz (t : Tree) (ha : t ≠ a) (hb : t ≠ b) : x.coeff t = 0 := by
    by_contra hn
    exact (h t (Finsupp.mem_support_iff.mpr hn)).elim ha hb
  have hcoeff (u t : Tree) (c : ZMod 2) :
      (fromBit add_self_A (e u) c).coeff t = if u = t then c else 0 := by
    rcases two c with rfl | rfl <;> simp [fromBit, coeff_e]
  have hform : x = fromBit add_self_A (e a) (x.coeff a) +
      fromBit add_self_A (e b) (x.coeff b) := by
    apply MonoidAlgebra.ext
    ext t
    change x.coeff t = (fromBit add_self_A (e a) (x.coeff a)).coeff t +
      (fromBit add_self_A (e b) (x.coeff b)).coeff t
    rw [hcoeff, hcoeff]
    by_cases hta : a = t
    · subst t
      simp [a_ne_b.symm]
    by_cases htb : b = t
    · subst t
      simp [a_ne_b]
    simp [hta, htb, hz t (mt Eq.symm hta) (mt Eq.symm htb)]
  have scalar (r s : ZMod 2) (hr : r * r = r) (hs : s * s = s)
      (hx : (if x.coeff a = 0 then 0 else r) + (if x.coeff b = 0 then 0 else s) = 0)
      (hn : r ≠ 0 ∨ s ≠ 0) : ∃ I : TwoSidedIdeal A, x ∈ I ∧ I ≠ ⊤ := by
    let g (u : Tree) := u.val.eval (· * ·) r s
    let f := extend (fun v : ZMod 2 => CharTwo.add_self_eq_zero v) g
    have hm : ∀ y z, f (y * z) = f y * f z :=
      extend_mul _ g (· * ·) add_mul mul_add (eval_mul (· * ·) r s hr hs)
    have hfa : f (e a) = r := extend_e _ g a
    have hfb : f (e b) = s := extend_e _ g b
    have hfx : f x = 0 := by
      conv_lhs => rw [hform]
      rw [map_add]
      simpa [fromBit, apply_ite f, hfa, hfb] using hx
    rcases hn with hn | hn
    · exact proper_of_zero f (· * ·) zero_mul mul_zero hm x (e a) hfx (hfa ▸ hn)
    · exact proper_of_zero f (· * ·) zero_mul mul_zero hm x (e b) hfx (hfb ▸ hn)
  rcases two (x.coeff a) with ha | ha <;> rcases two (x.coeff b) with hb | hb
  · exact scalar 1 0 (by simp) (by simp) (by simp [ha, hb]) (Or.inl one_ne_zero)
  · exact scalar 1 0 (by simp) (by simp) (by simp [ha, hb]) (Or.inl one_ne_zero)
  · exact scalar 0 1 (by simp) (by simp) (by simp [ha, hb]) (Or.inr one_ne_zero)
  · exact scalar 1 1 (by simp) (by simp)
      (by simp [ha, hb, show (1 : ZMod 2) + 1 = 0 by decide]) (Or.inl one_ne_zero)

private theorem not_principal (x : A) : ∃ I : TwoSidedIdeal A, x ∈ I ∧ I ≠ ⊤ := by
  classical
  by_cases h : ∀ u ∈ x.coeff.support, u = a ∨ u = b
  · exact low x h
  · push Not at h
    obtain ⟨u, hu, hua, hub⟩ := h
    obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image x.coeff.support
      (fun v => v.val.weight) ⟨u, hu⟩
    have hgt : 1 < u.val.weight := by
      obtain ⟨w, hw⟩ := u
      cases w with
      | a => exact (hua rfl).elim
      | b => exact (hub rfl).elim
      | fork v w =>
        have pos (z : Word) : 0 < z.weight := by cases z <;> simp [Word.weight]
        change 1 < v.weight + w.weight + 1
        have hv := pos v
        omega
    have htgt := lt_of_lt_of_le hgt (hmax u hu)
    exact high x t ht hmax (fun h => by subst t; exact (lt_irrefl 1) htgt)
      (fun h => by subst t; exact (lt_irrefl 1) htgt)

end OMA.Mo82810

open OMA.Mo82810 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82810.main) := by
  intro h
  obtain ⟨x, hx⟩ := h.2.2 A fg perfect
  obtain ⟨I, hi, hn⟩ := not_principal x
  exact hn (hx I hi)
