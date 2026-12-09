import OMAStatements.S_mo_495057
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.ZFC.Basic

namespace OMA_mo_495057_Proof

noncomputable section

open Classical FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula OMA.S_mo_495057

abbrev W := ZFSet.{0}

def zfImage (f : W → W) (x : W) : W :=
  @ZFSet.image f (Classical.allZFSetDefinable (fun v => f (v 0))) x

lemma mem_zfImage (f : W → W) (x y : W) :
    y ∈ zfImage f x ↔ ∃ z ∈ x, f z = y :=
  @ZFSet.mem_image f (Classical.allZFSetDefinable (fun v => f (v 0))) x y

def IsPreordW (a : W) : Prop :=
  (∀ x ∈ a, ∀ y ∈ x, y ∈ a) ∧
  (∀ x ∈ a, x ∉ x) ∧
  (∀ x ∈ a, ∀ y ∈ a, ∀ z ∈ a, x ∈ y → y ∈ z → x ∈ z) ∧
  (∀ x ∈ a, ∀ y ∈ a, x ∈ y ∨ x = y ∨ y ∈ x)

lemma not_mem_self_W (x : W) : x ∉ x :=
  ZFSet.mem_wf.induction (C := fun y => y ∉ y) x fun y ih hy => ih y hy hy

lemma not_mem_cycle_W {x y : W} (h1 : x ∈ y) (h2 : y ∈ x) : False := by
  have hne : ({x, y} : W) ≠ ∅ := by
    intro h
    have hx : x ∈ ({x, y} : W) := ZFSet.mem_pair.2 (Or.inl rfl)
    rw [h] at hx
    exact ZFSet.notMem_empty x hx
  obtain ⟨m, hm, hdisj⟩ := ZFSet.regularity ({x, y} : W) hne
  rcases ZFSet.mem_pair.1 hm with hm1 | hm2
  · rw [hm1] at hdisj
    have hy : y ∈ ({x, y} : W) ∩ x :=
      ZFSet.mem_inter.2 ⟨ZFSet.mem_pair.2 (Or.inr rfl), h2⟩
    rw [hdisj] at hy
    exact ZFSet.notMem_empty y hy
  · rw [hm2] at hdisj
    have hx : x ∈ ({x, y} : W) ∩ y :=
      ZFSet.mem_inter.2 ⟨ZFSet.mem_pair.2 (Or.inl rfl), h1⟩
    rw [hdisj] at hx
    exact ZFSet.notMem_empty x hx

lemma isPreordW_mem {a b : W} (ha : IsPreordW a) (hb : b ∈ a) : IsPreordW b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hxb y hyx
    have hxa : x ∈ a := ha.1 b hb x hxb
    have hya : y ∈ a := ha.1 x hxa y hyx
    exact ha.2.2.1 y hya x hxa b hb hyx hxb
  · intro x hxb
    exact ha.2.1 x (ha.1 b hb x hxb)
  · intro x hx y hy z hz
    exact ha.2.2.1 x (ha.1 b hb x hx) y (ha.1 b hb y hy) z (ha.1 b hb z hz)
  · intro x hx y hy
    exact ha.2.2.2 x (ha.1 b hb x hx) y (ha.1 b hb y hy)

lemma isPreordW_empty : IsPreordW ∅ :=
  ⟨fun x hx => (ZFSet.notMem_empty x hx).elim,
   fun x hx => (ZFSet.notMem_empty x hx).elim,
   fun x hx => (ZFSet.notMem_empty x hx).elim,
   fun x hx => (ZFSet.notMem_empty x hx).elim⟩

lemma isPreordW_succ {a : W} (ha : IsPreordW a) : IsPreordW (insert a a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    rcases ZFSet.mem_insert_iff.1 hx with rfl | hxa
    · exact ZFSet.mem_insert_iff.2 (Or.inr hy)
    · exact ZFSet.mem_insert_iff.2 (Or.inr (ha.1 x hxa y hy))
  · intro x _
    exact not_mem_self_W x
  · intro x hx y hy z hz hxy hyz
    rcases ZFSet.mem_insert_iff.1 hz with hza | hza
    · rw [hza] at hyz ⊢
      exact ha.1 y hyz x hxy
    · have hya : y ∈ a := ha.1 z hza y hyz
      have hxa : x ∈ a := ha.1 y hya x hxy
      exact ha.2.2.1 x hxa y hya z hza hxy hyz
  · intro x hx y hy
    rcases ZFSet.mem_insert_iff.1 hx with rfl | hxa
    · rcases ZFSet.mem_insert_iff.1 hy with rfl | hya
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hya)
    · rcases ZFSet.mem_insert_iff.1 hy with rfl | hya
      · exact Or.inl hxa
      · exact ha.2.2.2 x hxa y hya

lemma empty_mem_of_nonempty_preordW {a : W} (ha : IsPreordW a) (hne : ∃ z : W, z ∈ a) :
    (∅ : W) ∈ a := by
  have hne' : a ≠ ∅ := by
    rintro rfl
    obtain ⟨z, hz⟩ := hne
    exact ZFSet.notMem_empty z hz
  obtain ⟨m, hma, hdisj⟩ := ZFSet.regularity a hne'
  have hm0 : m = ∅ := by
    apply ZFSet.ext
    intro u
    constructor
    · intro hum
      have hua : u ∈ a := ha.1 m hma u hum
      have hi : u ∈ a ∩ m := ZFSet.mem_inter.2 ⟨hua, hum⟩
      rw [hdisj] at hi
      exact (ZFSet.notMem_empty u hi).elim
    · intro hu
      exact (ZFSet.notMem_empty u hu).elim
  rwa [← hm0]

lemma singleton_not_preordW {a : W} (ha : IsPreordW a) (hne : ∃ z : W, z ∈ a) :
    ¬ IsPreordW ({a} : W) := by
  intro hs
  have h0a : (∅ : W) ∈ a := empty_mem_of_nonempty_preordW ha hne
  have ha1 : a ∈ ({a} : W) := ZFSet.mem_singleton.2 rfl
  have h01 : (∅ : W) ∈ ({a} : W) := hs.1 a ha1 ∅ h0a
  have ha0 : a = ∅ := (ZFSet.mem_singleton.1 h01).symm
  rw [ha0] at h0a
  exact ZFSet.notMem_empty ∅ h0a

def ofNatW : ℕ → W
  | 0 => ∅
  | n + 1 => insert (ofNatW n) (ofNatW n)

lemma isPreordW_ofNat (n : ℕ) : IsPreordW (ofNatW n) := by
  induction n with
  | zero => exact isPreordW_empty
  | succ n ih => exact isPreordW_succ ih

lemma ofNatW_mem_of_lt {m n : ℕ} (h : m < n) : ofNatW m ∈ ofNatW n := by
  induction h with
  | refl => exact ZFSet.mem_insert_iff.2 (Or.inl rfl)
  | @step k _ ih => exact ZFSet.mem_insert_iff.2 (Or.inr ih)

lemma ofNatW_mem_omega (n : ℕ) : ofNatW n ∈ ZFSet.omega.{0} := by
  induction n with
  | zero => exact ZFSet.omega_zero
  | succ n ih => exact ZFSet.omega_succ ih

lemma succ_inj_W {x y : W} (h : insert x x = insert y y) : x = y := by
  have hx : x ∈ insert y y := by
    rw [← h]
    exact ZFSet.mem_insert_iff.2 (Or.inl rfl)
  have hy : y ∈ insert x x := by
    rw [h]
    exact ZFSet.mem_insert_iff.2 (Or.inl rfl)
  rcases ZFSet.mem_insert_iff.1 hx with hxy | hxy
  · exact hxy
  · rcases ZFSet.mem_insert_iff.1 hy with hyx | hyx
    · exact hyx.symm
    · exact (not_mem_cycle_W hxy hyx).elim

/-- Internal upshifting map on `ZFSet.{0}`: for nonempty ordinal `a ∈ b`, fixes every `u ∈ a`,
sends `a` to `b`, and sends every other `u` to `{upshiftW a b z | z ∈ u} ∪ {{a}}`. -/
def upshiftW (a b : W) : W → W :=
  ZFSet.mem_wf.fix fun u ih =>
    if u ∈ a then u
    else if u = a then b
    else
      insert ({a} : W)
        (zfImage (fun z => if hz : z ∈ u then ih z hz else ∅) u)

lemma upshiftW_eq (a b u : W) :
    upshiftW a b u =
      if u ∈ a then u
      else if u = a then b
      else insert ({a} : W) (zfImage (upshiftW a b) u) := by
  rw [upshiftW, WellFounded.fix_eq]
  by_cases h1 : u ∈ a
  · simp [h1]
  · by_cases h2 : u = a
    · simp [h2]
    · simp only [h1, h2, ↓reduceIte]
      congr 1
      apply ZFSet.ext
      intro w
      simp only [mem_zfImage]
      constructor
      · rintro ⟨z, hzu, rfl⟩
        exact ⟨z, hzu, by simp [hzu]⟩
      · rintro ⟨z, hzu, rfl⟩
        exact ⟨z, hzu, by simp [hzu]⟩

lemma upshiftW_of_mem {a b u : W} (h : u ∈ a) : upshiftW a b u = u := by
  rw [upshiftW_eq, if_pos h]

lemma upshiftW_self (a b : W) : upshiftW a b a = b := by
  rw [upshiftW_eq, if_neg (not_mem_self_W a), if_pos rfl]

lemma upshiftW_other {a b u : W} (h1 : u ∉ a) (h2 : u ≠ a) :
    upshiftW a b u = insert ({a} : W) (zfImage (upshiftW a b) u) := by
  rw [upshiftW_eq, if_neg h1, if_neg h2]

lemma upshiftW_not_preord {a b u : W} (ha : IsPreordW a) (hne : ∃ z, z ∈ a)
    (h1 : u ∉ a) (h2 : u ≠ a) : ¬ IsPreordW (upshiftW a b u) := by
  intro hp
  have hm : ({a} : W) ∈ upshiftW a b u := by
    rw [upshiftW_other h1 h2]
    exact ZFSet.mem_insert_iff.2 (Or.inl rfl)
  exact singleton_not_preordW ha hne (isPreordW_mem hp hm)

lemma upshiftW_ne_tag {a b : W} (ha : IsPreordW a) (hne : ∃ z, z ∈ a)
    (hb : IsPreordW b) (u : W) : upshiftW a b u ≠ ({a} : W) := by
  by_cases h1 : u ∈ a
  · rw [upshiftW_of_mem h1]
    intro he
    exact singleton_not_preordW ha hne (he ▸ isPreordW_mem ha h1)
  · by_cases h2 : u = a
    · rw [h2, upshiftW_self]
      intro he
      exact singleton_not_preordW ha hne (he ▸ hb)
    · intro he
      have hm : ({a} : W) ∈ upshiftW a b u := by
        rw [upshiftW_other h1 h2]
        exact ZFSet.mem_insert_iff.2 (Or.inl rfl)
      rw [he] at hm
      exact not_mem_self_W ({a} : W) hm

lemma upshiftW_injective {a b : W} (ha : IsPreordW a) (hne : ∃ z, z ∈ a)
    (hb : IsPreordW b) (hab : a ∈ b) : Function.Injective (upshiftW a b) := by
  intro u
  refine ZFSet.mem_wf.induction (C := fun x => ∀ y : W, upshiftW a b x = upshiftW a b y → x = y) u
    fun x ih y hxy => ?_
  by_cases hx1 : x ∈ a
  · rw [upshiftW_of_mem hx1] at hxy
    by_cases hy1 : y ∈ a
    · rwa [upshiftW_of_mem hy1] at hxy
    · by_cases hy2 : y = a
      · rw [hy2, upshiftW_self] at hxy
        subst hxy
        exact (not_mem_cycle_W hx1 hab).elim
      · exact (upshiftW_not_preord ha hne hy1 hy2 (hxy ▸ isPreordW_mem ha hx1)).elim
  · by_cases hx2 : x = a
    · rw [hx2, upshiftW_self] at hxy
      by_cases hy1 : y ∈ a
      · rw [upshiftW_of_mem hy1] at hxy
        subst hxy
        exact (not_mem_cycle_W hab hy1).elim
      · by_cases hy2 : y = a
        · exact hx2.trans hy2.symm
        · exact (upshiftW_not_preord ha hne hy1 hy2 (hxy ▸ hb)).elim
    · by_cases hy1 : y ∈ a
      · rw [upshiftW_of_mem hy1] at hxy
        exact (upshiftW_not_preord ha hne hx1 hx2 (hxy.symm ▸ isPreordW_mem ha hy1)).elim
      · by_cases hy2 : y = a
        · rw [hy2, upshiftW_self] at hxy
          exact (upshiftW_not_preord ha hne hx1 hx2 (hxy.symm ▸ hb)).elim
        · apply ZFSet.ext
          intro z
          constructor
          · intro hzx
            have hz : upshiftW a b z ∈ upshiftW a b y := by
              rw [← hxy, upshiftW_other hx1 hx2]
              exact ZFSet.mem_insert_iff.2 (Or.inr ((mem_zfImage _ _ _).2 ⟨z, hzx, rfl⟩))
            rw [upshiftW_other hy1 hy2] at hz
            rcases ZFSet.mem_insert_iff.1 hz with ht | him
            · exact (upshiftW_ne_tag ha hne hb z ht).elim
            · obtain ⟨w, hwy, hwz⟩ := (mem_zfImage _ _ _).1 him
              exact (ih z hzx w hwz.symm) ▸ hwy
          · intro hzy
            have hz : upshiftW a b z ∈ upshiftW a b x := by
              rw [hxy, upshiftW_other hy1 hy2]
              exact ZFSet.mem_insert_iff.2 (Or.inr ((mem_zfImage _ _ _).2 ⟨z, hzy, rfl⟩))
            rw [upshiftW_other hx1 hx2] at hz
            rcases ZFSet.mem_insert_iff.1 hz with ht | him
            · exact (upshiftW_ne_tag ha hne hb z ht).elim
            · obtain ⟨w, hwx, hwz⟩ := (mem_zfImage _ _ _).1 him
              exact (ih w hwx z hwz).symm ▸ hwx

lemma upshiftW_mem_iff {a b : W} (ha : IsPreordW a) (hne : ∃ z, z ∈ a)
    (hb : IsPreordW b) (hab : a ∈ b) (u v : W) :
    u ∈ v ↔ upshiftW a b u ∈ upshiftW a b v := by
  by_cases hv1 : v ∈ a
  · rw [upshiftW_of_mem hv1]
    constructor
    · intro huv
      rw [upshiftW_of_mem (ha.1 v hv1 u huv)]
      exact huv
    · intro hgu
      have hgua : upshiftW a b u ∈ a := ha.1 v hv1 _ hgu
      by_cases hu1 : u ∈ a
      · rwa [upshiftW_of_mem hu1] at hgu
      · by_cases hu2 : u = a
        · rw [hu2, upshiftW_self] at hgua
          exact (not_mem_cycle_W hab hgua).elim
        · exact (upshiftW_not_preord ha hne hu1 hu2 (isPreordW_mem ha hgua)).elim
  · by_cases hv2 : v = a
    · rw [hv2, upshiftW_self]
      constructor
      · intro hua
        rw [upshiftW_of_mem hua]
        exact hb.1 a hab u hua
      · intro hgb
        by_cases hu1 : u ∈ a
        · exact hu1
        · by_cases hu2 : u = a
          · rw [hu2, upshiftW_self] at hgb
            exact (not_mem_self_W b hgb).elim
          · exact (upshiftW_not_preord ha hne hu1 hu2 (isPreordW_mem hb hgb)).elim
    · rw [upshiftW_other hv1 hv2]
      constructor
      · intro huv
        exact ZFSet.mem_insert_iff.2 (Or.inr ((mem_zfImage _ _ _).2 ⟨u, huv, rfl⟩))
      · intro hgu
        rcases ZFSet.mem_insert_iff.1 hgu with ht | him
        · exact (upshiftW_ne_tag ha hne hb u ht).elim
        · obtain ⟨w, hwv, hwu⟩ := (mem_zfImage _ _ _).1 him
          exact upshiftW_injective ha hne hb hab hwu ▸ hwv

/-- Cumulative hierarchy `vStageW α = {y | ∃ β ∈ α, y ⊆ vStageW β}` on `ZFSet.{0}`. -/
def vStageW : W → W :=
  ZFSet.mem_wf.fix fun a ih =>
    ZFSet.sUnion (zfImage (fun b => if hb : b ∈ a then ZFSet.powerset (ih b hb) else ∅) a)

lemma mem_vStageW (a y : W) :
    y ∈ vStageW a ↔ ∃ b ∈ a, ∀ u ∈ y, u ∈ vStageW b := by
  have hfix : vStageW a =
      ZFSet.sUnion (zfImage (fun b => if hb : b ∈ a then ZFSet.powerset (vStageW b) else ∅) a) :=
    WellFounded.fix_eq ZFSet.mem_wf (fun x ih => ZFSet.sUnion (zfImage (fun b => if hb : b ∈ x then
      ZFSet.powerset (ih b hb) else ∅) x)) a
  rw [hfix, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨p, hp, hyp⟩
    obtain ⟨b, hba, rfl⟩ := (mem_zfImage _ _ _).1 hp
    rw [dif_pos hba, ZFSet.mem_powerset] at hyp
    exact ⟨b, hba, fun u huy => hyp huy⟩
  · rintro ⟨b, hba, hyb⟩
    refine ⟨ZFSet.powerset (vStageW b), (mem_zfImage _ _ _).2 ⟨b, hba, dif_pos hba⟩, ?_⟩
    exact ZFSet.mem_powerset.2 fun u huy => hyb u huy

/-- Standard `setLang`-structure on `W = ZFSet.{0}`. -/
instance zfSetStructure : setLang.Structure W where
  funMap := fun {_} f _ => Empty.elim f
  RelMap := fun {_} r xs =>
    match r with
    | SetRel.mem => xs 0 ∈ xs 1

lemma realize_bvar_W {α : Type} {k : ℕ} (i : Fin k) (v : α → W) (xs : Fin k → W) :
    (bvar (L := setLang) i).realize (Sum.elim v xs) = xs i := rfl

lemma realize_smem_W {α : Type} {k : ℕ} (i j : Fin k) (v : α → W) (xs : Fin k → W) :
    (smem i j).Realize v xs ↔ xs i ∈ xs j := Iff.rfl

lemma realize_seqF_W {α : Type} {k : ℕ} (i j : Fin k) (v : α → W) (xs : Fin k → W) :
    (seqF i j).Realize v xs ↔ xs i = xs j := Iff.rfl

lemma snoc_wkFin {M : Type*} {k : ℕ} (xs : Fin k → M) (y : M) (i : Fin k) :
    (Fin.snoc xs y : Fin (k + 1) → M) (wkFin i 1) = xs i := by
  simp [wkFin, Fin.snoc, i.2, Fin.castLT]

lemma snoc_at {M : Type*} {n : ℕ} (xs : Fin n → M) (y : M) (j : Fin (n + 1)) (h : j.1 < n) :
    (Fin.snoc xs y : Fin (n + 1) → M) j = xs ⟨j.1, h⟩ := by
  simp [Fin.snoc, h, Fin.castLT]

lemma snoc_top {M : Type*} {n : ℕ} (xs : Fin n → M) (y : M) (j : Fin (n + 1)) (h : j.1 = n) :
    (Fin.snoc xs y : Fin (n + 1) → M) j = y := by
  rw [show j = Fin.last n from Fin.ext h]
  simp [Fin.snoc]

lemma snoc_val {M : Type*} {n : ℕ} (xs : Fin n → M) (y : M) (j : Fin (n + 1)) :
    (Fin.snoc xs y : Fin (n + 1) → M) j = if h : j.1 < n then xs ⟨j.1, h⟩ else y := by
  by_cases h : j.1 < n
  · simp [Fin.snoc, h, Fin.castLT]
  · have hj : j.1 = n := by have := j.2; omega
    rw [show j = Fin.last n from Fin.ext hj]; simp [Fin.snoc]

lemma realize_isSubsetF_W {α : Type} {k : ℕ} (y c : Fin k) (v : α → W) (xs : Fin k → W) :
    (isSubsetF y c).Realize v xs ↔ ∀ u ∈ xs y, u ∈ xs c := by
  simp only [isSubsetF, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_smem_W,
    snoc_val, wkFin, addFin, Nat.add_zero, y.2, c.2, lt_self_iff_false, ↓reduceDIte]

lemma realize_isKuratowskiPairF_W {α : Type} {k : ℕ} (x y p : Fin k)
    (v : α → W) (xs : Fin k → W) :
    (isKuratowskiPairF x y p).Realize v xs ↔ xs p = ZFSet.pair (xs x) (xs y) := by
  have hx2 : x.1 < k + 1 := Nat.lt_succ_of_lt x.2
  have hy2 : y.1 < k + 1 := Nat.lt_succ_of_lt y.2
  have hk1 : k < k + 1 := Nat.lt_succ_self k
  simp only [isKuratowskiPairF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_smem_W, realize_seqF_W, snoc_val, wkFin, addFin,
    Nat.add_zero, x.2, y.2, p.2, hx2, hy2, hk1, lt_self_iff_false, ↓reduceDIte]
  rw [ZFSet.ext_iff]
  refine forall_congr' fun u => ?_
  rw [ZFSet.pair, ZFSet.mem_pair]
  refine iff_congr Iff.rfl (or_congr ?_ ?_)
  · rw [ZFSet.ext_iff]
    exact forall_congr' fun z => iff_congr Iff.rfl ZFSet.mem_singleton.symm
  · rw [ZFSet.ext_iff]
    exact forall_congr' fun z => iff_congr Iff.rfl ZFSet.mem_pair.symm

lemma realize_hasPairF_W {α : Type} {k : ℕ} (x y f : Fin k) (v : α → W) (xs : Fin k → W) :
    (hasPairF x y f).Realize v xs ↔ ZFSet.pair (xs x) (xs y) ∈ xs f := by
  simp only [hasPairF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_smem_W, realize_isKuratowskiPairF_W, snoc_val, wkFin, addFin, Nat.add_zero,
    x.2, y.2, f.2, lt_self_iff_false, ↓reduceDIte]
  exact ⟨fun ⟨_, h1, h2⟩ => h2 ▸ h1, fun h => ⟨_, h, rfl⟩⟩

def IsFuncDomW (f d : W) : Prop :=
  (∀ p ∈ f, ∃ x y : W, p = ZFSet.pair x y) ∧
  (∀ x y₁ y₂ : W, ZFSet.pair x y₁ ∈ f → ZFSet.pair x y₂ ∈ f → y₁ = y₂) ∧
  (∀ x : W, x ∈ d ↔ ∃ y : W, ZFSet.pair x y ∈ f)

lemma isFuncDomW_graph (g : W → W) (d : W) :
    IsFuncDomW (zfImage (fun x => ZFSet.pair x (g x)) d) d := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, _, rfl⟩ := (mem_zfImage _ _ _).1 hp
    exact ⟨x, g x, rfl⟩
  · intro x y₁ y₂ h1 h2
    obtain ⟨_, _, e1⟩ := (mem_zfImage _ _ _).1 h1
    obtain ⟨_, _, e2⟩ := (mem_zfImage _ _ _).1 h2
    obtain ⟨e1a, e1b⟩ := ZFSet.pair_injective e1
    obtain ⟨e2a, e2b⟩ := ZFSet.pair_injective e2
    rw [← e1b, ← e2b, e1a, e2a]
  · intro x
    refine ⟨fun hxd => ⟨g x, (mem_zfImage _ _ _).2 ⟨x, hxd, rfl⟩⟩, ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨_, hud, eu⟩ := (mem_zfImage _ _ _).1 hy
    obtain ⟨rfl, _⟩ := ZFSet.pair_injective eu
    exact hud

lemma realize_isFuncWithDomF_W {α : Type} {k : ℕ} (f d : Fin k) (v : α → W) (xs : Fin k → W) :
    (isFuncWithDomF f d).Realize v xs ↔ IsFuncDomW (xs f) (xs d) := by
  have hf1 : f.1 < k + 1 := by omega
  have hf2 : f.1 < k + 2 := by omega
  have hk1 : k < k + 1 := by omega
  have hk2 : k < k + 2 := by omega
  have hk12 : k + 1 < k + 2 := by omega
  simp only [isFuncWithDomF, IsFuncDomW, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
    realize_smem_W, realize_seqF_W, realize_isKuratowskiPairF_W, realize_hasPairF_W,
    snoc_val, wkFin, addFin, Nat.add_zero, f.2, d.2, hf1, hf2, hk1, hk2, hk12,
    lt_self_iff_false, ↓reduceDIte, Fin.eta, and_assoc]

lemma realize_isPreordinalF_W {α : Type} {k : ℕ} (a : Fin k) (v : α → W) (xs : Fin k → W) :
    (isPreordinalF a).Realize v xs ↔ IsPreordW (xs a) := by
  have ha1 : a.1 < k + 1 := by omega
  have ha2 : a.1 < k + 2 := by omega
  have hk1 : k < k + 1 := by omega
  have hk2 : k < k + 2 := by omega
  have hk12 : k + 1 < k + 2 := by omega
  simp only [isPreordinalF, IsPreordW, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_sup,
    realize_smem_W, realize_seqF_W, snoc_val, wkFin, addFin, Nat.add_zero, a.2, ha1, ha2,
    hk1, hk2, hk12, lt_self_iff_false, ↓reduceDIte, Fin.eta, and_assoc, or_assoc]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun x hx y hy z hz => h3 x y z hx hy hz, fun x hx y hy =>
    h4 x y hx hy⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun x y z hx hy hz => h3 x hx y hy z hz, fun x y hx hy => h4 x
      hx y hy⟩⟩

lemma realize_forallN {L : Language.{0, 0}} {M : Type*} [L.Structure M] :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n),
      M ⊨ forallN φ ↔ ∀ xs : Fin n → M, φ.Realize default xs
  | 0, φ => by
      simp only [forallN, Sentence.Realize, Formula.Realize]
      exact ⟨fun h xs => by rwa [Subsingleton.elim xs default], fun h => h default⟩
  | n + 1, φ => by
      rw [forallN, realize_forallN]
      simp only [BoundedFormula.realize_all]
      exact ⟨fun h xs => by simpa using h (Fin.init xs) (xs (Fin.last n)),
        fun h ys y => h (Fin.snoc ys y)⟩

lemma zfSet_models_stratifiedZF : ∀ σ ∈ stratifiedZFTheory, W ⊨ σ := by
  intro σ hσ
  rcases hσ with (hbase | ⟨k, φ, _, rfl⟩) | ⟨k, φ, _, rfl⟩
  · rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [extensionalityAx, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_smem_W, realize_seqF_W]
      intro x y h
      exact ZFSet.ext fun z => by simpa [Fin.snoc] using h z
    · simp only [emptySetAx, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
        BoundedFormula.realize_all, BoundedFormula.realize_not, realize_smem_W]
      exact ⟨∅, fun z => by simp [Fin.snoc]⟩
    · simp only [pairingAx, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
        realize_smem_W, realize_seqF_W]
      intro x y
      exact ⟨({x, y} : W), fun z => by simp [Fin.snoc]⟩
    · simp only [unionAx, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
        realize_smem_W]
      intro x
      refine ⟨ZFSet.sUnion x, fun z => ?_⟩
      simp [Fin.snoc]
    · simp only [powersetAx, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_imp,
        realize_smem_W]
      intro x
      refine ⟨ZFSet.powerset x, fun z => ?_⟩
      have hp : z ∈ ZFSet.powerset x ↔ ∀ u ∈ z, u ∈ x := ZFSet.mem_powerset
      simpa [Fin.snoc] using hp
    · simp only [dedekindInfinityAx, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
        BoundedFormula.realize_all, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
        BoundedFormula.realize_not, realize_isFuncWithDomF_W, realize_hasPairF_W,
        realize_smem_W, realize_seqF_W]
      let A : W := ZFSet.omega.{0}
      let f : W := zfImage (fun x => ZFSet.pair x (insert x x)) A
      have hpair : ∀ x y : W, ZFSet.pair x y ∈ f ↔ x ∈ A ∧ insert x x = y := by
        intro x y
        rw [mem_zfImage]
        constructor
        · rintro ⟨u, huA, he⟩
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective he
          exact ⟨huA, rfl⟩
        · rintro ⟨hxA, rfl⟩
          exact ⟨x, hxA, rfl⟩
      refine ⟨A, f, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simpa [Fin.snoc] using isFuncDomW_graph (fun x => insert x x) A
      · intro x₁ x₂ y h1 h2
        have h1' : ZFSet.pair x₁ y ∈ f := by simpa [Fin.snoc] using h1
        have h2' : ZFSet.pair x₂ y ∈ f := by simpa [Fin.snoc] using h2
        simpa [Fin.snoc] using succ_inj_W (((hpair x₁ y).1 h1').2.trans ((hpair x₂ y).1 h2').2.symm)
      · intro x y hxy
        have hxy' : ZFSet.pair x y ∈ f := by simpa [Fin.snoc] using hxy
        obtain ⟨hxA, rfl⟩ := (hpair x y).1 hxy'
        simpa [Fin.snoc] using ZFSet.omega_succ hxA
      · refine ⟨∅, by change (∅ : W) ∈ A; exact ZFSet.omega_zero, fun ⟨x, hx⟩ => ?_⟩
        have hx' : ZFSet.pair x ∅ ∈ f := by simpa [Fin.snoc] using hx
        have he : insert x x = ∅ := ((hpair x ∅).1 hx').2
        have hmem : x ∈ (∅ : W) := he ▸ ZFSet.mem_insert_iff.2 (Or.inl rfl)
        exact ZFSet.notMem_empty x hmem
  · rw [separationAx, realize_forallN]
    intro ws
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, instFormula, BoundedFormula.realize_relabel, realize_smem_W]
    intro A
    refine ⟨ZFSet.sep (fun x => φ.Realize (Fin.cons x ws)) A, fun x => ?_⟩
    let xs : Fin (k + 3) → W := Fin.snoc (Fin.snoc (Fin.snoc ws A)
      (ZFSet.sep (fun x => φ.Realize (Fin.cons x ws)) A)) x
    have hx : ∀ p2 : 2 < 3, xs (addFin k 2 3 p2) = x := fun _ => snoc_top _ _ _ rfl
    have hb : ∀ p1 : 1 < 3, xs (addFin k 1 3 p1) =
        ZFSet.sep (fun x => φ.Realize (Fin.cons x ws)) A := fun _ => by
      simp only [xs, addFin, snoc_val, show k + 1 < k + 2 by omega, lt_self_iff_false, ↓reduceDIte]
    have ha : ∀ p0 : 0 < 3, xs (addFin k 0 3 p0) = A := fun _ => by
      simp only [xs, addFin, Nat.add_zero, snoc_val, show k < k + 2 by omega,
        show k < k + 1 by omega, lt_self_iff_false, ↓reduceDIte]
    change xs (addFin k 2 3 _) ∈ xs (addFin k 1 3 _) ↔
      xs (addFin k 2 3 _) ∈ xs (addFin k 0 3 _) ∧ _
    rw [hx, hb, ha, ZFSet.mem_sep]
    refine and_congr_right fun _ => ?_
    rw [Formula.Realize]
    refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) ?_ (funext fun i => Fin.elim0 i))
    funext j
    refine Fin.cases ?_ (fun r => ?_) j
    · exact (hx (by omega)).symm
    · have hr2 : r.1 < k + 2 := by omega
      have hr1 : r.1 < k + 1 := by omega
      change ws r = xs (wkFin r 3)
      simp only [xs, wkFin, snoc_val, hr2, hr1, r.2, ↓reduceDIte, Fin.eta]
  · rw [replacementAx, realize_forallN]
    intro ws
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all, BoundedFormula.realize_ex,
      BoundedFormula.realize_iff, BoundedFormula.realize_inf, instFormula,
        BoundedFormula.realize_relabel,
      realize_smem_W, realize_seqF_W]
    have mk3 : ∀ (ev : Empty → W) (x y₁ y₂ : W) (a b : Fin (k + 3)) (va vb : W),
        (Fin.snoc (Fin.snoc (Fin.snoc ws x) y₁) y₂ : Fin (k + 3) → W) a = va →
        (Fin.snoc (Fin.snoc (Fin.snoc ws x) y₁) y₂ : Fin (k + 3) → W) b = vb →
        φ.Realize (Fin.cons va (Fin.cons vb ws)) →
        BoundedFormula.Realize φ
          (Sum.elim ev (Fin.snoc (Fin.snoc (Fin.snoc ws x) y₁) y₂ ∘ Fin.castAdd 0) ∘
            Fin.cases (Sum.inr a) (Fin.cases (Sum.inr b) (fun r => Sum.inr (wkFin r 3))))
          (Fin.snoc (Fin.snoc (Fin.snoc ws x) y₁) y₂ ∘ Fin.natAdd (k + 1 + 1 + 1)) := by
      intro _ x y₁ y₂ a b va vb ha hb hφ
      rw [Formula.Realize] at hφ
      refine Eq.mp (congrArg₂ (BoundedFormula.Realize φ) ?_ (Subsingleton.elim _ _)) hφ
      funext j
      refine Fin.cases ha.symm (Fin.cases hb.symm fun r => ?_) j
      change ws r = (Fin.snoc (Fin.snoc (Fin.snoc ws x) y₁) y₂ : Fin (k + 3) → W) (wkFin r 3)
      simp only [wkFin, snoc_val, show r.1 < k + 2 by omega, show r.1 < k + 1 by omega,
        r.2, ↓reduceDIte, Fin.eta]
    intro huniq A
    have huniq' : ∀ x y₁ y₂ : W,
        φ.Realize (Fin.cons x (Fin.cons y₁ ws)) →
        φ.Realize (Fin.cons x (Fin.cons y₂ ws)) → y₁ = y₂ := by
      intro x y₁ y₂ h1 h2
      have ex : ∀ p0 : 0 < 3,
          (Fin.snoc (Fin.snoc (Fin.snoc ws x) y₁) y₂ : Fin (k + 3) → W) (addFin k 0 3 p0) = x := by
        intro p0
        simp only [addFin, Nat.add_zero, snoc_val, show k < k + 2 by omega,
          show k < k + 1 by omega, lt_self_iff_false, ↓reduceDIte]
      have ey1 : ∀ p1 : 1 < 3,
          (Fin.snoc (Fin.snoc (Fin.snoc ws x) y₁) y₂ : Fin (k + 3) → W) (addFin k 1 3 p1) = y₁ := by
        intro p1
        simp only [addFin, snoc_val, show k + 1 < k + 2 by omega, lt_self_iff_false, ↓reduceDIte]
      have ey2 : ∀ p2 : 2 < 3,
          (Fin.snoc (Fin.snoc (Fin.snoc ws x) y₁) y₂ : Fin (k + 3) → W) (addFin k 2 3 p2) = y₂ :=
        fun _ => snoc_top _ _ _ rfl
      have hres := huniq x y₁ y₂ (mk3 _ x y₁ y₂ _ _ x y₁ (ex _) (ey1 _) h1)
        (mk3 _ x y₁ y₂ _ _ x y₂ (ex _) (ey2 _) h2)
      simpa only [addFin, snoc_val, show k + 1 < k + 2 by omega, lt_self_iff_false, ↓reduceDIte]
        using hres
    let A' : W := ZFSet.sep (fun x => ∃ y : W, φ.Realize (Fin.cons x (Fin.cons y ws))) A
    let F : W → W := fun x =>
      if h : ∃ y : W, φ.Realize (Fin.cons x (Fin.cons y ws)) then choose h else ∅
    let B : W := zfImage F A'
    refine ⟨B, fun y => ?_⟩
    have hlhs : ∀ (p2 : 2 < 3) (p1 : 1 < 3),
        (Fin.snoc (Fin.snoc (Fin.snoc ws A) B) y : Fin (k + 3) → W) (addFin k 2 3 p2) ∈
        (Fin.snoc (Fin.snoc (Fin.snoc ws A) B) y : Fin (k + 3) → W) (addFin k 1 3 p1) ↔ y ∈ B := by
      intro p2 p1
      simp only [addFin, snoc_val, show k + 1 < k + 2 by omega, lt_self_iff_false, ↓reduceDIte]
    rw [hlhs, mem_zfImage]
    have hrel4 : ∀ (x : W) (ev : Empty → W) (p3 : 3 < 4) (p2 : 2 < 4),
        BoundedFormula.Realize φ
          (Sum.elim ev (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ws A) B) y) x ∘ Fin.castAdd 0) ∘
            Fin.cases (Sum.inr (addFin k 3 4 p3))
              (Fin.cases (Sum.inr (addFin k 2 4 p2)) (fun r => Sum.inr (wkFin r 4))))
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ws A) B) y) x ∘ Fin.natAdd (k + 1 + 1 + 1 + 1)) ↔
        φ.Realize (Fin.cons x (Fin.cons y ws)) := by
      intro x _ p3 p2
      rw [Formula.Realize]
      refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) ?_ (Subsingleton.elim _ _))
      funext j
      refine Fin.cases (snoc_top _ _ _ rfl) (Fin.cases ?_ fun r => ?_) j
      · change (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ws A) B) y) x : Fin (k + 4) → W)
          (addFin k 2 4 p2) = y
        simp only [addFin, snoc_val, show k + 2 < k + 3 by omega, lt_self_iff_false, ↓reduceDIte]
      · change (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ws A) B) y) x : Fin (k + 4) → W)
          (wkFin r 4) = ws r
        simp only [wkFin, snoc_val, show r.1 < k + 3 by omega, show r.1 < k + 2 by omega,
          show r.1 < k + 1 by omega, r.2, ↓reduceDIte, Fin.eta]
    constructor
    · rintro ⟨x, hxA', rfl⟩
      obtain ⟨hxA, hex⟩ := ZFSet.mem_sep.1 hxA'
      refine ⟨x, ?_,
        (hrel4 x _ _ _).2 (by dsimp only [F]; rw [dif_pos hex]; exact choose_spec hex)⟩
      simpa only [addFin, Nat.add_zero, snoc_val, show k < k + 3 by omega, show k < k + 2 by omega,
        show k < k + 1 by omega, lt_self_iff_false, ↓reduceDIte] using hxA
    · rintro ⟨x, hxA, hxy⟩
      simp only [addFin, Nat.add_zero, snoc_val, show k < k + 3 by omega, show k < k + 2 by omega,
        show k < k + 1 by omega, lt_self_iff_false, ↓reduceDIte] at hxA
      have hxy' := (hrel4 x _ _ _).1 hxy
      have hex : ∃ y' : W, φ.Realize (Fin.cons x (Fin.cons y' ws)) := ⟨y, hxy'⟩
      refine ⟨x, ZFSet.mem_sep.2 ⟨hxA, hex⟩, ?_⟩
      dsimp only [F]
      rw [dif_pos hex]
      exact huniq' x (choose hex) y (choose_spec hex) hxy'

lemma zfSet_models_preordinalHierarchy : W ⊨ preordinalHierarchyAx := by
  simp only [preordinalHierarchyAx, isVStageF, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_iff, realize_isPreordinalF_W,
    realize_isFuncWithDomF_W, realize_hasPairF_W, realize_isSubsetF_W, realize_smem_W]
  intro a ha
  have ha' : IsPreordW a := by simpa [Fin.snoc] using ha
  let f : W := zfImage (fun b => ZFSet.pair b (vStageW b)) a
  have hfp : ∀ b c : W, ZFSet.pair b c ∈ f ↔ b ∈ a ∧ vStageW b = c := by
    intro b c
    rw [mem_zfImage]
    constructor
    · rintro ⟨u, hua, he⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective he
      exact ⟨hua, rfl⟩
    · rintro ⟨hba, rfl⟩
      exact ⟨b, hba, rfl⟩
  refine ⟨vStageW a, by simpa [Fin.snoc] using ha', f, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · simpa [Fin.snoc, wkFin, addFin] using isFuncDomW_graph vStageW a
  · intro b hba c hbc y
    have hba' : b ∈ a := by simpa [Fin.snoc, wkFin, addFin] using hba
    have hbc' : ZFSet.pair b c ∈ f := by simpa [Fin.snoc, wkFin, addFin] using hbc
    obtain ⟨_, rfl⟩ := (hfp b c).1 hbc'
    have hgoal : y ∈ vStageW b ↔
        ∃ g : W, g ∈ b ∧ ∃ d : W, ZFSet.pair g d ∈ f ∧ ∀ u ∈ y, u ∈ d := by
      rw [mem_vStageW]
      constructor
      · rintro ⟨g, hgb, hyg⟩
        exact ⟨g, hgb, vStageW g, (hfp g (vStageW g)).2 ⟨ha'.1 b hba' g hgb, rfl⟩, hyg⟩
      · rintro ⟨g, hgb, d, hgd, hyd⟩
        obtain ⟨_, rfl⟩ := (hfp g d).1 hgd
        exact ⟨g, hgb, hyd⟩
    simpa [Fin.snoc, wkFin, addFin] using hgoal
  · intro y
    have hgoal : y ∈ vStageW a ↔
        ∃ b : W, b ∈ a ∧ ∃ c : W, ZFSet.pair b c ∈ f ∧ ∀ u ∈ y, u ∈ c := by
      rw [mem_vStageW]
      constructor
      · rintro ⟨b, hba, hyb⟩
        exact ⟨b, hba, vStageW b, (hfp b (vStageW b)).2 ⟨hba, rfl⟩, hyb⟩
      · rintro ⟨b, hba, c, hbc, hyc⟩
        obtain ⟨_, rfl⟩ := (hfp b c).1 hbc
        exact ⟨b, hba, hyc⟩
    simpa [Fin.snoc, wkFin, addFin] using hgoal

lemma ramsey_prop :
    ∀ (k : ℕ) (C : (Fin k → ℕ) → Prop),
      ∃ (g : ℕ → ℕ) (P : Prop), StrictMono g ∧
        ∀ t : Fin k → ℕ, StrictMono t → (C (g ∘ t) ↔ P)
  | 0, C =>
      ⟨id, C Fin.elim0, strictMono_id, fun t _ =>
        iff_of_eq (congrArg C (funext fun i => Fin.elim0 i))⟩
  | k + 1, C => by
      let step : (ℕ → ℕ) → (ℕ → ℕ) × Prop := fun f =>
        let C' : (Fin k → ℕ) → Prop := fun s => C (Fin.cons (f 0) (fun i => f (s i + 1)))
        let h := ramsey_prop k C'
        let sub := choose h
        let P := choose (choose_spec h)
        (fun n => f (sub n + 1), P)
      have step_spec : ∀ f : ℕ → ℕ, StrictMono f →
          StrictMono (step f).1 ∧ (∀ n, f 0 < (step f).1 n) ∧
            ∀ s : Fin k → ℕ, StrictMono s →
              (C (Fin.cons (f 0) ((step f).1 ∘ s)) ↔ (step f).2) := by
        intro f hf
        let C' : (Fin k → ℕ) → Prop := fun s => C (Fin.cons (f 0) (fun i => f (s i + 1)))
        have hspec := choose_spec (choose_spec (ramsey_prop k C'))
        refine ⟨fun a b hab => hf (Nat.succ_lt_succ (hspec.1 hab)),
          fun n => hf (Nat.succ_pos _), fun s hs => hspec.2 s hs⟩
      let iter : ℕ → ℕ → ℕ := fun m => Nat.rec id (fun _ prev => (step prev).1) m
      have iter_sm : ∀ m, StrictMono (iter m) := by
        intro m
        induction m with
        | zero => exact strictMono_id
        | succ m ih => exact (step_spec (iter m) ih).1
      have iter_reach : ∀ a b, a < b → ∀ x, ∃ y, iter b x = iter (a + 1) y := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ b from hab)
        induction d with
        | zero => exact fun x => ⟨x, rfl⟩
        | succ d ih =>
            intro x
            obtain ⟨sub, hsub⟩ : ∃ sub : ℕ → ℕ, (step (iter (a + 1 + d))).1 =
                fun n => iter (a + 1 + d) (sub n + 1) := ⟨_, rfl⟩
            change ∃ y, (step (iter (a + 1 + d))).1 x = iter (a + 1) y
            rw [hsub]
            exact ih (by omega) (sub x + 1)
      let aSeq : ℕ → ℕ := fun m => iter m 0
      let pSeq : ℕ → Prop := fun m => (step (iter m)).2
      have aSeq_sm : StrictMono aSeq := by
        refine strictMono_nat_of_lt_succ fun m => ?_
        exact (step_spec (iter m) (iter_sm m)).2.1 0
      have aSeq_tail : ∀ m n, m < n → ∃ y, aSeq n = iter (m + 1) y :=
        fun m n hmn => iter_reach m n hmn 0
      have hinf : (∀ N, ∃ m ≥ N, pSeq m) ∨ (∀ N, ∃ m ≥ N, ¬ pSeq m) := by
        by_cases h : ∀ N, ∃ m ≥ N, pSeq m
        · exact Or.inl h
        · push Not at h
          obtain ⟨N₀, hN₀⟩ := h
          exact Or.inr fun N => ⟨max N N₀, le_max_left _ _, hN₀ _ (le_max_right _ _)⟩
      have extract : ∀ Q : Prop, (∀ N, ∃ m ≥ N, pSeq m ↔ Q) →
          ∃ g : ℕ → ℕ, StrictMono g ∧
            ∀ t : Fin (k + 1) → ℕ, StrictMono t → (C (g ∘ t) ↔ Q) := by
        intro Q hQ
        let idx : ℕ → ℕ := Nat.rec (choose (hQ 0))
          (fun _ prev => choose (hQ (prev + 1)))
        have idx_sm : StrictMono idx :=
          strictMono_nat_of_lt_succ fun n => (choose_spec (hQ (idx n + 1))).1
        have idx_Q : ∀ n, pSeq (idx n) ↔ Q := by
          intro n
          cases n with
          | zero => exact (choose_spec (hQ 0)).2
          | succ n => exact (choose_spec (hQ (idx n + 1))).2
        refine ⟨fun n => aSeq (idx n), aSeq_sm.comp idx_sm, fun t ht => ?_⟩
        let m := idx (t 0)
        have hlt : ∀ i : Fin k, m < idx (t i.succ) :=
          fun i => idx_sm (ht (Fin.succ_pos i))
        let s : Fin k → ℕ := fun i => choose (aSeq_tail m (idx (t i.succ)) (hlt i))
        have hs_eq : ∀ i : Fin k, iter (m + 1) (s i) = aSeq (idx (t i.succ)) :=
          fun i => (choose_spec (aSeq_tail m (idx (t i.succ)) (hlt i))).symm
        have hs_sm : StrictMono s := by
          intro i j hij
          by_contra hge
          have hle : s j ≤ s i := Nat.le_of_not_lt hge
          have h1 : iter (m + 1) (s j) ≤ iter (m + 1) (s i) := (iter_sm (m + 1)).monotone hle
          rw [hs_eq, hs_eq] at h1
          exact Nat.not_lt_of_ge h1 (aSeq_sm (idx_sm (ht (Fin.succ_lt_succ_iff.2 hij))))
        have hfn : (fun n => aSeq (idx n)) ∘ t = Fin.cons (iter m 0) (iter (m + 1) ∘ s) := by
          ext j
          refine Fin.cases rfl (fun i => (hs_eq i).symm) j
        rw [hfn]
        exact ((step_spec (iter m) (iter_sm m)).2.2 s hs_sm).trans (idx_Q (t 0))
      rcases hinf with hT | hF
      · obtain ⟨g, hg, hC⟩ := extract True (fun N =>
          let ⟨m, hm, hp⟩ := hT N; ⟨m, hm, iff_true_intro hp⟩)
        exact ⟨g, True, hg, hC⟩
      · obtain ⟨g, hg, hC⟩ := extract False (fun N =>
          let ⟨m, hm, hp⟩ := hF N; ⟨m, hm, iff_false_intro hp⟩)
        exact ⟨g, False, hg, hC⟩

/-- Base functions: the single ternary function `upshift`. -/
inductive BaseFunc : ℕ → Type
  | up : BaseFunc 3

/-- Base language `{=, ∈, upshift}`. -/
def baseLang : Language.{0, 0} where
  Functions := BaseFunc
  Relations := SetRel

instance baseStructureW : baseLang.Structure W where
  funMap := fun {_} f xs =>
    match f with
    | BaseFunc.up => upshiftW (xs 0) (xs 1) (xs 2)
  RelMap := fun {_} r xs =>
    match r with
    | SetRel.mem => xs 0 ∈ xs 1

/-- Inclusion of `setLang` into `baseLang`. -/
def setToBase : setLang →ᴸ baseLang where
  onFunction := fun {_} e => Empty.elim e
  onRelation := fun {_} r => r

def skFuncL : ℕ → ℕ → Type
  | 0, k => BaseFunc k
  | r + 1, k =>
      skFuncL r k ⊕
        BoundedFormula ({ Functions := skFuncL r, Relations := SetRel } : Language.{0, 0})
          Empty (k + 1)

def skL (r : ℕ) : Language.{0, 0} where
  Functions := skFuncL r
  Relations := SetRel

def skFunMapW : ∀ (r : ℕ) {k : ℕ}, skFuncL r k → (Fin k → W) → W
  | 0, _, BaseFunc.up, xs => upshiftW (xs 0) (xs 1) (xs 2)
  | r + 1, _, Sum.inl f₀, xs => skFunMapW r f₀ xs
  | r + 1, k, Sum.inr φ, xs =>
      let Sprev : (skL r).Structure W :=
        { funMap := fun {_} g ys => skFunMapW r g ys
          RelMap := fun {_} rel ys => match rel with | SetRel.mem => ys 0 ∈ ys 1 }
      if h : ∃ y : W, @BoundedFormula.Realize (skL r) W Sprev Empty (k + 1) φ default (Fin.snoc xs
        y)
      then choose h
      else ∅

instance skStructW (r : ℕ) : (skL r).Structure W where
  funMap := fun {_} f xs => skFunMapW r f xs
  RelMap := fun {_} rel xs =>
    match rel with
    | SetRel.mem => xs 0 ∈ xs 1

def skStepHom (r : ℕ) : skL r →ᴸ skL (r + 1) where
  onFunction := fun {_} f => Sum.inl f
  onRelation := fun {_} rel => rel

def skHom (r : ℕ) : ∀ (s : ℕ), r ≤ s → (skL r →ᴸ skL s)
  | 0, h => Nat.eq_zero_of_le_zero h ▸ LHom.id (skL r)
  | m + 1, h =>
      if he : r = m + 1 then he ▸ LHom.id (skL r)
      else (skStepHom m).comp (skHom r m (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h he)))

lemma skStepHom_realize_term (r : ℕ) {β : Type} (t : (skL r).Term β) (v : β → W) :
    ((skStepHom r).onTerm t).realize v = t.realize v := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
      simp only [LHom.onTerm, Term.realize]
      exact congrArg (skFunMapW r f) (funext ih)

lemma skStepHom_realize_bfml (r : ℕ) {α : Type} :
    ∀ {m : ℕ} (φ : (skL r).BoundedFormula α m) (v : α → W) (xs : Fin m → W),
      ((skStepHom r).onBoundedFormula φ).Realize v xs ↔ φ.Realize v xs
  | _, BoundedFormula.falsum, _, _ => Iff.rfl
  | _, BoundedFormula.equal t₁ t₂, v, xs => by
      change ((skStepHom r).onTerm t₁).realize (Sum.elim v xs) =
        ((skStepHom r).onTerm t₂).realize (Sum.elim v xs) ↔
        t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
      rw [skStepHom_realize_term, skStepHom_realize_term]
  | _, BoundedFormula.rel SetRel.mem ts, v, xs => by
      change ((skStepHom r).onTerm (ts 0)).realize (Sum.elim v xs) ∈
        ((skStepHom r).onTerm (ts 1)).realize (Sum.elim v xs) ↔
        (ts 0).realize (Sum.elim v xs) ∈ (ts 1).realize (Sum.elim v xs)
      rw [skStepHom_realize_term, skStepHom_realize_term]
  | _, BoundedFormula.imp φ₁ φ₂, v, xs => by
      simp only [LHom.onBoundedFormula, BoundedFormula.Realize, skStepHom_realize_bfml r]
  | _, BoundedFormula.all φ, v, xs =>
      forall_congr' fun x => skStepHom_realize_bfml r φ v (Fin.snoc xs x)

/-- Union Skolem language `skLang : Language.{0, 0}` (quotient-free via canonical minimal level). -/
def SkFunc (k : ℕ) : Type :=
  BaseFunc k ⊕ (Σ r : ℕ, (skL r).BoundedFormula Empty (k + 1))

def skLang : Language.{0, 0} where
  Functions := SkFunc
  Relations := SetRel

def skToUnionFun : ∀ (r : ℕ) {k : ℕ}, (skL r).Functions k → SkFunc k
  | 0, _, f => Sum.inl f
  | r + 1, _, Sum.inl f => skToUnionFun r f
  | r + 1, _, Sum.inr φ => Sum.inr ⟨r, φ⟩

def skToUnion (r : ℕ) : skL r →ᴸ skLang where
  onFunction := fun {_} f => skToUnionFun r f
  onRelation := fun {_} rel => rel

instance skLangStructW : skLang.Structure W where
  funMap := fun {k} f xs =>
    match f with
    | Sum.inl BaseFunc.up => upshiftW (xs 0) (xs 1) (xs 2)
    | Sum.inr ⟨r, φ⟩ =>
        if h : ∃ y : W,
            @BoundedFormula.Realize (skL r) W (skStructW r) Empty (k + 1) φ default (Fin.snoc xs y)
        then choose h
        else ∅
  RelMap := fun {_} rel xs =>
    match rel with
    | SetRel.mem => xs 0 ∈ xs 1

lemma skToUnionFun_eval : ∀ (r : ℕ) {k : ℕ} (f : (skL r).Functions k) (xs : Fin k → W),
    Structure.funMap (L := skLang) (skToUnionFun r f) xs =
      Structure.funMap (L := skL r) f xs
  | 0, _, BaseFunc.up, _ => rfl
  | r + 1, _, Sum.inl f, xs => skToUnionFun_eval r f xs
  | _ + 1, _, Sum.inr _, _ => rfl

lemma skToUnion_realize_term (r : ℕ) {β : Type} (t : (skL r).Term β) (v : β → W) :
    ((skToUnion r).onTerm t).realize v = t.realize v := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
      simp only [LHom.onTerm, Term.realize]
      rw [show (skToUnion r).onFunction f = skToUnionFun r f from rfl, skToUnionFun_eval]
      exact congrArg _ (funext ih)

lemma skToUnion_realize_bfml (r : ℕ) {α : Type} :
    ∀ {m : ℕ} (φ : (skL r).BoundedFormula α m) (v : α → W) (xs : Fin m → W),
      ((skToUnion r).onBoundedFormula φ).Realize v xs ↔ φ.Realize v xs
  | _, BoundedFormula.falsum, _, _ => Iff.rfl
  | _, BoundedFormula.equal t₁ t₂, v, xs => by
      change ((skToUnion r).onTerm t₁).realize (Sum.elim v xs) =
        ((skToUnion r).onTerm t₂).realize (Sum.elim v xs) ↔
        t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
      rw [skToUnion_realize_term, skToUnion_realize_term]
  | _, BoundedFormula.rel SetRel.mem ts, v, xs => by
      change ((skToUnion r).onTerm (ts 0)).realize (Sum.elim v xs) ∈
        ((skToUnion r).onTerm (ts 1)).realize (Sum.elim v xs) ↔
        (ts 0).realize (Sum.elim v xs) ∈ (ts 1).realize (Sum.elim v xs)
      rw [skToUnion_realize_term, skToUnion_realize_term]
  | _, BoundedFormula.imp φ₁ φ₂, v, xs => by
      simp only [LHom.onBoundedFormula, BoundedFormula.Realize, skToUnion_realize_bfml r]
  | _, BoundedFormula.all φ, v, xs =>
      forall_congr' fun x => skToUnion_realize_bfml r φ v (Fin.snoc xs x)

lemma skToUnion_comp_step (r : ℕ) : (skToUnion (r + 1)).comp (skStepHom r) = skToUnion r := rfl

lemma skToUnion_comp_hom {r s : ℕ} (h : r ≤ s) :
    (skToUnion s).comp (skHom r s h) = skToUnion r := by
  induction s with
  | zero =>
      have hr : r = 0 := Nat.eq_zero_of_le_zero h
      subst hr
      rfl
  | succ m ih =>
      simp only [skHom]
      split_ifs with he
      · subst he; rfl
      · change ((skToUnion (m + 1)).comp (skStepHom m)).comp (skHom r m _) = skToUnion r
        rw [skToUnion_comp_step, ih]

lemma skToUnion_skHom_term {r s : ℕ} (h : r ≤ s) {β : Type} (u : (skL r).Term β) :
    (skToUnion s).onTerm ((skHom r s h).onTerm u) = (skToUnion r).onTerm u := by
  induction u with
  | var _ => rfl
  | func f ts ih =>
      simp only [LHom.onTerm, ih]
      congr 1
      change ((skToUnion s).comp (skHom r s h)).onFunction f = (skToUnion r).onFunction f
      rw [skToUnion_comp_hom]

lemma skToUnion_skHom_bfml {r s : ℕ} (h : r ≤ s) {α : Type} {m : ℕ}
    (ψ : (skL r).BoundedFormula α m) :
    (skToUnion s).onBoundedFormula ((skHom r s h).onBoundedFormula ψ) =
      (skToUnion r).onBoundedFormula ψ := by
  induction ψ with
  | falsum => rfl
  | equal t₁ t₂ =>
      change BoundedFormula.equal ((skToUnion s).onTerm ((skHom r s h).onTerm t₁))
        ((skToUnion s).onTerm ((skHom r s h).onTerm t₂)) =
        BoundedFormula.equal ((skToUnion r).onTerm t₁) ((skToUnion r).onTerm t₂)
      rw [skToUnion_skHom_term, skToUnion_skHom_term]
  | rel R ts =>
      simp only [LHom.onBoundedFormula, Relations.boundedFormula]
      have hr : (skToUnion s).onRelation ((skHom r s h).onRelation R) =
          (skToUnion r).onRelation R := by
        change ((skToUnion s).comp (skHom r s h)).onRelation R = (skToUnion r).onRelation R
        rw [skToUnion_comp_hom]
      have ht : (skToUnion s).onTerm ∘ (skHom r s h).onTerm ∘ ts = (skToUnion r).onTerm ∘ ts :=
        funext fun i => skToUnion_skHom_term h (ts i)
      rw [hr, ht]
  | imp _ _ i1 i2 =>
      simp only [LHom.onBoundedFormula]
      rw [i1, i2]
  | all _ ih =>
      simp only [LHom.onBoundedFormula]
      rw [ih]

lemma skFunc_exists_level {k : ℕ} (f : SkFunc k) :
    ∃ (r : ℕ) (f₀ : (skL r).Functions k), skToUnionFun r f₀ = f := by
  rcases f with f | ⟨r, φ⟩
  · exact ⟨0, f, rfl⟩
  · exact ⟨r + 1, Sum.inr φ, rfl⟩

lemma fin_sup_level {k : ℕ} (rs : Fin k → ℕ) : ∃ R : ℕ, ∀ i : Fin k, rs i ≤ R := by
  induction k with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ k ih =>
      obtain ⟨R₀, hR₀⟩ := ih (fun i => rs i.castSucc)
      refine ⟨max R₀ (rs (Fin.last k)), fun i => ?_⟩
      refine Fin.lastCases (le_max_right _ _) (fun j => le_trans (hR₀ j) (le_max_left _ _)) i

lemma skTerm_exists_level {β : Type} (t : skLang.Term β) :
    ∃ (r : ℕ) (t₀ : (skL r).Term β), (skToUnion r).onTerm t₀ = t := by
  induction t with
  | var v => exact ⟨0, Term.var v, rfl⟩
  | @func k f ts ih =>
      obtain ⟨rf, f₀, hf₀⟩ := skFunc_exists_level f
      obtain ⟨rt, hrt⟩ := fin_sup_level (fun i : Fin k => choose (ih i))
      let R := max rf rt
      have hrf : rf ≤ R := le_max_left _ _
      let f₁ : (skL R).Functions k := (skHom rf R hrf).onFunction f₀
      let ts₁ : Fin k → (skL R).Term β := fun i =>
        (skHom _ R (le_trans (hrt i) (le_max_right _ _))).onTerm (choose (choose_spec (ih i)))
      refine ⟨R, Term.func f₁ ts₁, ?_⟩
      simp only [LHom.onTerm]
      have hf1 : (skToUnion R).onFunction f₁ = f := by
        change ((skToUnion R).comp (skHom rf R hrf)).onFunction f₀ = f
        rw [skToUnion_comp_hom]
        exact hf₀
      have hts1 : (fun i => (skToUnion R).onTerm (ts₁ i)) = ts := by
        ext i
        exact (skToUnion_skHom_term _ _).trans (choose_spec (choose_spec (ih i)))
      rw [hf1, hts1]

lemma skBFml_exists_level {α : Type} :
    ∀ {m : ℕ} (φ : skLang.BoundedFormula α m),
      ∃ (r : ℕ) (φ₀ : (skL r).BoundedFormula α m), (skToUnion r).onBoundedFormula φ₀ = φ
  | _, BoundedFormula.falsum => ⟨0, BoundedFormula.falsum, rfl⟩
  | _, BoundedFormula.equal t₁ t₂ => by
      obtain ⟨r₁, s₁, hs₁⟩ := skTerm_exists_level t₁
      obtain ⟨r₂, s₂, hs₂⟩ := skTerm_exists_level t₂
      let R := max r₁ r₂
      refine ⟨R, BoundedFormula.equal ((skHom r₁ R (le_max_left r₁ r₂)).onTerm s₁)
        ((skHom r₂ R (le_max_right r₁ r₂)).onTerm s₂), ?_⟩
      change BoundedFormula.equal ((skToUnion R).onTerm ((skHom r₁ R (le_max_left r₁ r₂)).onTerm
        s₁)) ((skToUnion R).onTerm ((skHom r₂ R (le_max_right r₁ r₂)).onTerm s₂)) = _
      rw [skToUnion_skHom_term, skToUnion_skHom_term, hs₁, hs₂]
  | _, BoundedFormula.rel SetRel.mem ts => by
      obtain ⟨r₁, s₁, hs₁⟩ := skTerm_exists_level (ts 0)
      obtain ⟨r₂, s₂, hs₂⟩ := skTerm_exists_level (ts 1)
      let R := max r₁ r₂
      refine ⟨R, BoundedFormula.rel SetRel.mem
        ![(skHom r₁ R (le_max_left r₁ r₂)).onTerm s₁, (skHom r₂ R (le_max_right r₁ r₂)).onTerm s₂],
          ?_⟩
      simp only [LHom.onBoundedFormula]
      congr 1
      ext i
      match i with
      | ⟨0, _⟩ => exact (skToUnion_skHom_term _ s₁).trans hs₁
      | ⟨1, _⟩ => exact (skToUnion_skHom_term _ s₂).trans hs₂
  | _, BoundedFormula.imp φ₁ φ₂ => by
      obtain ⟨r₁, ψ₁, hψ₁⟩ := skBFml_exists_level φ₁
      obtain ⟨r₂, ψ₂, hψ₂⟩ := skBFml_exists_level φ₂
      let R := max r₁ r₂
      refine ⟨R, BoundedFormula.imp ((skHom r₁ R (le_max_left r₁ r₂)).onBoundedFormula ψ₁)
        ((skHom r₂ R (le_max_right r₁ r₂)).onBoundedFormula ψ₂), ?_⟩
      change BoundedFormula.imp ((skToUnion R).onBoundedFormula ((skHom r₁ R (le_max_left r₁
        r₂)).onBoundedFormula ψ₁)) ((skToUnion R).onBoundedFormula ((skHom r₂ R (le_max_right r₁
        r₂)).onBoundedFormula ψ₂)) = _
      rw [skToUnion_skHom_bfml, skToUnion_skHom_bfml, hψ₁, hψ₂]
  | _, BoundedFormula.all φ => by
      obtain ⟨r, ψ, hψ⟩ := skBFml_exists_level φ
      exact ⟨r, BoundedFormula.all ψ, by simp only [LHom.onBoundedFormula, hψ]⟩

/-- Built-in Skolem property of `skLang` on `W`. -/
lemma skLang_skolem {k : ℕ} (φ : skLang.BoundedFormula Empty (k + 1)) :
    ∃ f : skLang.Functions k, ∀ xs : Fin k → W,
      (∃ y : W, φ.Realize default (Fin.snoc xs y)) →
      φ.Realize default (Fin.snoc xs (Structure.funMap (L := skLang) f xs)) := by
  obtain ⟨r, φ₀, rfl⟩ := skBFml_exists_level φ
  refine ⟨Sum.inr ⟨r, φ₀⟩, fun xs hex => ?_⟩
  have hex₀ : ∃ y : W, φ₀.Realize default (Fin.snoc xs y) := by
    obtain ⟨y, hy⟩ := hex
    exact ⟨y, (skToUnion_realize_bfml r φ₀ default (Fin.snoc xs y)).1 hy⟩
  apply (skToUnion_realize_bfml r φ₀ default _).2
  change φ₀.Realize default (Fin.snoc xs (if h : ∃ y : W, φ₀.Realize default (Fin.snoc xs y)
    then choose h else ∅))
  rw [dif_pos hex₀]
  exact choose_spec hex₀

def baseToSk : baseLang →ᴸ skLang := skToUnion 0

lemma baseToSk_realize_bfml {m : ℕ} (φ : baseLang.BoundedFormula Empty m) (xs : Fin m → W) :
    (baseToSk.onBoundedFormula φ).Realize default xs ↔
      @BoundedFormula.Realize baseLang W baseStructureW Empty m φ default xs := by
  have h := skToUnion_realize_bfml 0 φ default xs
  have hst : skStructW 0 = baseStructureW := by
    change ({ funMap := fun {_} f ys => skFunMapW 0 f ys, RelMap := _ } : baseLang.Structure W) =
      baseStructureW
    congr 1
    · funext k f ys; cases f; rfl
    · funext k r ys; cases r; rfl
  exact hst ▸ h

def setToSk : setLang →ᴸ skLang := baseToSk.comp setToBase

lemma setToBase_realize_term {β : Type} (t : setLang.Term β) (v : β → W) :
    (setToBase.onTerm t).realize v = t.realize v := by
  cases t with
  | var _ => rfl
  | func f _ => exact Empty.elim f

lemma setToBase_realize_bfml {α : Type} :
    ∀ {m : ℕ} (φ : setLang.BoundedFormula α m) (v : α → W) (xs : Fin m → W),
      (setToBase.onBoundedFormula φ).Realize v xs ↔ φ.Realize v xs
  | _, BoundedFormula.falsum, _, _ => Iff.rfl
  | _, BoundedFormula.equal t₁ t₂, v, xs => by
      change ((setToBase).onTerm t₁).realize (Sum.elim v xs) =
        ((setToBase).onTerm t₂).realize (Sum.elim v xs) ↔
        t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
      rw [setToBase_realize_term, setToBase_realize_term]
  | _, BoundedFormula.rel SetRel.mem ts, v, xs => by
      change ((setToBase).onTerm (ts 0)).realize (Sum.elim v xs) ∈
        ((setToBase).onTerm (ts 1)).realize (Sum.elim v xs) ↔
        (ts 0).realize (Sum.elim v xs) ∈ (ts 1).realize (Sum.elim v xs)
      rw [setToBase_realize_term, setToBase_realize_term]
  | _, BoundedFormula.imp φ₁ φ₂, v, xs => by
      simp only [LHom.onBoundedFormula, BoundedFormula.Realize, setToBase_realize_bfml]
  | _, BoundedFormula.all φ, v, xs =>
      forall_congr' fun x => setToBase_realize_bfml φ v (Fin.snoc xs x)

lemma setToSk_realize_bfml {m : ℕ} (φ : setLang.BoundedFormula Empty m) (xs : Fin m → W) :
    (setToSk.onBoundedFormula φ).Realize default xs ↔ φ.Realize default xs := by
  rw [setToSk, LHom.comp_onBoundedFormula]
  exact (baseToSk_realize_bfml _ xs).trans (setToBase_realize_bfml φ default xs)

lemma setToSk_models (σ : setLang.Sentence) : W ⊨ setToSk.onSentence σ ↔ W ⊨ σ := by
  have h := setToSk_realize_bfml σ default
  exact (iff_of_eq (congrArg₂ (BoundedFormula.Realize (setToSk.onSentence σ))
    (Subsingleton.elim _ _) (Subsingleton.elim _ _))).trans
    (h.trans (iff_of_eq (congrArg₂ (BoundedFormula.Realize σ)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _))))

abbrev SkQuery := Σ k : ℕ, skLang.BoundedFormula Empty k

def IsMonoFor (g : ℕ → ℕ) (q : SkQuery) : Prop :=
  ∃ P : Prop, ∀ t : Fin q.1 → ℕ, StrictMono t →
    (q.2.Realize default (fun i => ofNatW (2 * g (t i))) ↔ P)

def MonoSet (S : Finset SkQuery) : Set {g : ℕ → ℕ // StrictMono g} :=
  {g | ∀ q ∈ S, IsMonoFor g.1 q}

lemma monoSet_nonempty (S : Finset SkQuery) : (MonoSet S).Nonempty := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨⟨id, strictMono_id⟩, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert q S _ ih =>
      obtain ⟨⟨g₀, hg₀⟩, hS⟩ := ih
      obtain ⟨sub, P, hsub, hP⟩ := ramsey_prop q.1
        (fun t => q.2.Realize default (fun i => ofNatW (2 * g₀ (t i))))
      refine ⟨⟨g₀ ∘ sub, hg₀.comp hsub⟩, fun q' hq' => ?_⟩
      rcases Finset.mem_insert.1 hq' with rfl | hqS
      · exact ⟨P, fun t ht => hP t ht⟩
      · obtain ⟨P', hP'⟩ := hS q' hqS
        exact ⟨P', fun t ht => hP' (sub ∘ t) (hsub.comp ht)⟩

def emFilter : Filter {g : ℕ → ℕ // StrictMono g} where
  sets := {A | ∃ S : Finset SkQuery, MonoSet S ⊆ A}
  univ_sets := ⟨∅, Set.subset_univ _⟩
  sets_of_superset := fun ⟨S, hS⟩ hAB => ⟨S, Set.Subset.trans hS hAB⟩
  inter_sets := fun ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ => by
    classical
    refine ⟨S₁ ∪ S₂, fun g hg =>
      ⟨h₁ fun q hq => hg q (Finset.mem_union_left _ hq),
       h₂ fun q hq => hg q (Finset.mem_union_right _ hq)⟩⟩

instance emFilter_neBot : emFilter.NeBot := by
  refine Filter.neBot_iff.2 fun h0 => ?_
  obtain ⟨S, hS⟩ : ∃ S : Finset SkQuery, MonoSet S ⊆ ∅ := Filter.empty_mem_iff_bot.2 h0
  obtain ⟨g, hg⟩ := monoSet_nonempty S
  exact hS hg

def emUF : Ultrafilter {g : ℕ → ℕ // StrictMono g} := Ultrafilter.of emFilter

lemma monoSet_mem_emUF (q : SkQuery) :
    {g : {g : ℕ → ℕ // StrictMono g} | IsMonoFor g.1 q} ∈ (emUF : Filter _) :=
  Ultrafilter.of_le emFilter ⟨{q}, fun _ hg => hg q (Finset.mem_singleton_self q)⟩

/-- Evaluate a `ℤ`-indexed `skLang`-term along a sequence `g : ℕ → ℕ` using shift `N : ℕ`. -/
def evalZ (g : ℕ → ℕ) (N : ℕ) (z : ℤ) : W :=
  ofNatW (2 * g (Int.toNat (z + (N : ℤ))))

/-- True along `emUF` for a formula `φ : skLang.Formula ℤ` (evaluated via any strictly increasing
enumeration of its free variables, independent of shift `N`). -/
def zBound (S : Finset ℤ) : ℕ :=
  S.sup fun z => Int.natAbs z

lemma int_toNat_strictMono {S : Finset ℤ} {z₁ z₂ : ℤ}
    (h1 : z₁ ∈ S) (h2 : z₂ ∈ S) (hlt : z₁ < z₂) :
    Int.toNat (z₁ + (zBound S : ℤ)) < Int.toNat (z₂ + (zBound S : ℤ)) := by
  have hb1 : Int.natAbs z₁ ≤ zBound S := Finset.le_sup (f := Int.natAbs) h1
  have hb2 : Int.natAbs z₂ ≤ zBound S := Finset.le_sup (f := Int.natAbs) h2
  omega

/-- Standard strictly increasing tuple `0, 1, ..., k - 1`. -/
def stdTuple (k : ℕ) : Fin k → ℕ := fun i => i.1

lemma stdTuple_strictMono (k : ℕ) : StrictMono (stdTuple k) := fun _ _ h => h

/-- Ehrenfeucht–Mostowski truth predicate on `{φ : skLang.BoundedFormula ℤ 0}`: holds when for
`emUF`-many `g`, `φ` holds at `evalZ g N` where `N` bounds all free variables of `φ`. -/
def emHolds {k : ℕ} (φ : skLang.BoundedFormula Empty k) (zs : Fin k → ℤ) (N : ℕ) : Prop :=
  {g : {g : ℕ → ℕ // StrictMono g} |
    φ.Realize default (fun i => evalZ g.1 N (zs i))} ∈ (emUF : Filter _)

lemma emHolds_indisc {k : ℕ} (φ : skLang.BoundedFormula Empty k)
    (u v : Fin k → ℤ) (Nu Nv : ℕ)
    (hu : ∀ i j : Fin k, i < j → Int.toNat (u i + (Nu : ℤ)) < Int.toNat (u j + (Nu : ℤ)))
    (hv : ∀ i j : Fin k, i < j → Int.toNat (v i + (Nv : ℤ)) < Int.toNat (v j + (Nv : ℤ))) :
    emHolds φ u Nu ↔ emHolds φ v Nv := by
  have hm := monoSet_mem_emUF ⟨k, φ⟩
  have hiff : ∀ g : {g : ℕ → ℕ // StrictMono g}, IsMonoFor g.1 ⟨k, φ⟩ →
      (φ.Realize default (fun i => evalZ g.1 Nu (u i)) ↔
       φ.Realize default (fun i => evalZ g.1 Nv (v i))) := by
    intro g ⟨P, hP⟩
    exact (hP _ hu).trans (hP _ hv).symm
  constructor
  · intro h
    exact Filter.mem_of_superset (Filter.inter_mem hm h) fun g ⟨hg1, hg2⟩ => (hiff g hg1).1 hg2
  · intro h
    exact Filter.mem_of_superset (Filter.inter_mem hm h) fun g ⟨hg1, hg2⟩ => (hiff g hg1).2 hg2

/-- Evaluate an `skLang`-term with `ℤ` variables along `g` with automatic bound. -/
def termVars : skLang.Term ℤ → Finset ℤ
  | Term.var z => {z}
  | @Term.func _ _ k _ ts => Finset.univ.biUnion fun i : Fin k => termVars (ts i)

lemma mem_termVars_func {k : ℕ} (f : skLang.Functions k) (ts : Fin k → skLang.Term ℤ)
    (i : Fin k) {z : ℤ} (hz : z ∈ termVars (ts i)) : z ∈ termVars (Term.func f ts) :=
  Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hz⟩

lemma term_realize_congr {v₁ v₂ : ℤ → W} (t : skLang.Term ℤ)
    (h : ∀ z ∈ termVars t, v₁ z = v₂ z) : t.realize v₁ = t.realize v₂ := by
  induction t with
  | var z => exact h z (Finset.mem_singleton_self z)
  | func f ts ih =>
      simp only [Term.realize]
      exact congrArg _ (funext fun i => ih i fun z hz => h z (mem_termVars_func f ts i hz))

/-- Clean reindexing with explicit membership witness. -/
def reindexTermOf {r : ℕ} (zs : Fin r → ℤ) :
    ∀ (t : skLang.Term ℤ), (∀ z ∈ termVars t, ∃ j : Fin r, zs j = z) →
      skLang.Term (Empty ⊕ Fin r)
  | Term.var z, h => Term.var (Sum.inr (choose (h z (Finset.mem_singleton_self z))))
  | Term.func f ts, h =>
      Term.func f (fun i => reindexTermOf zs (ts i) fun z hz => h z (mem_termVars_func f ts i hz))

lemma reindexTermOf_realize {r : ℕ} (zs : Fin r → ℤ) (t : skLang.Term ℤ)
    (h : ∀ z ∈ termVars t, ∃ j : Fin r, zs j = z) (env : ℤ → W) :
    (reindexTermOf zs t h).realize (Sum.elim default (fun j => env (zs j))) = t.realize env := by
  induction t with
  | var z =>
      simp only [reindexTermOf, Term.realize, Sum.elim_inr]
      exact congrArg env (choose_spec (h z (Finset.mem_singleton_self z)))
  | func f ts ih =>
      simp only [reindexTermOf, Term.realize]
      exact congrArg _ (funext fun i => ih i _)

lemma list_insert_sorted (a : ℤ) :
    ∀ (L : List ℤ), L.Pairwise (· < ·) → (∀ x ∈ L, x ≠ a) →
      ∃ L' : List ℤ, L'.Pairwise (· < ·) ∧ ∀ z : ℤ, z ∈ L' ↔ z = a ∨ z ∈ L
  | [], _, _ => ⟨[a], List.pairwise_singleton _ _, fun z => by simp⟩
  | b :: bs, hpw, hne => by
      have hb_ne : b ≠ a := hne b List.mem_cons_self
      rcases lt_or_gt_of_ne hb_ne with hba | hab
      · obtain ⟨L', hpw', hmem'⟩ := list_insert_sorted a bs (List.pairwise_cons.1 hpw).2
          (fun x hx => hne x (List.mem_cons_of_mem b hx))
        refine ⟨b :: L', List.pairwise_cons.2 ⟨fun z hz => ?_, hpw'⟩, fun z => ?_⟩
        · rcases (hmem' z).1 hz with rfl | hzb
          · exact hba
          · exact (List.pairwise_cons.1 hpw).1 z hzb
        · simp only [List.mem_cons, hmem']
          exact ⟨fun h => h.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr)),
            fun h => h.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr))⟩
      · refine ⟨a :: b :: bs, List.pairwise_cons.2 ⟨fun z hz => ?_, hpw⟩, fun z => by simp⟩
        rcases List.mem_cons.1 hz with rfl | hzb
        · exact hab
        · exact lt_trans hab ((List.pairwise_cons.1 hpw).1 z hzb)

lemma finset_sorted_list (S : Finset ℤ) :
    ∃ L : List ℤ, L.Pairwise (· < ·) ∧ ∀ z : ℤ, z ∈ L ↔ z ∈ S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], List.Pairwise.nil, fun z => by simp⟩
  | @insert a S ha ih =>
      obtain ⟨L, hpw, hmem⟩ := ih
      obtain ⟨L', hpw', hmem'⟩ := list_insert_sorted a L hpw
        (fun x hx hxa => ha (hxa ▸ (hmem x).1 hx))
      exact ⟨L', hpw', fun z => (hmem' z).trans (by simp [hmem])⟩

lemma finset_sorted_enum (S : Finset ℤ) :
    ∃ (r : ℕ) (zs : Fin r → ℤ), StrictMono zs ∧
      (∀ j : Fin r, zs j ∈ S) ∧ (∀ z ∈ S, ∃ j : Fin r, zs j = z) := by
  obtain ⟨L, hpw, hmem⟩ := finset_sorted_list S
  refine ⟨L.length, fun j => L.get j, fun i j hij => List.pairwise_iff_get.1 hpw i j hij,
    fun j => (hmem (L.get j)).1 (List.get_mem L j), fun z hz => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ((hmem z).2 hz)
  exact ⟨j, rfl⟩

lemma tuple_bound {r : ℕ} (zs : Fin r → ℤ) :
    ∃ N : ℕ, ∀ i : Fin r, -(N : ℤ) ≤ zs i := by
  let S : Finset ℤ := Finset.univ.image zs
  refine ⟨zBound S, fun i => ?_⟩
  have h : Int.natAbs (zs i) ≤ zBound S :=
    Finset.le_sup (f := Int.natAbs) (Finset.mem_image_of_mem zs (Finset.mem_univ i))
  omega

lemma strictMono_toNat_of_bound {r : ℕ} {zs : Fin r → ℤ} (hzs : StrictMono zs)
    {N : ℕ} (hN : ∀ i : Fin r, -(N : ℤ) ≤ zs i) :
    ∀ i j : Fin r, i < j → Int.toNat (zs i + (N : ℤ)) < Int.toNat (zs j + (N : ℤ)) := by
  intro i j hij
  have hlt : zs i < zs j := hzs hij
  have hi := hN i
  have hj := hN j
  omega

/-- Substitute terms `ts : Fin m → skLang.Term ℤ` into a bounded formula `φ` (giving truth at
`g, N`). -/
def EMFormHolds {m : ℕ} (φ : skLang.BoundedFormula Empty m) (ts : Fin m → skLang.Term ℤ) : Prop :=
  ∀ N : ℕ, (∀ i : Fin m, ∀ z ∈ termVars (ts i), -(N : ℤ) ≤ z) →
    {g : {g : ℕ → ℕ // StrictMono g} |
      φ.Realize default (fun i => (ts i).realize (evalZ g.1 N))} ∈ (emUF : Filter _)

def bindTerm {L : Language.{0, 0}} {α β : Type} :
    L.Term α → (α → L.Term β) → L.Term β
  | Term.var a, f => f a
  | Term.func g ss, f => Term.func g (fun i => bindTerm (ss i) f)

lemma bindTerm_realize {L : Language.{0, 0}} {M : Type*} [L.Structure M] {α β : Type}
    (s : L.Term α) (f : α → L.Term β) (v : β → M) :
    (bindTerm s f).realize v = s.realize (fun a => (f a).realize v) := by
  induction s with
  | var _ => rfl
  | func _ _ ih => simp only [bindTerm, Term.realize, ih]

/-- Lift `φ(ts)` to a single bounded formula over a sorted variable tuple `zs : Fin r → ℤ`. -/
def substBFmlTerms {r : ℕ} :
    ∀ {m : ℕ}, skLang.BoundedFormula Empty m →
      (Fin m → skLang.Term (Empty ⊕ Fin r)) → skLang.BoundedFormula Empty r
  | _, BoundedFormula.falsum, _ => BoundedFormula.falsum
  | _, BoundedFormula.equal s₁ s₂, us =>
      BoundedFormula.equal (bindTerm s₁ (Sum.elim Empty.elim us)) (bindTerm s₂ (Sum.elim Empty.elim
        us))
  | _, BoundedFormula.rel R ss, us =>
      BoundedFormula.rel R (fun i => bindTerm (ss i) (Sum.elim Empty.elim us))
  | _, BoundedFormula.imp φ₁ φ₂, us =>
      BoundedFormula.imp (substBFmlTerms φ₁ us) (substBFmlTerms φ₂ us)
  | _, BoundedFormula.all φ, us =>
      let liftTerm : skLang.Term (Empty ⊕ Fin r) → skLang.Term (Empty ⊕ Fin (r + 1)) :=
        Term.relabel (Sum.map id Fin.castSucc)
      BoundedFormula.all
        (substBFmlTerms φ (Fin.lastCases (Term.var (Sum.inr (Fin.last r))) (fun i => liftTerm (us
          i))))

lemma substBFmlTerms_realize :
    ∀ {r m : ℕ} (φ : skLang.BoundedFormula Empty m)
      (us : Fin m → skLang.Term (Empty ⊕ Fin r)) (xs : Fin r → W),
      (substBFmlTerms φ us).Realize default xs ↔
        φ.Realize default (fun i => (us i).realize (Sum.elim default xs))
  | _, _, BoundedFormula.falsum, _, _ => Iff.rfl
  | _, _, BoundedFormula.equal s₁ s₂, us, xs => by
      have hb : ∀ s : skLang.Term (Empty ⊕ Fin _),
          (bindTerm s (Sum.elim Empty.elim us)).realize (Sum.elim default xs) =
            s.realize (Sum.elim default (fun i => (us i).realize (Sum.elim default xs))) := by
        intro s
        rw [bindTerm_realize]
        congr 1
        ext (e | i)
        · exact Empty.elim e
        · rfl
      simp only [substBFmlTerms, BoundedFormula.Realize, hb]
  | _, _, BoundedFormula.rel R ss, us, xs => by
      have hb : ∀ j,
          (bindTerm (ss j) (Sum.elim Empty.elim us)).realize (Sum.elim default xs) =
            (ss j).realize (Sum.elim default (fun i => (us i).realize (Sum.elim default xs))) := by
        intro j
        rw [bindTerm_realize]
        congr 1
        ext (e | i)
        · exact Empty.elim e
        · rfl
      simp only [substBFmlTerms, BoundedFormula.Realize, hb]
  | _, _, BoundedFormula.imp φ₁ φ₂, us, xs => by
      simp only [substBFmlTerms, BoundedFormula.Realize, substBFmlTerms_realize]
  | r, m, BoundedFormula.all φ, us, xs => by
      simp only [substBFmlTerms, BoundedFormula.Realize]
      refine forall_congr' fun y => (substBFmlTerms_realize φ _ (Fin.snoc xs y)).trans ?_
      refine iff_of_eq (congrArg (φ.Realize default) (funext fun j => ?_))
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc]
      · intro i
        simp only [Fin.lastCases_castSucc, Term.realize_relabel, Fin.snoc_castSucc]
        congr 1
        ext (e | l)
        · exact Empty.elim e
        · simp [Fin.snoc]

lemma emFormHolds_iff_at {m : ℕ} (φ : skLang.BoundedFormula Empty m)
    (ts : Fin m → skLang.Term ℤ) (N : ℕ)
    (hN : ∀ i : Fin m, ∀ z ∈ termVars (ts i), -(N : ℤ) ≤ z) :
    EMFormHolds φ ts ↔
      {g : {g : ℕ → ℕ // StrictMono g} |
        φ.Realize default (fun i => (ts i).realize (evalZ g.1 N))} ∈ (emUF : Filter _) := by
  constructor
  · exact fun h => h N hN
  · intro hN_mem N' hN'
    let S : Finset ℤ := Finset.univ.biUnion fun i : Fin m => termVars (ts i)
    obtain ⟨r, zs, hzs, hsub, hcov⟩ := finset_sorted_enum S
    have hcov_i : ∀ i : Fin m, ∀ z ∈ termVars (ts i), ∃ j : Fin r, zs j = z :=
      fun i z hz => hcov z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hz⟩)
    have hbound : ∀ (M : ℕ), (∀ i : Fin m, ∀ z ∈ termVars (ts i), -(M : ℤ) ≤ z) →
        ∀ j : Fin r, -(M : ℤ) ≤ zs j := by
      intro M hM j
      obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.1 (hsub j)
      exact hM i (zs j) hzi
    let us : Fin m → skLang.Term (Empty ⊕ Fin r) := fun i => reindexTermOf zs (ts i) (hcov_i i)
    let ψ : skLang.BoundedFormula Empty r := substBFmlTerms φ us
    have heq : ∀ (M : ℕ) (g : ℕ → ℕ),
        ψ.Realize default (fun j => evalZ g M (zs j)) ↔
          φ.Realize default (fun i => (ts i).realize (evalZ g M)) := by
      intro M g
      refine (substBFmlTerms_realize φ us _).trans ?_
      exact iff_of_eq (congrArg (φ.Realize default)
        (funext fun i => reindexTermOf_realize zs (ts i) (hcov_i i) (evalZ g M)))
    have h1 : emHolds ψ zs N := Filter.mem_of_superset hN_mem fun g hg => (heq N g.1).2 hg
    have h2 : emHolds ψ zs N' :=
      (emHolds_indisc ψ zs zs N N'
        (strictMono_toNat_of_bound hzs (hbound N hN))
        (strictMono_toNat_of_bound hzs (hbound N' hN'))).1 h1
    exact Filter.mem_of_superset h2 fun g hg => (heq N' g.1).1 hg

lemma exists_common_bound {m : ℕ} (ts : Fin m → skLang.Term ℤ) :
    ∃ N : ℕ, ∀ i : Fin m, ∀ z ∈ termVars (ts i), -(N : ℤ) ≤ z := by
  let S : Finset ℤ := Finset.univ.biUnion fun i : Fin m => termVars (ts i)
  refine ⟨zBound S, fun i z hz => ?_⟩
  have h : Int.natAbs z ≤ zBound S :=
    Finset.le_sup (f := Int.natAbs) (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hz⟩)
  omega

/-- Order-preserving renaming `ρ : ℤ → ℤ` (`StrictMono ρ`) preserves `EMFormHolds`! -/
lemma emFormHolds_mapVars {m : ℕ} (φ : skLang.BoundedFormula Empty m)
    (ts : Fin m → skLang.Term ℤ) (ρ : ℤ → ℤ) (hρ : StrictMono ρ) :
    EMFormHolds φ (fun i => (ts i).relabel ρ) ↔ EMFormHolds φ ts := by
  let S : Finset ℤ := Finset.univ.biUnion fun i : Fin m => termVars (ts i)
  obtain ⟨r, zs, hzs, _, hcov⟩ := finset_sorted_enum S
  have hcov_i : ∀ i : Fin m, ∀ z ∈ termVars (ts i), ∃ j : Fin r, zs j = z :=
    fun i z hz => hcov z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hz⟩)
  let us : Fin m → skLang.Term (Empty ⊕ Fin r) := fun i => reindexTermOf zs (ts i) (hcov_i i)
  let ψ : skLang.BoundedFormula Empty r := substBFmlTerms φ us
  obtain ⟨N₁, hN₁⟩ := exists_common_bound ts
  obtain ⟨N₂, hN₂⟩ := exists_common_bound (fun i => (ts i).relabel ρ)
  obtain ⟨N₃, hN₃⟩ := tuple_bound zs
  obtain ⟨N₄, hN₄⟩ := tuple_bound (ρ ∘ zs)
  let M₁ := max N₁ N₃
  let M₂ := max N₂ N₄
  have hM₁ : ∀ i, ∀ z ∈ termVars (ts i), -(M₁ : ℤ) ≤ z := fun i z hz => by
    have := hN₁ i z hz; omega
  have hM₂ : ∀ i, ∀ z ∈ termVars ((ts i).relabel ρ), -(M₂ : ℤ) ≤ z := fun i z hz => by
    have := hN₂ i z hz; omega
  have hM₃ : ∀ j, -(M₁ : ℤ) ≤ zs j := fun j => by have := hN₃ j; omega
  have hM₄ : ∀ j, -(M₂ : ℤ) ≤ (ρ ∘ zs) j := fun j => by have := hN₄ j; omega
  rw [emFormHolds_iff_at φ ts M₁ hM₁, emFormHolds_iff_at φ _ M₂ hM₂]
  have he1 : ∀ g : ℕ → ℕ,
      φ.Realize default (fun i => (ts i).realize (evalZ g M₁)) ↔
        ψ.Realize default (fun j => evalZ g M₁ (zs j)) := fun g =>
    ((substBFmlTerms_realize φ us _).trans
      (iff_of_eq (congrArg (φ.Realize default)
        (funext fun i => reindexTermOf_realize zs (ts i) (hcov_i i) (evalZ g M₁))))).symm
  have he2 : ∀ g : ℕ → ℕ,
      φ.Realize default (fun i => ((ts i).relabel ρ).realize (evalZ g M₂)) ↔
        ψ.Realize default (fun j => evalZ g M₂ ((ρ ∘ zs) j)) := by
    intro g
    have hrw : ∀ i, ((ts i).relabel ρ).realize (evalZ g M₂) =
        (ts i).realize (fun z => evalZ g M₂ (ρ z)) :=
      fun i => (ts i).realize_relabel
    simp only [hrw]
    exact ((substBFmlTerms_realize φ us _).trans
      (iff_of_eq (congrArg (φ.Realize default)
        (funext fun i => reindexTermOf_realize zs (ts i) (hcov_i i)
          (fun z => evalZ g M₂ (ρ z)))))).symm
  have hind := emHolds_indisc ψ (ρ ∘ zs) zs M₂ M₁
    (strictMono_toNat_of_bound (hρ.comp hzs) hM₄)
    (strictMono_toNat_of_bound hzs hM₃)
  constructor
  · intro h
    have h' : emHolds ψ (ρ ∘ zs) M₂ := Filter.mem_of_superset h fun g hg => (he2 g.1).1 hg
    exact Filter.mem_of_superset (hind.1 h') fun g hg => (he1 g.1).2 hg
  · intro h
    have h' : emHolds ψ zs M₁ := Filter.mem_of_superset h fun g hg => (he1 g.1).1 hg
    exact Filter.mem_of_superset (hind.2 h') fun g hg => (he2 g.1).2 hg

/-- Equivalence relation on `skLang.Term ℤ` defining the carrier `EM : Type` of the EM model. -/
def emTermEq (t₁ t₂ : skLang.Term ℤ) : Prop :=
  EMFormHolds (Term.bdEqual (bvar 0) (bvar 1)) ![t₁, t₂]

def emSetoid : Setoid (skLang.Term ℤ) where
  r := emTermEq
  iseqv :=
    { refl := fun t N _ => Filter.univ_mem' fun _ => rfl
      symm := fun {t₁ t₂} h N hN =>
        Filter.mem_of_superset
          (h N fun i => by match i with | ⟨0, _⟩ => exact hN 1 | ⟨1, _⟩ => exact hN 0)
          fun _ hg => Eq.symm hg
      trans := fun {t₁ t₂ t₃} h12 h23 N hN => by
        obtain ⟨N₀, hN₀⟩ := exists_common_bound ![t₁, t₂, t₃]
        let M := max N N₀
        have h1 : ∀ i : Fin 2, ∀ z ∈ termVars (![t₁, t₂] i), -(M : ℤ) ≤ z := fun i z hz => by
          match i with
          | ⟨0, _⟩ => have := hN₀ 0 z hz; omega
          | ⟨1, _⟩ => have := hN₀ 1 z hz; omega
        have h2 : ∀ i : Fin 2, ∀ z ∈ termVars (![t₂, t₃] i), -(M : ℤ) ≤ z := fun i z hz => by
          match i with
          | ⟨0, _⟩ => have := hN₀ 1 z hz; omega
          | ⟨1, _⟩ => have := hN₀ 2 z hz; omega
        have h3 : ∀ i : Fin 2, ∀ z ∈ termVars (![t₁, t₃] i), -(M : ℤ) ≤ z := fun i z hz => by
          match i with
          | ⟨0, _⟩ => have := hN₀ 0 z hz; omega
          | ⟨1, _⟩ => have := hN₀ 2 z hz; omega
        have hm : {g : {g : ℕ → ℕ // StrictMono g} |
            (![t₁, t₃] 0).realize (evalZ g.1 M) = (![t₁, t₃] 1).realize (evalZ g.1 M)} ∈
            (emUF : Filter _) :=
          Filter.mem_of_superset (Filter.inter_mem (h12 M h1) (h23 M h2))
            fun _ ⟨e1, e2⟩ => Eq.trans e1 e2
        have hres : emTermEq t₁ t₃ := (emFormHolds_iff_at (Term.bdEqual (bvar 0) (bvar 1)) ![t₁,
          t₃] M h3).2 hm
        exact hres N hN }

abbrev EM : Type := Quotient emSetoid

def emMk (t : skLang.Term ℤ) : EM := Quotient.mk emSetoid t

lemma emMk_eq_iff {t₁ t₂ : skLang.Term ℤ} : emMk t₁ = emMk t₂ ↔ emTermEq t₁ t₂ :=
  @Quotient.eq _ emSetoid t₁ t₂

lemma em_func_congr {k : ℕ} (f : skLang.Functions k) (ts₁ ts₂ : Fin k → skLang.Term ℤ)
    (h : ∀ i, emTermEq (ts₁ i) (ts₂ i)) :
    emTermEq (Term.func f ts₁) (Term.func f ts₂) := by
  intro N hN
  have hall : ∀ i : Fin k,
      {g : {g : ℕ → ℕ // StrictMono g} |
        (ts₁ i).realize (evalZ g.1 N) = (ts₂ i).realize (evalZ g.1 N)} ∈ (emUF : Filter _) := by
    intro i
    refine h i N fun j z hz => ?_
    match j with
    | ⟨0, _⟩ => exact hN 0 z (mem_termVars_func f ts₁ i hz)
    | ⟨1, _⟩ => exact hN 1 z (mem_termVars_func f ts₂ i hz)
  have hfin : {g : {g : ℕ → ℕ // StrictMono g} |
      ∀ i : Fin k, (ts₁ i).realize (evalZ g.1 N) = (ts₂ i).realize (evalZ g.1 N)} ∈
      (emUF : Filter _) := by
    suffices ∀ {n : ℕ} (P : Fin n → {g : ℕ → ℕ // StrictMono g} → Prop),
        (∀ i, {g | P i g} ∈ (emUF : Filter _)) → {g | ∀ i, P i g} ∈ (emUF : Filter _) from
      this _ hall
    intro n
    induction n with
    | zero => exact fun _ _ => Filter.univ_mem' fun _ i => Fin.elim0 i
    | succ n ih =>
        intro P hP
        refine Filter.mem_of_superset
          (Filter.inter_mem (ih (fun i => P i.castSucc) (fun i => hP i.castSucc)) (hP (Fin.last n)))
          fun g ⟨h1, h2⟩ i => Fin.lastCases h2 h1 i
  refine Filter.mem_of_superset hfin fun g hg => ?_
  change Structure.funMap f (fun i => (ts₁ i).realize (evalZ g.1 N)) =
    Structure.funMap f (fun i => (ts₂ i).realize (evalZ g.1 N))
  exact congrArg (Structure.funMap f) (funext hg)

def emMemTerm (t₁ t₂ : skLang.Term ℤ) : Prop :=
  EMFormHolds (memF SetRel.mem (bvar 0) (bvar 1)) ![t₁, t₂]

lemma em_mem_congr {a₁ a₂ b₁ b₂ : skLang.Term ℤ}
    (ha : emTermEq a₁ a₂) (hb : emTermEq b₁ b₂) :
    emMemTerm a₁ b₁ ↔ emMemTerm a₂ b₂ := by
  obtain ⟨N, hN⟩ := exists_common_bound ![a₁, a₂, b₁, b₂]
  have b01 : ∀ i : Fin 2, ∀ z ∈ termVars (![a₁, a₂] i), -(N : ℤ) ≤ z := fun i => by
    match i with | ⟨0, _⟩ => exact hN 0 | ⟨1, _⟩ => exact hN 1
  have b23 : ∀ i : Fin 2, ∀ z ∈ termVars (![b₁, b₂] i), -(N : ℤ) ≤ z := fun i => by
    match i with | ⟨0, _⟩ => exact hN 2 | ⟨1, _⟩ => exact hN 3
  have b02 : ∀ i : Fin 2, ∀ z ∈ termVars (![a₁, b₁] i), -(N : ℤ) ≤ z := fun i => by
    match i with | ⟨0, _⟩ => exact hN 0 | ⟨1, _⟩ => exact hN 2
  have b13 : ∀ i : Fin 2, ∀ z ∈ termVars (![a₂, b₂] i), -(N : ℤ) ≤ z := fun i => by
    match i with | ⟨0, _⟩ => exact hN 1 | ⟨1, _⟩ => exact hN 3
  rw [emMemTerm, emMemTerm, emFormHolds_iff_at _ ![a₁, b₁] N b02,
    emFormHolds_iff_at _ ![a₂, b₂] N b13]
  have heq := Filter.inter_mem (ha N b01) (hb N b23)
  constructor
  · intro hm
    refine Filter.mem_of_superset (Filter.inter_mem heq hm) fun g ⟨⟨ea, eb⟩, hmem⟩ => ?_
    change a₂.realize (evalZ g.1 N) ∈ b₂.realize (evalZ g.1 N)
    change a₁.realize (evalZ g.1 N) = a₂.realize (evalZ g.1 N) at ea
    change b₁.realize (evalZ g.1 N) = b₂.realize (evalZ g.1 N) at eb
    change a₁.realize (evalZ g.1 N) ∈ b₁.realize (evalZ g.1 N) at hmem
    rwa [← ea, ← eb]
  · intro hm
    refine Filter.mem_of_superset (Filter.inter_mem heq hm) fun g ⟨⟨ea, eb⟩, hmem⟩ => ?_
    change a₁.realize (evalZ g.1 N) ∈ b₁.realize (evalZ g.1 N)
    change a₁.realize (evalZ g.1 N) = a₂.realize (evalZ g.1 N) at ea
    change b₁.realize (evalZ g.1 N) = b₂.realize (evalZ g.1 N) at eb
    change a₂.realize (evalZ g.1 N) ∈ b₂.realize (evalZ g.1 N) at hmem
    rwa [ea, eb]

instance emSkStructure : skLang.Structure EM where
  funMap := fun {_} f xs =>
    emMk (Term.func f (fun i => Quotient.out (xs i)))
  RelMap := fun {_} rel xs =>
    match rel with
    | SetRel.mem =>
        Quotient.lift₂ emMemTerm (fun _ _ _ _ ha hb => propext (em_mem_congr ha hb)) (xs 0) (xs 1)

lemma em_funMap_mk {k : ℕ} (f : skLang.Functions k) (ts : Fin k → skLang.Term ℤ) :
    Structure.funMap (L := skLang) f (fun i => emMk (ts i)) = emMk (Term.func f ts) := by
  apply emMk_eq_iff.2
  apply em_func_congr
  intro i
  exact emMk_eq_iff.1 (Quotient.out_eq (emMk (ts i)))

lemma em_term_realize {m : ℕ} (s : skLang.Term (Empty ⊕ Fin m)) (ts : Fin m → skLang.Term ℤ) :
    s.realize (M := EM) (Sum.elim default (fun i => emMk (ts i))) =
      emMk (bindTerm s (Sum.elim Empty.elim ts)) := by
  induction s with
  | var v =>
      rcases v with e | i
      · exact Empty.elim e
      · rfl
  | func f ss ih =>
      simp only [Term.realize, bindTerm, ih]
      exact em_funMap_mk f _

/-- Łoś / Tarski–Vaught truth lemma for the Skolemized Ehrenfeucht–Mostowski model `EM : Type`. -/
lemma em_truth :
    ∀ {m : ℕ} (φ : skLang.BoundedFormula Empty m) (ts : Fin m → skLang.Term ℤ),
      BoundedFormula.Realize (M := EM) φ default (fun i => emMk (ts i)) ↔ EMFormHolds φ ts
  | _, BoundedFormula.falsum, ts => by
      simp only [BoundedFormula.Realize, false_iff]
      intro h
      obtain ⟨N, hN⟩ := exists_common_bound ts
      exact emUF.empty_notMem (h N hN)
  | _, BoundedFormula.equal s₁ s₂, ts => by
      simp only [BoundedFormula.Realize, em_term_realize, emMk_eq_iff, emTermEq]
      let u₁ := bindTerm s₁ (Sum.elim Empty.elim ts)
      let u₂ := bindTerm s₂ (Sum.elim Empty.elim ts)
      obtain ⟨N₁, hN₁⟩ := exists_common_bound ts
      obtain ⟨N₂, hN₂⟩ := exists_common_bound ![u₁, u₂]
      let M := max N₁ N₂
      have hM₁ : ∀ i, ∀ z ∈ termVars (ts i), -(M : ℤ) ≤ z := fun i z hz => by
        have := hN₁ i z hz; omega
      have hM₂ : ∀ i, ∀ z ∈ termVars (![u₁, u₂] i), -(M : ℤ) ≤ z := fun i z hz => by
        have := hN₂ i z hz; omega
      rw [emFormHolds_iff_at _ ![u₁, u₂] M hM₂, emFormHolds_iff_at _ ts M hM₁]
      have hev : ∀ (s : skLang.Term (Empty ⊕ Fin _)) (g : ℕ → ℕ),
          (bindTerm s (Sum.elim Empty.elim ts)).realize (evalZ g M) =
            s.realize (Sum.elim default (fun i => (ts i).realize (evalZ g M))) := by
        intro s g
        rw [bindTerm_realize]
        congr 1
        ext (e | i)
        · exact Empty.elim e
        · rfl
      exact iff_of_eq (congrArg (· ∈ (emUF : Filter _)) (Set.ext fun (g : {g : ℕ → ℕ // StrictMono
        g}) => by
        change u₁.realize (evalZ g.1 M) = u₂.realize (evalZ g.1 M) ↔
          s₁.realize _ = s₂.realize _
        rw [hev s₁, hev s₂]))
  | _, BoundedFormula.rel SetRel.mem ss, ts => by
      have hrel : BoundedFormula.Realize (M := EM) (BoundedFormula.rel SetRel.mem ss) default
          (fun i => emMk (ts i)) ↔
          emMemTerm (bindTerm (ss 0) (Sum.elim Empty.elim ts))
            (bindTerm (ss 1) (Sum.elim Empty.elim ts)) := by
        simp only [BoundedFormula.Realize, em_term_realize]
        rfl
      rw [hrel, emMemTerm]
      let u₀ := bindTerm (ss 0) (Sum.elim Empty.elim ts)
      let u₁ := bindTerm (ss 1) (Sum.elim Empty.elim ts)
      obtain ⟨N₁, hN₁⟩ := exists_common_bound ts
      obtain ⟨N₂, hN₂⟩ := exists_common_bound ![u₀, u₁]
      let M := max N₁ N₂
      have hM₁ : ∀ i, ∀ z ∈ termVars (ts i), -(M : ℤ) ≤ z := fun i z hz => by
        have := hN₁ i z hz; omega
      have hM₂ : ∀ i, ∀ z ∈ termVars (![u₀, u₁] i), -(M : ℤ) ≤ z := fun i z hz => by
        have := hN₂ i z hz; omega
      rw [emFormHolds_iff_at _ ![u₀, u₁] M hM₂, emFormHolds_iff_at _ ts M hM₁]
      have hev : ∀ (s : skLang.Term (Empty ⊕ Fin _)) (g : ℕ → ℕ),
          (bindTerm s (Sum.elim Empty.elim ts)).realize (evalZ g M) =
            s.realize (Sum.elim default (fun i => (ts i).realize (evalZ g M))) := by
        intro s g
        rw [bindTerm_realize]
        congr 1
        ext (e | i)
        · exact Empty.elim e
        · rfl
      exact iff_of_eq (congrArg (· ∈ (emUF : Filter _)) (Set.ext fun (g : {g : ℕ → ℕ // StrictMono
        g}) => by
        change u₀.realize (evalZ g.1 M) ∈ u₁.realize (evalZ g.1 M) ↔
          (ss 0).realize (Sum.elim default (fun i => (ts i).realize (evalZ g.1 M))) ∈
            (ss 1).realize (Sum.elim default (fun i => (ts i).realize (evalZ g.1 M)))
        rw [hev (ss 0), hev (ss 1)]))
  | _, BoundedFormula.imp φ₁ φ₂, ts => by
      simp only [BoundedFormula.Realize, em_truth]
      obtain ⟨N, hN⟩ := exists_common_bound ts
      rw [emFormHolds_iff_at φ₁ ts N hN, emFormHolds_iff_at φ₂ ts N hN,
        emFormHolds_iff_at (φ₁.imp φ₂) ts N hN]
      let A : Set {g : ℕ → ℕ // StrictMono g} :=
        {g | φ₁.Realize default (fun i => (ts i).realize (evalZ g.1 N))}
      let B : Set {g : ℕ → ℕ // StrictMono g} :=
        {g | φ₂.Realize default (fun i => (ts i).realize (evalZ g.1 N))}
      have hAB : {g : {g : ℕ → ℕ // StrictMono g} |
          (φ₁.imp φ₂).Realize default (fun i => (ts i).realize (evalZ g.1 N))} = Aᶜ ∪ B := by
        ext g
        simp only [BoundedFormula.Realize, Set.mem_ofPred, Set.mem_union, Set.mem_compl_iff,
          A, B, imp_iff_not_or]
      rw [hAB]
      have hu : Aᶜ ∪ B ∈ (emUF : Filter _) ↔ Aᶜ ∈ (emUF : Filter _) ∨ B ∈ (emUF : Filter _) :=
        Ultrafilter.union_mem_iff
      have hc : Aᶜ ∈ (emUF : Filter _) ↔ A ∉ (emUF : Filter _) :=
        Ultrafilter.compl_mem_iff_notMem
      rw [hu, hc, ← imp_iff_not_or]
  | m, BoundedFormula.all φ, ts => by
      simp only [BoundedFormula.Realize]
      constructor
      · intro hall
        obtain ⟨f, hf⟩ := skLang_skolem (∼φ)
        let wit : skLang.Term ℤ := Term.func f ts
        obtain ⟨N, hN⟩ := exists_common_bound ts
        have hN' : ∀ i : Fin (m + 1), ∀ z ∈ termVars ((Fin.snoc ts wit : Fin (m + 1) → skLang.Term
          ℤ) i), -(N : ℤ) ≤ z := by
          refine Fin.lastCases ?_ (fun i => by simpa [Fin.snoc] using hN i)
          simp only [Fin.snoc_last, wit, termVars, Finset.mem_biUnion, Finset.mem_univ, true_and]
          rintro z ⟨i, hz⟩
          exact hN i z hz
        have hsnoc : (fun i : Fin (m + 1) => emMk ((Fin.snoc ts wit : Fin (m + 1) → skLang.Term ℤ)
          i)) =
            Fin.snoc (fun i => emMk (ts i)) (emMk wit) := by
          ext j
          exact Fin.lastCases (by simp [Fin.snoc]) (fun i => by simp [Fin.snoc]) j
        have hphi : EMFormHolds φ (Fin.snoc ts wit) :=
          (em_truth φ (Fin.snoc ts wit)).1 (hsnoc.symm ▸ hall (emMk wit))
        apply (emFormHolds_iff_at (BoundedFormula.all φ) ts N hN).2
        refine Filter.mem_of_superset (hphi N hN') fun g hg => ?_
        by_contra hna
        have hna' : ∃ a : W, ¬ φ.Realize default
            (Fin.snoc (fun i => (ts i).realize (evalZ g.1 N)) a) := not_forall.1 hna
        clear hna
        have hsk := hf (fun i => (ts i).realize (evalZ g.1 N))
          (by simpa only [BoundedFormula.realize_not] using hna')
        simp only [BoundedFormula.realize_not] at hsk
        apply hsk
        have hseq : (fun i : Fin (m + 1) => ((Fin.snoc ts wit : Fin (m + 1) → skLang.Term ℤ)
          i).realize (evalZ g.1 N)) =
            Fin.snoc (fun i => (ts i).realize (evalZ g.1 N))
              (Structure.funMap f (fun i => (ts i).realize (evalZ g.1 N))) := by
          ext j
          exact Fin.lastCases (by simp [Fin.snoc, wit])
            (fun i => by simp [Fin.snoc]) j
        exact hseq ▸ hg
      · intro hall y
        obtain ⟨s, rfl⟩ := Quotient.exists_rep y
        have hsnoc : Fin.snoc (fun i => emMk (ts i)) (emMk s) =
            fun i : Fin (m + 1) => emMk ((Fin.snoc ts s : Fin (m + 1) → skLang.Term ℤ) i) := by
          ext j
          exact Fin.lastCases (by simp [Fin.snoc]) (fun i => by simp [Fin.snoc]) j
        change BoundedFormula.Realize (M := EM) φ default (Fin.snoc (fun i => emMk (ts i)) (emMk s))
        rw [hsnoc, em_truth]
        intro N hN
        have hN0 : ∀ i : Fin m, ∀ z ∈ termVars (ts i), -(N : ℤ) ≤ z := fun i z hz => by
          have hcs : (Fin.snoc ts s : Fin (m + 1) → skLang.Term ℤ) i.castSucc = ts i :=
            @Fin.snoc_castSucc m (fun _ => skLang.Term ℤ) s ts i
          exact hN i.castSucc z (hcs.symm ▸ hz)
        refine Filter.mem_of_superset (hall N hN0) fun g hg => ?_
        have hspec : φ.Realize default
            (Fin.snoc (fun i => (ts i).realize (evalZ g.1 N)) (s.realize (evalZ g.1 N))) :=
          hg (s.realize (evalZ g.1 N))
        have hseq : Fin.snoc (fun i => (ts i).realize (evalZ g.1 N)) (s.realize (evalZ g.1 N)) =
            fun i : Fin (m + 1) =>
              ((Fin.snoc ts s : Fin (m + 1) → skLang.Term ℤ) i).realize (evalZ g.1 N) := by
          funext j
          exact Fin.lastCases (by simp [Fin.snoc]) (fun i => by simp [Fin.snoc]) j
        exact Eq.mp (congrArg (φ.Realize default) hseq) hspec

/-- Full elementary transfer of any `skLang`-sentence from `W = ZFSet.{0}` to `EM : Type`! -/
lemma em_models_of_W (σ : skLang.Sentence) (hW : W ⊨ σ) : EM ⊨ σ := by
  have h : BoundedFormula.Realize (M := EM) σ default (fun i : Fin 0 => emMk (Fin.elim0 i)) := by
    rw [em_truth]
    intro N _
    refine Filter.univ_mem' fun g => ?_
    exact Eq.mp (congrArg₂ (BoundedFormula.Realize (M := W) σ)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _)) hW
  exact Eq.mp (congrArg₂ (BoundedFormula.Realize (M := EM) σ)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)) h

def memEM (x y : EM) : Prop :=
  Structure.RelMap (L := skLang) SetRel.mem ![x, y]

def upshiftEM (a b u : EM) : EM :=
  Structure.funMap (L := skLang) (Sum.inl BaseFunc.up : skLang.Functions 3) ![a, b, u]

/-- Downward shift `z ↦ z - 1` on `EM`. -/
def shiftEM : EM → EM :=
  Quotient.lift (fun t => emMk (t.relabel (fun z : ℤ => z - 1))) fun t₁ t₂ h => by
    apply emMk_eq_iff.2
    have hmap := emFormHolds_mapVars (Term.bdEqual (bvar 0) (bvar 1)) ![t₁, t₂]
      (fun z : ℤ => z - 1) (fun _ _ hab => sub_lt_sub_right hab 1)
    have hfn : (fun i : Fin 2 => (![t₁, t₂] i).relabel (fun z : ℤ => z - 1)) =
        ![t₁.relabel (fun z : ℤ => z - 1), t₂.relabel (fun z : ℤ => z - 1)] := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    change EMFormHolds _ ![t₁.relabel (fun z : ℤ => z - 1), t₂.relabel (fun z : ℤ => z - 1)]
    rw [← hfn]
    exact hmap.2 h

lemma shiftEM_mk (t : skLang.Term ℤ) : shiftEM (emMk t) = emMk (t.relabel (fun z => z - 1)) := rfl

/-- `shiftEM` is an `skLang`-elementary self-embedding of `EM`! -/
lemma shiftEM_elementary {m : ℕ} (φ : skLang.BoundedFormula Empty m) (xs : Fin m → EM) :
    BoundedFormula.Realize (M := EM) φ default (fun i => shiftEM (xs i)) ↔
      BoundedFormula.Realize (M := EM) φ default xs := by
  let ts : Fin m → skLang.Term ℤ := fun i => Quotient.out (xs i)
  have hts : (fun i => emMk (ts i)) = xs := funext fun i => Quotient.out_eq (xs i)
  rw [← hts]
  simp only [shiftEM_mk, em_truth]
  exact emFormHolds_mapVars φ ts (fun z => z - 1) (fun _ _ hab => sub_lt_sub_right hab 1)

lemma shiftEM_mem_iff (x y : EM) : memEM (shiftEM x) (shiftEM y) ↔ memEM x y := by
  exact shiftEM_elementary (memF SetRel.mem (bvar 0) (bvar 1)) ![x, y]

lemma lhom_set_realize_bfml {L : Language.{0, 0}} (ι : setLang →ᴸ L)
    {M : Type} (S : L.Structure M) (S₀ : setLang.Structure M)
    (hmem : ∀ x y : M, @Structure.RelMap L M S 2 (ι.onRelation SetRel.mem) ![x, y] ↔
      @Structure.RelMap setLang M S₀ 2 SetRel.mem ![x, y]) :
    ∀ {α : Type} {m : ℕ} (φ : setLang.BoundedFormula α m) (v : α → M) (xs : Fin m → M),
      @BoundedFormula.Realize L M S α m (ι.onBoundedFormula φ) v xs ↔
        @BoundedFormula.Realize setLang M S₀ α m φ v xs
  | _, _, BoundedFormula.falsum, _, _ => Iff.rfl
  | _, _, BoundedFormula.equal (Term.var _) (Term.var _), _, _ => Iff.rfl
  | _, _, BoundedFormula.equal (Term.func e _) _, _, _ => Empty.elim e
  | _, _, BoundedFormula.equal _ (Term.func e _), _, _ => Empty.elim e
  | _, _, BoundedFormula.rel SetRel.mem ts, v, xs => by
      have ht : ∀ i : Fin 2, @Term.realize L M S _ (Sum.elim v xs) (ι.onTerm (ts i)) =
          @Term.realize setLang M S₀ _ (Sum.elim v xs) (ts i) := fun i => by
        cases ts i with
        | var _ => rfl
        | func e _ => exact Empty.elim e
      change @Structure.RelMap L M S 2 (ι.onRelation SetRel.mem)
          (fun i => @Term.realize L M S _ (Sum.elim v xs) (ι.onTerm (ts i))) ↔
        @Structure.RelMap setLang M S₀ 2 SetRel.mem
          (fun i => @Term.realize setLang M S₀ _ (Sum.elim v xs) (ts i))
      have he1 : (fun i : Fin 2 => @Term.realize L M S _ (Sum.elim v xs) (ι.onTerm (ts i))) =
          ![@Term.realize setLang M S₀ _ (Sum.elim v xs) (ts 0),
            @Term.realize setLang M S₀ _ (Sum.elim v xs) (ts 1)] := by
        funext i; match i with | ⟨0, _⟩ => exact ht 0 | ⟨1, _⟩ => exact ht 1
      have he2 : (fun i : Fin 2 => @Term.realize setLang M S₀ _ (Sum.elim v xs) (ts i)) =
          ![@Term.realize setLang M S₀ _ (Sum.elim v xs) (ts 0),
            @Term.realize setLang M S₀ _ (Sum.elim v xs) (ts 1)] := by
        funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      rw [he1, he2]
      exact hmem _ _
  | _, _, BoundedFormula.imp φ₁ φ₂, v, xs =>
      imp_congr (lhom_set_realize_bfml ι S S₀ hmem φ₁ v xs)
        (lhom_set_realize_bfml ι S S₀ hmem φ₂ v xs)
  | _, _, BoundedFormula.all φ, v, xs =>
      forall_congr' fun x => lhom_set_realize_bfml ι S S₀ hmem φ v (Fin.snoc xs x)

instance emSetS : setLang.Structure EM where
  funMap := fun {_} e _ => Empty.elim e
  RelMap := fun {_} r xs => match r with | SetRel.mem => memEM (xs 0) (xs 1)

lemma em_models_set (σ : setLang.Sentence) (hW : W ⊨ σ) :
    @Sentence.Realize setLang EM emSetS σ := by
  have h1 : BoundedFormula.Realize (M := EM) (setToSk.onBoundedFormula σ) default default :=
    Eq.mp (congrArg₂ (BoundedFormula.Realize (M := EM) (setToSk.onBoundedFormula σ))
      (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      (em_models_of_W (setToSk.onSentence σ) ((setToSk_models σ).2 hW))
  have h2 := (lhom_set_realize_bfml setToSk emSkStructure emSetS (fun _ _ => Iff.rfl)
    σ default default).1 h1
  exact Eq.mp (congrArg₂ (@BoundedFormula.Realize setLang EM emSetS Empty 0 σ)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)) h2

def IsPreordEM (a : EM) : Prop :=
  BoundedFormula.Realize (M := EM)
    (setToSk.onBoundedFormula (isPreordinalF (α := Empty) 0)) default ![a]

lemma isPreordEM_sk (a : EM) :
    IsPreordEM a ↔
      BoundedFormula.Realize (M := EM)
        (setToSk.onBoundedFormula (isPreordinalF (α := Empty) 0)) default ![a] :=
  Iff.rfl

/-- First-order transfer of the upshifting property from `W = ZFSet.{0}` to `EM`. -/
def upshiftSpecSentence : skLang.Sentence :=
  let pre0 : skLang.BoundedFormula Empty 2 :=
    setToSk.onBoundedFormula (isPreordinalF (α := Empty) (k := 2) 0)
  let pre1 : skLang.BoundedFormula Empty 2 :=
    setToSk.onBoundedFormula (isPreordinalF (α := Empty) (k := 2) 1)
  let upT : ∀ {k : ℕ}, Fin k → Fin k → Fin k → skLang.Term (Empty ⊕ Fin k) :=
    fun a b u => Term.func (Sum.inl BaseFunc.up : skLang.Functions 3) ![bvar a, bvar b, bvar u]
  ∀' ∀' ((pre0 ⊓ pre1 ⊓ (∃' memF SetRel.mem (bvar 2) (bvar 0)) ⊓
      memF SetRel.mem (bvar 0) (bvar 1)) ⟹
    (Term.bdEqual (upT 0 1 0) (bvar 1) ⊓
      ∀' ∀' (memF SetRel.mem (bvar 2) (bvar 3) ⇔
        memF SetRel.mem (upT 0 1 2) (upT 0 1 3))))

lemma W_models_upshiftSpec : W ⊨ upshiftSpecSentence := by
  have hpre : ∀ (i : Fin 2) (xs : Fin 2 → W),
      (setToSk.onBoundedFormula (isPreordinalF (α := Empty) (k := 2) i)).Realize default xs ↔
        IsPreordW (xs i) := fun i xs =>
    (setToSk_realize_bfml _ xs).trans (realize_isPreordinalF_W i default xs)
  simp only [upshiftSpecSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual]
  intro a b ⟨⟨⟨ha, hb⟩, z, hz⟩, hab⟩
  have ha' : IsPreordW a := (hpre 0 _).1 ha
  have hb' : IsPreordW b := (hpre 1 _).1 hb
  have hz' : z ∈ a := by exact hz
  have hab' : a ∈ b := by exact hab
  refine ⟨?_, fun u v => ?_⟩
  · change upshiftW a b a = b
    exact upshiftW_self a b
  · change u ∈ v ↔ upshiftW a b u ∈ upshiftW a b v
    exact upshiftW_mem_iff ha' ⟨z, hz'⟩ hb' hab' u v

lemma em_upshift_spec {a b : EM} (ha : IsPreordEM a) (hb : IsPreordEM b)
    (hne : ∃ z : EM, memEM z a) (hab : memEM a b) :
    upshiftEM a b a = b ∧ ∀ u v : EM, memEM u v ↔ memEM (upshiftEM a b u) (upshiftEM a b v) := by
  have hM := em_models_of_W upshiftSpecSentence W_models_upshiftSpec
  simp only [upshiftSpecSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual] at hM
  obtain ⟨z, hz⟩ := hne
  have hpre_eq : ∀ (i : Fin 2) (x y : EM),
      (setToSk.onBoundedFormula (isPreordinalF (α := Empty) (k := 2) i)).Realize default
        (Fin.snoc (Fin.snoc (default : Fin 0 → EM) x) y) ↔
      IsPreordEM (![x, y] i) := by
    intro i x y
    rw [isPreordEM_sk]
    let xs : Fin 2 → EM := Fin.snoc (Fin.snoc (default : Fin 0 → EM) x) y
    have hxs : ![x, y] i = xs i := by match i with | ⟨0, _⟩ => simp [xs, Fin.snoc] | ⟨1, _⟩ => simp
      [xs, Fin.snoc]
    rw [hxs]
    let ts : Fin 2 → skLang.Term ℤ := fun j => Quotient.out (xs j)
    have hts : xs = fun j => emMk (ts j) := funext fun j => (Quotient.out_eq (xs j)).symm
    have hts1 : ![xs i] = fun j : Fin 1 => emMk (![ts i] j) := by
      ext j; rw [Subsingleton.elim j 0]; simp [hts]
    change (setToSk.onBoundedFormula (isPreordinalF (α := Empty) (k := 2) i)).Realize default xs ↔
      (setToSk.onBoundedFormula (isPreordinalF (α := Empty) (k := 1) 0)).Realize default ![xs i]
    rw [hts1, em_truth, hts, em_truth]
    obtain ⟨N, hN⟩ := exists_common_bound ts
    have hN1 : ∀ j : Fin 1, ∀ w ∈ termVars (![ts i] j), -(N : ℤ) ≤ w := fun j => by
      rw [Subsingleton.elim j 0]; exact hN i
    rw [emFormHolds_iff_at _ ts N hN, emFormHolds_iff_at _ ![ts i] N hN1]
    refine iff_of_eq (congrArg (fun A : Set {g : ℕ → ℕ // StrictMono g} => A ∈ (emUF : Filter _))
      (Set.ext fun g => ?_))
    change (setToSk.onBoundedFormula (isPreordinalF (α := Empty) (k := 2) i)).Realize default _ ↔
      (setToSk.onBoundedFormula (isPreordinalF (α := Empty) (k := 1) 0)).Realize default _
    rw [setToSk_realize_bfml, realize_isPreordinalF_W, setToSk_realize_bfml,
      realize_isPreordinalF_W]
    rfl
  have hres := hM a b ⟨⟨⟨(hpre_eq 0 a b).2 ha, (hpre_eq 1 a b).2 hb⟩, z, hz⟩, hab⟩
  refine ⟨?_, fun u v => ?_⟩
  · have h1 := hres.1
    have hl : ∀ ev : Empty → EM,
        (Term.func (L := skLang) (Sum.inl BaseFunc.up) ![bvar 0, bvar 1, bvar 0]).realize
          (Sum.elim ev (Fin.snoc (Fin.snoc (default : Fin 0 → EM) a) b)) = upshiftEM a b a :=
      fun _ => congrArg (Structure.funMap (L := skLang) (Sum.inl BaseFunc.up : skLang.Functions 3))
        (funext fun j => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
    exact (hl _).symm.trans h1
  · have h2 := hres.2 u v
    let xs4 : Fin 4 → EM :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → EM) a) b) u) v
    have hfa : ∀ (ev : Empty → EM) (c : Fin 4) (vc : EM), xs4 c = vc →
        (Term.func (L := skLang) (Sum.inl BaseFunc.up)
          ![bvar (α := Empty) 0, bvar 1, bvar c]).realize (Sum.elim ev xs4) =
        upshiftEM a b vc := by
      intro ev c vc hc
      exact congrArg (Structure.funMap (L := skLang) (Sum.inl BaseFunc.up : skLang.Functions 3))
        (funext fun j => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => exact hc)
    have hrel2 : ∀ (ev : Empty → EM) (s₁ s₂ : skLang.Term (Empty ⊕ Fin 4)) (w₁ w₂ : EM),
        s₁.realize (Sum.elim ev xs4) = w₁ → s₂.realize (Sum.elim ev xs4) = w₂ →
        ((memF SetRel.mem s₁ s₂).Realize ev xs4 ↔ memEM w₁ w₂) :=
      fun _ _ _ _ _ e1 e2 => iff_of_eq (congrArg (Structure.RelMap (L := skLang) SetRel.mem)
        (funext fun j => by match j with | ⟨0, _⟩ => exact e1 | ⟨1, _⟩ => exact e2))
    exact ((hrel2 _ _ _ u v rfl rfl).symm.trans h2).trans
      (hrel2 _ _ _ _ _ (hfa _ 2 u rfl) (hfa _ 3 v rfl))

/-- Successor `x ∪ {x}` in `EM` and its properties transferred from `W`. -/
def isSuccSk : skLang.BoundedFormula Empty 2 :=
  ∀' (memF SetRel.mem (bvar 2) (bvar 1) ⇔
    (memF SetRel.mem (bvar 2) (bvar 0) ⊔ Term.bdEqual (bvar 2) (bvar 0)))

lemma realize_isSuccSk_W (xs : Fin 2 → W) :
    isSuccSk.Realize default xs ↔ ∀ z : W, z ∈ xs 1 ↔ z ∈ xs 0 ∨ z = xs 0 := by
  simp only [isSuccSk, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual]
  exact forall_congr' fun z => Iff.rfl

lemma realize_isSuccSk_EM (xs : Fin 2 → EM) :
    BoundedFormula.Realize (M := EM) isSuccSk default xs ↔
      ∀ z : EM, memEM z (xs 1) ↔ memEM z (xs 0) ∨ z = xs 0 := by
  simp only [isSuccSk, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual]
  exact forall_congr' fun z => Iff.rfl

lemma em_exists_succ (x : EM) :
    ∃ sx : EM, (∀ z : EM, memEM z sx ↔ memEM z x ∨ z = x) ∧
      (IsPreordEM x → IsPreordEM sx) := by
  have h1 : EM ⊨ (∀' ∃' isSuccSk) := by
    apply em_models_of_W
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_ex]
    intro u
    refine ⟨insert u u, (realize_isSuccSk_W _).2 fun z => ?_⟩
    change z ∈ insert u u ↔ z ∈ u ∨ z = u
    simp [or_comm]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex] at h1
  obtain ⟨sx, hsx⟩ := h1 x
  have hsx' : ∀ z : EM, memEM z sx ↔ memEM z x ∨ z = x := (realize_isSuccSk_EM _).1 hsx
  refine ⟨sx, hsx', fun hpx => ?_⟩
  rw [isPreordEM_sk] at hpx ⊢
  let tx := Quotient.out x
  let tsx := Quotient.out sx
  have ex : x = emMk tx := (Quotient.out_eq x).symm
  have esx : sx = emMk tsx := (Quotient.out_eq sx).symm
  have hsucc_holds : EMFormHolds isSuccSk ![tx, tsx] := by
    apply (em_truth isSuccSk ![tx, tsx]).1
    rw [realize_isSuccSk_EM]
    intro z
    change memEM z (emMk tsx) ↔ memEM z (emMk tx) ∨ z = emMk tx
    rw [← ex, ← esx]; exact hsx' z
  have hpx_holds : EMFormHolds (setToSk.onBoundedFormula (isPreordinalF (α := Empty) 0)) ![tx] := by
    apply (em_truth _ ![tx]).1
    convert hpx using 1
    ext i; rw [Subsingleton.elim i 0]; exact ex.symm
  have hpsx_holds : EMFormHolds (setToSk.onBoundedFormula (isPreordinalF (α := Empty) 0)) ![tsx] :=
    by
    obtain ⟨N, hN⟩ := exists_common_bound ![tx, tsx]
    have hNx : ∀ i : Fin 1, ∀ w ∈ termVars (![tx] i), -(N : ℤ) ≤ w := fun i => by
      rw [Subsingleton.elim i 0]; exact hN 0
    have hNsx : ∀ i : Fin 1, ∀ w ∈ termVars (![tsx] i), -(N : ℤ) ≤ w := fun i => by
      rw [Subsingleton.elim i 0]; exact hN 1
    apply (emFormHolds_iff_at _ ![tsx] N hNsx).2
    refine Filter.mem_of_superset (Filter.inter_mem (hpx_holds N hNx) (hsucc_holds N hN)) ?_
    rintro g ⟨hg1, hg2⟩
    have hp1 : IsPreordW (tx.realize (evalZ g.1 N)) :=
      (realize_isPreordinalF_W (k := 1) 0 default ![tx.realize (evalZ g.1 N)]).1
        ((setToBase_realize_bfml _ default _).1 ((baseToSk_realize_bfml _ _).1 hg1))
    have hg2' := (realize_isSuccSk_W _).1 hg2; clear hg2
    have heq : tsx.realize (evalZ g.1 N) = insert (tx.realize (evalZ g.1 N))
        (tx.realize (evalZ g.1 N)) := by
      apply ZFSet.ext
      intro z
      have hz : z ∈ tsx.realize (evalZ g.1 N) ↔
          z ∈ tx.realize (evalZ g.1 N) ∨ z = tx.realize (evalZ g.1 N) := by
        exact hg2' z
      rw [hz, ZFSet.mem_insert_iff, or_comm]
    apply (setToSk_realize_bfml _ _).2
    refine (realize_isPreordinalF_W (α := Empty) (k := 1) 0 default
      (fun i => (![tsx] i).realize (evalZ g.1 N))).2 ?_
    change IsPreordW (tsx.realize (evalZ g.1 N))
    rw [heq]
    exact isPreordW_succ hp1
  have hgoal := (em_truth _ ![tsx]).2 hpsx_holds
  convert hgoal using 1
  ext i; rw [Subsingleton.elim i 0]; exact esx

/-- Indiscernible constant `c_z : EM` for `z : ℤ`. -/
def cEM (z : ℤ) : EM := emMk (Term.var z)

lemma cEM_isPreord (z : ℤ) : IsPreordEM (cEM z) := by
  rw [isPreordEM_sk]
  have h : EMFormHolds (setToSk.onBoundedFormula (isPreordinalF (α := Empty) 0)) ![Term.var z] := by
    intro N _
    refine Filter.univ_mem' fun g => ?_
    apply (setToSk_realize_bfml _ _).2
    apply (realize_isPreordinalF_W (k := 1) 0 default _).2
    exact isPreordW_ofNat _
  exact (em_truth _ ![Term.var z]).2 h

lemma shiftEM_cEM (z : ℤ) : shiftEM (cEM z) = cEM (z - 1) := rfl

lemma cEM_succ_mem {z₁ z₂ : ℤ} (hlt : z₁ < z₂) {s : EM}
    (hs : ∀ w : EM, memEM w s ↔ memEM w (cEM z₁) ∨ w = cEM z₁) :
    memEM s (cEM z₂) := by
  let ts := Quotient.out s
  have es : s = emMk ts := (Quotient.out_eq s).symm
  have hsucc : EMFormHolds isSuccSk ![Term.var z₁, ts] := by
    apply (em_truth isSuccSk ![Term.var z₁, ts]).1
    rw [realize_isSuccSk_EM]
    intro w
    change memEM w (emMk ts) ↔ memEM w (cEM z₁) ∨ w = cEM z₁
    rw [← es]; exact hs w
  rw [es, cEM]
  change emMemTerm ts (Term.var z₂)
  obtain ⟨N, hN⟩ := exists_common_bound ![Term.var z₁, ts, Term.var z₂]
  have h01 : ∀ i : Fin 2, ∀ w ∈ termVars (![Term.var z₁, ts] i), -(N : ℤ) ≤ w := fun i => by
    match i with | ⟨0, _⟩ => exact hN 0 | ⟨1, _⟩ => exact hN 1
  have h12 : ∀ i : Fin 2, ∀ w ∈ termVars (![ts, Term.var z₂] i), -(N : ℤ) ≤ w := fun i => by
    match i with | ⟨0, _⟩ => exact hN 1 | ⟨1, _⟩ => exact hN 2
  rw [emMemTerm, emFormHolds_iff_at _ ![ts, Term.var z₂] N h12]
  refine Filter.mem_of_superset (hsucc N h01) fun g hg => ?_
  have hg' := (realize_isSuccSk_W _).1 hg; clear hg
  have heq : ts.realize (evalZ g.1 N) =
      insert (evalZ g.1 N z₁) (evalZ g.1 N z₁) := by
    apply ZFSet.ext
    intro w
    have hw : w ∈ ts.realize (evalZ g.1 N) ↔ w ∈ evalZ g.1 N z₁ ∨ w = evalZ g.1 N z₁ := by
      exact hg' w
    rw [hw, ZFSet.mem_insert_iff, or_comm]
  change ts.realize (evalZ g.1 N) ∈ evalZ g.1 N z₂
  rw [heq]
  have hz1 : -(N : ℤ) ≤ z₁ := hN 0 z₁ (Finset.mem_singleton_self z₁)
  have hz2 : -(N : ℤ) ≤ z₂ := hN 2 z₂ (Finset.mem_singleton_self z₂)
  have hidx : Int.toNat (z₁ + (N : ℤ)) < Int.toNat (z₂ + (N : ℤ)) := by omega
  have hglt : g.1 (Int.toNat (z₁ + (N : ℤ))) < g.1 (Int.toNat (z₂ + (N : ℤ))) := g.2 hidx
  change ofNatW (2 * g.1 (Int.toNat (z₁ + (N : ℤ))) + 1) ∈
    ofNatW (2 * g.1 (Int.toNat (z₂ + (N : ℤ))))
  exact ofNatW_mem_of_lt (by omega)

/-- Assemble the final `{=, ∈, j}`-structure on `EM : Type` witnessing `main`. -/
theorem oneStep_isSatisfiable :
    (downshiftingStratZFTheory ∪ {oneStepDownshiftingAx}).IsSatisfiable := by
  obtain ⟨alpha, halpha_succ, halpha_pre⟩ := em_exists_succ (cEM 0)
  have halphaP : IsPreordEM alpha := halpha_pre (cEM_isPreord 0)
  let a : EM := shiftEM alpha
  have hsucc0 : BoundedFormula.Realize (M := EM) isSuccSk default ![cEM 0, alpha] :=
    (realize_isSuccSk_EM ![cEM 0, alpha]).2 halpha_succ
  have hsucc_m1 : BoundedFormula.Realize (M := EM) isSuccSk default ![cEM (-1), a] := by
    have h := (shiftEM_elementary isSuccSk ![cEM 0, alpha]).2 hsucc0
    have hfn : (fun i : Fin 2 => shiftEM (![cEM 0, alpha] i)) = ![cEM (-1), a] := by
      ext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    exact hfn ▸ h
  have ha_succ : ∀ w : EM, memEM w a ↔ memEM w (cEM (-1)) ∨ w = cEM (-1) :=
    (realize_isSuccSk_EM ![cEM (-1), a]).1 hsucc_m1
  have haP : IsPreordEM a := by
    rw [isPreordEM_sk]
    have h := (shiftEM_elementary (setToSk.onBoundedFormula (isPreordinalF (α := Empty) 0))
      ![alpha]).2
      ((isPreordEM_sk alpha).1 halphaP)
    have hfn : (fun i : Fin 1 => shiftEM (![alpha] i)) = ![a] := by
      ext i; rw [Subsingleton.elim i 0]; rfl
    exact hfn ▸ h
  have ha_ne : ∃ z : EM, memEM z a := ⟨cEM (-1), (ha_succ (cEM (-1))).2 (Or.inr rfl)⟩
  have ha_mem : memEM a (cEM 0) := cEM_succ_mem (by omega : (-1 : ℤ) < 0) ha_succ
  obtain ⟨hup_self, hup_mem⟩ := em_upshift_spec haP (cEM_isPreord 0) ha_ne ha_mem
  let jFn : EM → EM := fun x => upshiftEM a (cEM 0) (shiftEM x)
  have hj_mem : ∀ x y : EM, memEM x y ↔ memEM (jFn x) (jFn y) :=
    fun x y => (shiftEM_mem_iff x y).symm.trans (hup_mem (shiftEM x) (shiftEM y))
  have hj_alpha : jFn alpha = cEM 0 := hup_self
  let embStruct : embLang.Structure EM :=
    { funMap := fun {_} f xs =>
        match f with
        | EmbFunc.j => jFn (xs 0)
      RelMap := fun {_} r xs =>
        match r with
        | SetRel.mem => memEM (xs 0) (xs 1) }
  have htr_emb : ∀ {m : ℕ} (φ : setLang.BoundedFormula Empty m) (xs : Fin m → EM),
      @BoundedFormula.Realize embLang EM embStruct Empty m
        (setToEmb.onBoundedFormula φ) default xs ↔
        @BoundedFormula.Realize setLang EM emSetS Empty m φ default xs :=
    fun φ xs => lhom_set_realize_bfml setToEmb embStruct emSetS (fun _ _ => Iff.rfl) φ default xs
  have hpre_alpha : @BoundedFormula.Realize embLang EM embStruct Empty 1
      (setToEmb.onBoundedFormula (isPreordinalF 0)) default
      (Fin.snoc (default : Fin 0 → EM) alpha) := by
    rw [htr_emb]
    have hfn : Fin.snoc (default : Fin 0 → EM) alpha = ![alpha] := by
      funext i; match i with | ⟨0, _⟩ => rfl
    rw [hfn]
    exact (lhom_set_realize_bfml setToSk emSkStructure emSetS (fun _ _ => Iff.rfl)
      (isPreordinalF 0) default ![alpha]).1 halphaP
  have hmodels : @Theory.Model embLang EM embStruct
      (downshiftingStratZFTheory ∪ {oneStepDownshiftingAx}) := by
    refine (@Theory.model_iff embLang EM embStruct _).2 fun σ hσ => ?_
    rcases hσ with (⟨τ, hτ, rfl⟩ | hrest) | h1
    · have hm := em_models_set τ (zfSet_models_stratifiedZF τ hτ)
      exact Eq.mp (congrArg₂ (@BoundedFormula.Realize embLang EM embStruct Empty 0
        (setToEmb.onBoundedFormula τ)) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) ((htr_emb τ
        default).2 (Eq.mp (congrArg₂ (@BoundedFormula.Realize setLang EM emSetS Empty 0 τ)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)) hm))
    · rcases hrest with rfl | rfl | rfl
      · have hm := em_models_set preordinalHierarchyAx zfSet_models_preordinalHierarchy
        exact Eq.mp (congrArg₂ (@BoundedFormula.Realize embLang EM embStruct Empty 0
            (setToEmb.onBoundedFormula preordinalHierarchyAx))
          (Subsingleton.elim _ _) (Subsingleton.elim _ _))
          ((htr_emb preordinalHierarchyAx default).2
            (Eq.mp (congrArg₂ (@BoundedFormula.Realize setLang EM emSetS Empty 0
              preordinalHierarchyAx) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) hm))
      · intro x y
        rw [@BoundedFormula.realize_iff embLang EM embStruct]
        exact hj_mem x y
      · change @BoundedFormula.Realize embLang EM embStruct Empty 0
          (∃' (setToEmb.onBoundedFormula (isPreordinalF 0) ⊓
            memF SetRel.mem (jTerm (bvar 0)) (bvar 0))) default default
        rw [@BoundedFormula.realize_ex embLang EM embStruct]
        refine ⟨alpha, (@BoundedFormula.realize_inf embLang EM embStruct _ _ _ _ _ _).2
          ⟨hpre_alpha, ?_⟩⟩
        change memEM (jFn alpha) alpha
        rw [hj_alpha]
        exact (halpha_succ (cEM 0)).2 (Or.inr rfl)
    · rw [Set.mem_singleton_iff.1 h1]
      change @BoundedFormula.Realize embLang EM embStruct Empty 0
        (∃' (setToEmb.onBoundedFormula (isPreordinalF 0) ⊓
          ∀' (memF SetRel.mem (bvar 1) (bvar 0) ⇔
            (memF SetRel.mem (bvar 1) (jTerm (bvar 0)) ⊔
              Term.bdEqual (bvar 1) (jTerm (bvar 0)))))) default default
      rw [@BoundedFormula.realize_ex embLang EM embStruct]
      refine ⟨alpha, (@BoundedFormula.realize_inf embLang EM embStruct _ _ _ _ _ _).2
        ⟨hpre_alpha, fun z => ?_⟩⟩
      rw [@BoundedFormula.realize_iff embLang EM embStruct,
        @BoundedFormula.realize_sup embLang EM embStruct]
      change memEM z alpha ↔ memEM z (jFn alpha) ∨ z = jFn alpha
      rw [hj_alpha]
      exact halpha_succ z
  exact ⟨@Theory.ModelType.of embLang (downshiftingStratZFTheory ∪ {oneStepDownshiftingAx})
    EM embStruct hmodels ⟨alpha⟩⟩

end

end OMA_mo_495057_Proof

theorem OMA.solution : type_of% @OMA.S_mo_495057.main :=
  OMA_mo_495057_Proof.oneStep_isSatisfiable
