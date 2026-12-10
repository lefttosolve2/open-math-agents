import OMAStatements.S_mo_285738
import Mathlib

-- Problem: mo-285738
-- Upstream: https://mathoverflow.net/questions/285738
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_285738

open OMA.S_mo_285738

def extDec {m : Nat} (X Y : StarQuiverRep m) : Decidable (ExtZero X Y) := by
  unfold ExtZero
  let p := ∀ target : (k : Fin m) → Fin (X.dk k) → Fin Y.d0 → Bool,
    ∃ f : Fin X.d0 → Fin Y.d0 → Bool,
      ∃ g : (k : Fin m) → Fin (X.dk k) → Fin (Y.dk k) → Bool,
        ∀ k a b, starDiff X Y ⟨f,g⟩ k a b = target k a b
  have h : p ↔ (∀ target : (k : Fin m) → Fin (X.dk k) → Fin Y.d0 → Bool,
    ∃ t : StarEndoTuple X Y, ∀ k a b, starDiff X Y t k a b = target k a b) := by
    constructor
    · intro h target
      obtain ⟨f,g,hfg⟩ := h target
      exact ⟨⟨f,g⟩,hfg⟩
    · intro h target
      obtain ⟨⟨f,g⟩,hfg⟩ := h target
      exact ⟨f,g,hfg⟩
  letI : Decidable p := by
    dsimp [p]
    infer_instance
  exact decidable_of_iff p h

local instance {m : Nat} (X Y : StarQuiverRep m) : Decidable (ExtZero X Y) := extDec X Y

def ext4 (i j : Fin 12) : Bool :=
  ![![true, true, true, true, true, true, true, true, true, true, true, true], ![true, true, true, true, true, true, true, true, true, true, true, true], ![true, true, true, true, true, true, true, true, true, true, true, true], ![true, true, true, true, true, true, true, true, true, true, true, true], ![false, true, false, false, true, true, true, true, true, false, true, false], ![false, false, true, false, true, true, true, true, false, true, true, false], ![false, false, false, true, true, true, true, false, true, true, true, false], ![false, true, true, false, true, true, true, true, true, true, true, true], ![false, true, false, true, true, true, true, true, true, true, true, true], ![false, false, true, true, true, true, true, true, true, true, true, true], ![false, false, false, false, true, true, true, true, true, true, true, false], ![false, true, true, true, true, true, true, true, true, true, true, true]] i j

theorem ext4_spec (i j : Fin 12) : ExtZero (d4Indecs i) (d4Indecs j) ↔ ext4 i j = true := by
  fin_cases i <;> fin_cases j <;> decide

def ext2 (i j : Fin 3) : Bool := ![![true, true, true], ![true, true, true], ![false, true, true]] i j

theorem ext2_spec (i j : Fin 3) : ExtZero (a2Indecs i) (a2Indecs j) ↔ ext2 i j = true := by
  fin_cases i <;> fin_cases j <;> decide

def tab4 (i : Fin 20) : Fin 4 → Fin 12 :=
  ![![0, 1, 2, 3], ![1, 2, 3, 11], ![1, 2, 7, 11], ![1, 3, 8, 11], ![1, 4, 7, 8], ![1, 7, 8, 11], ![2, 3, 9, 11], ![2, 5, 7, 9], ![2, 7, 9, 11], ![3, 6, 8, 9], ![3, 8, 9, 11], ![4, 5, 6, 10], ![4, 5, 7, 10], ![4, 6, 8, 10], ![4, 7, 8, 10], ![5, 6, 9, 10], ![5, 7, 9, 10], ![6, 8, 9, 10], ![7, 8, 9, 10], ![7, 8, 9, 11]] i

def tab2 (i : Fin 2) : Fin 2 → Fin 3 := ![![0, 1], ![1, 2]] i

theorem tuple_ext {m N : Nat} {indecs : Fin N → StarQuiverRep m}
    {T U : TiltingTuple indecs} (h : T.summand = U.summand) : T = U := by
  cases T
  cases U
  cases h
  rfl

def mk4 (i : Fin 20) : TiltingTuple d4Indecs where
  summand := tab4 i
  strictMono := by
    revert i
    decide
  noSelfExt := by
    simp only [ext4_spec]
    revert i
    decide

def mk2 (i : Fin 2) : TiltingTuple a2Indecs where
  summand := tab2 i
  strictMono := by
    revert i
    decide
  noSelfExt := by
    simp only [ext2_spec]
    revert i
    decide

def good4 (a b c d : Fin 12) : Prop :=
  a < b ∧ b < c ∧ c < d ∧
  ext4 a b = true ∧ ext4 b a = true ∧
  ext4 a c = true ∧ ext4 c a = true ∧
  ext4 a d = true ∧ ext4 d a = true ∧
  ext4 b c = true ∧ ext4 c b = true ∧
  ext4 b d = true ∧ ext4 d b = true ∧
  ext4 c d = true ∧ ext4 d c = true

local instance (a b c d : Fin 12) : Decidable (good4 a b c d) := by
  unfold good4
  infer_instance

theorem classify4 (a b : Fin 12) : ∀ c d : Fin 12,
    good4 a b c d → ∃ i : Fin 20, ∀ k : Fin 4, tab4 i k = ![a,b,c,d] k := by
  fin_cases a <;> fin_cases b <;> decide

theorem surj4 : Function.Surjective mk4 := by
  intro T
  let a := T.summand 0
  let b := T.summand 1
  let c := T.summand 2
  let d := T.summand 3
  have h : good4 a b c d := by
    refine ⟨T.strictMono 0 1 (by decide), T.strictMono 1 2 (by decide),
      T.strictMono 2 3 (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals apply (ext4_spec _ _).mp; apply T.noSelfExt
  obtain ⟨i, hi⟩ := classify4 a b c d h
  refine ⟨i, tuple_ext (funext ?_)⟩
  intro k
  change tab4 i k = T.summand k
  rw [hi]
  fin_cases k <;> rfl

theorem surj2 : Function.Surjective mk2 := by
  intro T
  let a := T.summand 0
  let b := T.summand 1
  have hab : a < b := T.strictMono 0 1 (by decide)
  have hba : ext2 b a = true := (ext2_spec _ _).mp (T.noSelfExt 1 0)
  have h : ∃ i : Fin 2, ∀ k : Fin 2, tab2 i k = ![a,b] k := by
    revert hab hba
    change a < b → ext2 b a = true → _
    have hh : ∀ x y : Fin 3, x < y → ext2 y x = true →
        ∃ i : Fin 2, ∀ k : Fin 2, tab2 i k = ![x,y] k := by decide
    exact hh a b
  obtain ⟨i,hi⟩ := h
  refine ⟨i, tuple_ext (funext ?_)⟩
  intro k
  change tab2 i k = T.summand k
  rw [hi]
  fin_cases k <;> rfl


theorem inj4 : Function.Injective mk4 := by
  intro i j h
  have h' : ∀ k : Fin 4, tab4 i k = tab4 j k := fun k =>
    congrArg (fun T : TiltingTuple d4Indecs => T.summand k) h
  have hh : ∀ i j : Fin 20, (∀ k : Fin 4, tab4 i k = tab4 j k) → i = j := by decide
  exact hh i j h'

theorem inj2 : Function.Injective mk2 := by
  intro i j h
  have h' : ∀ k : Fin 2, tab2 i k = tab2 j k := fun k =>
    congrArg (fun T : TiltingTuple a2Indecs => T.summand k) h
  have hh : ∀ i j : Fin 2, (∀ k : Fin 2, tab2 i k = tab2 j k) → i = j := by decide
  exact hh i j h'

noncomputable def e4 : Fin 20 ≃ TiltingTuple d4Indecs := Equiv.ofBijective mk4 ⟨inj4,surj4⟩
noncomputable def e2 : Fin 2 ≃ TiltingTuple a2Indecs := Equiv.ofBijective mk2 ⟨inj2,surj2⟩

def rel4 (i j : Fin 20) : Bool :=
  (( ![1, 3, 7, 11, 63, 47, 67, 455, 327, 1611, 1099, 1048575, 873983, 943999, 804223, 1017839, 853487, 919407, 787823, 525679] : Fin 20 → Nat) i).testBit j.val

theorem rel4_spec (i j : Fin 20) :
    rel4 i j = true ↔ TiltingLe d4Indecs (mk4 i) (mk4 j) := by
  simp only [TiltingLe, ext4_spec, mk4]
  revert j
  fin_cases i <;> decide

def F4 : BoundedPoset (Fin 20) where
  le i j := rel4 i j = true
  le_refl := by decide
  le_trans := by
    intro i
    fin_cases i <;> decide
  le_antisym := by decide
  top := 0
  bot := 11
  top_isTop := by
    change ∀ i, rel4 i 0 = true
    decide
  bot_isBot := by
    change ∀ i, rel4 11 i = true
    decide

def rel2 (i j : Fin 2) : Bool := decide (j ≤ i)

theorem rel2_spec (i j : Fin 2) :
    rel2 i j = true ↔ TiltingLe a2Indecs (mk2 i) (mk2 j) := by
  simp only [TiltingLe, ext2_spec, mk2]
  revert i j
  decide

def F2 : BoundedPoset (Fin 2) where
  le i j := rel2 i j = true
  le_refl := by decide
  le_trans := by decide
  le_antisym := by decide
  top := 0
  bot := 1
  top_isTop := by
    change ∀ i, rel2 i 0 = true
    decide
  bot_isBot := by
    change ∀ i, rel2 1 i = true
    decide

theorem F4_lower (i : Fin 20) : i ∈ ([1] : List (Fin 20)) ↔
    IsCover F4.toPosetData i F4.top := by
  change i ∈ [1] ↔ rel4 i 0 = true ∧ i ≠ 0 ∧
    ∀ k : Fin 20, rel4 i k = true → rel4 k 0 = true → k = i ∨ k = 0
  revert i
  decide

theorem F4_upper (i : Fin 20) : i ∈ ([12,13,15] : List (Fin 20)) ↔
    IsCover F4.toPosetData F4.bot i := by
  change i ∈ [12,13,15] ↔ rel4 11 i = true ∧ 11 ≠ i ∧
    ∀ k : Fin 20, rel4 11 k = true → rel4 k i = true → k = 11 ∨ k = i
  revert i
  decide

def flip2 (i : Fin 2) : Fin 2 := 1 - i

theorem flip2_anti : IsAntiAut F2.toPosetData flip2 := by
  constructor
  · have h : ∀ i : Fin 2, flip2 (flip2 i) = i := by decide
    exact ⟨fun i j hij => by rw [← h i, ← h j, hij], fun i => ⟨flip2 i, h i⟩⟩
  · change ∀ i j : Fin 2, rel2 i j = true ↔ rel2 (flip2 j) (flip2 i) = true
    decide


theorem swap_bounds {α : Type} (P : BoundedPoset α) {φ : α → α}
    (h : IsAntiAut P.toPosetData φ) : φ P.top = P.bot ∧ φ P.bot = P.top := by
  constructor
  · apply P.le_antisym
    · obtain ⟨x,hx⟩ := h.bijective.2 P.bot
      rw [← hx]
      exact (h.anti x P.top).mp (P.top_isTop x)
    · exact P.bot_isBot _
  · apply P.le_antisym
    · exact P.top_isTop _
    · obtain ⟨x,hx⟩ := h.bijective.2 P.top
      rw [← hx]
      exact (h.anti P.bot x).mp (P.bot_isBot x)

theorem cover_anti {α : Type} (P : PosetData α) {φ : α → α}
    (h : IsAntiAut P φ) (a b : α) :
    IsCover P a b ↔ IsCover P (φ b) (φ a) := by
  constructor
  · rintro ⟨hab, hne, hcov⟩
    refine ⟨(h.anti a b).mp hab, ?_, ?_⟩
    · exact fun hh => hne (h.bijective.1 hh.symm)
    · intro z hbz hza
      obtain ⟨x,rfl⟩ := h.bijective.2 z
      rcases hcov x ((h.anti a x).mpr hza) ((h.anti x b).mpr hbz) with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  · rintro ⟨hba, hne, hcov⟩
    refine ⟨(h.anti a b).mpr hba, ?_, ?_⟩
    · intro hh
      exact hne (congrArg φ hh.symm)
    · intro z haz hzb
      rcases hcov (φ z) ((h.anti z b).mp hzb) ((h.anti a z).mp haz) with hz | hz
      · exact Or.inr (h.bijective.1 hz)
      · exact Or.inl (h.bijective.1 hz)

theorem obstruction {α : Type} (P : BoundedPoset α) (l u : List α)
    (hl : l.Nodup) (hu : u.Nodup)
    (hmeml : ∀ x, x ∈ l ↔ IsCover P.toPosetData x P.top)
    (hmemu : ∀ x, x ∈ u ↔ IsCover P.toPosetData P.bot x)
    (hne : l.length ≠ u.length) :
    ¬ ∃ φ : α → α, IsAntiAut P.toPosetData φ := by
  rintro ⟨φ,hφ⟩
  have hs := (swap_bounds P hφ).1
  have heq (y : α) : y ∈ l.map φ ↔ y ∈ u := by
    obtain ⟨x,rfl⟩ := hφ.bijective.2 y
    constructor
    · intro hy
      obtain ⟨z,hz,hzx⟩ := List.mem_map.mp hy
      have he := hφ.bijective.1 hzx
      subst z
      apply (hmemu _).mpr
      rw [← hs]
      exact (cover_anti P.toPosetData hφ x P.top).mp ((hmeml _).mp hz)
    · intro hy
      apply List.mem_map.mpr
      refine ⟨x, (hmeml _).mpr ?_, rfl⟩
      apply (cover_anti P.toPosetData hφ x P.top).mpr
      rw [hs]
      exact (hmemu _).mp hy
  have hmap := hl.map hφ.bijective.1
  have h1 := (hmap.subperm (fun x hx => (heq x).mp hx)).length_le
  have h2 := (hu.subperm (fun x hx => (heq x).mpr hx)).length_le
  simp only [List.length_map] at h1 h2
  exact hne (Nat.le_antisymm h1 h2)

def liftPoset {α β : Type} (e : β ≃ α) (P : BoundedPoset β) : BoundedPoset α where
  le x y := P.le (e.symm x) (e.symm y)
  le_refl x := P.le_refl (e.symm x)
  le_trans x y z := P.le_trans (e.symm x) (e.symm y) (e.symm z)
  le_antisym x y hxy hyx := e.symm.injective (P.le_antisym _ _ hxy hyx)
  top := e P.top
  bot := e P.bot
  top_isTop := by
    intro x
    change P.le (e.symm x) (e.symm (e P.top))
    rw [e.symm_apply_apply]
    exact P.top_isTop _
  bot_isBot := by
    intro x
    change P.le (e.symm (e P.bot)) (e.symm x)
    rw [e.symm_apply_apply]
    exact P.bot_isBot _

theorem lift_cover {α β : Type} (e : β ≃ α) (P : BoundedPoset β) (x y : β) :
    IsCover (liftPoset e P).toPosetData (e x) (e y) ↔ IsCover P.toPosetData x y := by
  unfold IsCover
  change (P.le (e.symm (e x)) (e.symm (e y)) ∧ e x ≠ e y ∧
      ∀ z, P.le (e.symm (e x)) (e.symm z) → P.le (e.symm z) (e.symm (e y)) →
        z = e x ∨ z = e y) ↔ _
  simp only [e.symm_apply_apply]
  constructor
  · rintro ⟨hxy, hne, hcov⟩
    refine ⟨hxy, fun h => hne (congrArg e h), ?_⟩
    intro z hxz hzy
    have h := hcov (e z) (by simpa using hxz) (by simpa using hzy)
    exact h.elim (fun h => Or.inl (e.injective h)) (fun h => Or.inr (e.injective h))
  · rintro ⟨hxy, hne, hcov⟩
    refine ⟨hxy, fun h => hne (e.injective h), ?_⟩
    intro z hxz hzy
    obtain ⟨i,rfl⟩ := e.surjective z
    have h := hcov i (by simpa using hxz) (by simpa using hzy)
    exact h.elim (fun h => Or.inl (congrArg e h)) (fun h => Or.inr (congrArg e h))

theorem lift_lower {α β : Type} (e : β ≃ α) (P : BoundedPoset β) (l : List β)
    (h : ∀ i, i ∈ l ↔ IsCover P.toPosetData i P.top) (x : α) :
    x ∈ l.map e ↔ IsCover (liftPoset e P).toPosetData x (liftPoset e P).top := by
  obtain ⟨i,rfl⟩ := e.surjective x
  change e i ∈ l.map e ↔ IsCover (liftPoset e P).toPosetData (e i) (e P.top)
  rw [lift_cover, ← h]
  simp [List.mem_map, e.injective.eq_iff]

theorem lift_upper {α β : Type} (e : β ≃ α) (P : BoundedPoset β) (l : List β)
    (h : ∀ i, i ∈ l ↔ IsCover P.toPosetData P.bot i) (x : α) :
    x ∈ l.map e ↔ IsCover (liftPoset e P).toPosetData (liftPoset e P).bot x := by
  obtain ⟨i,rfl⟩ := e.surjective x
  change e i ∈ l.map e ↔ IsCover (liftPoset e P).toPosetData (e P.bot) (e i)
  rw [lift_cover, ← h]
  simp [List.mem_map, e.injective.eq_iff]

theorem lift_anti {α β : Type} (e : β ≃ α) (P : BoundedPoset β)
    {φ : β → β} (h : IsAntiAut P.toPosetData φ) :
    IsAntiAut (liftPoset e P).toPosetData (fun x => e (φ (e.symm x))) := by
  constructor
  · exact e.bijective.comp (h.bijective.comp e.symm.bijective)
  · intro x y
    change P.le (e.symm x) (e.symm y) ↔
      P.le (e.symm (e (φ (e.symm y)))) (e.symm (e (φ (e.symm x))))
    simpa only [e.symm_apply_apply] using h.anti (e.symm x) (e.symm y)

end OMA.Aux_mo_285738

open OMA.S_mo_285738 OMA.Aux_mo_285738 in
theorem OMA.solution : type_of% @OMA.S_mo_285738.main := by
  constructor
  · intro α P l u hl hu hml hmu
    exact ⟨fun φ h => swap_bounds P h, obstruction P l u hl hu hml hmu⟩
  constructor
  · let P := liftPoset e4 F4
    let l : List (Fin 20) := [1]
    let u : List (Fin 20) := [12,13,15]
    have hln : (l.map e4).Nodup := List.Nodup.map e4.injective (by decide)
    have hun : (u.map e4).Nodup := List.Nodup.map e4.injective (by decide)
    have hl := lift_lower e4 F4 l F4_lower
    have hu := lift_upper e4 F4 u F4_upper
    refine ⟨P, ?_, ?_, ?_, ⟨l.map e4, u.map e4, hln, hun, hl, hu, rfl, rfl⟩, ?_⟩
    · intro T U
      obtain ⟨i,rfl⟩ := e4.surjective T
      obtain ⟨j,rfl⟩ := e4.surjective U
      change rel4 (e4.symm (e4 i)) (e4.symm (e4 j)) = true ↔ TiltingLe d4Indecs (mk4 i) (mk4 j)
      rw [e4.symm_apply_apply, e4.symm_apply_apply, rel4_spec]
    · funext k
      fin_cases k <;> rfl
    · funext k
      fin_cases k <;> rfl
    · exact obstruction P _ _ hln hun hl hu (by simp [l,u])
  · let P := liftPoset e2 F2
    let φ : TiltingTuple a2Indecs → TiltingTuple a2Indecs := fun x => e2 (flip2 (e2.symm x))
    refine ⟨P, ?_, ?_, ?_, ?_, ⟨φ, lift_anti e2 F2 flip2_anti, ?_, ?_⟩⟩
    · intro T U
      obtain ⟨i,rfl⟩ := e2.surjective T
      obtain ⟨j,rfl⟩ := e2.surjective U
      change rel2 (e2.symm (e2 i)) (e2.symm (e2 j)) = true ↔ TiltingLe a2Indecs (mk2 i) (mk2 j)
      rw [e2.symm_apply_apply, e2.symm_apply_apply, rel2_spec]
    · funext k
      fin_cases k <;> rfl
    · funext k
      fin_cases k <;> rfl
    · change e2 0 ≠ e2 1
      exact fun h => (by decide : (0 : Fin 2) ≠ 1) (e2.injective h)
    · change e2 (flip2 (e2.symm (e2 0))) = e2 1
      rw [e2.symm_apply_apply]
      rfl
    · change e2 (flip2 (e2.symm (e2 1))) = e2 0
      rw [e2.symm_apply_apply]
      rfl
