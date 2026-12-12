import OMAStatements.S_mo_352188
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_352188

theorem idealRel_equiv352 {R : Type} [CommRing R] (I : RingIdeal R) :
    Equivalence (idealRel I) where
  refl x := by
    unfold idealRel
    rw [sub_self]
    exact I.zero_mem
  symm {x y} h := by
    unfold idealRel at *
    have := I.neg_mem h
    rwa [neg_sub] at this
  trans {x y z} h1 h2 := by
    unfold idealRel at *
    have := I.add_mem h1 h2
    rwa [sub_add_sub_cancel] at this

theorem toQuot_eq_iff352 {R : Type} [CommRing R] (I : RingIdeal R) (a b : R) :
    toQuot I a = toQuot I b ↔ I.mem (a - b) := by
  constructor
  · intro h
    have := Quot.eqvGen_exact h
    exact (Equivalence.eqvGen_iff (idealRel_equiv352 I)).1 this
  · intro h
    exact Quot.sound h

theorem toQuot_out352 {R : Type} [CommRing R] (I : RingIdeal R) (q : RingQuot I) :
    toQuot I (Quot.out q) = q :=
  Quot.out_eq q

theorem lim_desc352 {R : Type} [CommRing R] {M : IdealFiltration R}
    (x : InvLimit (filtrInvSystem M)) (a : R) (m : ℕ) :
    ∀ d, toQuot (M.ideal (m + d)) a = x.1 (m + d) → toQuot (M.ideal m) a = x.1 m := by
  intro d
  induction d with
  | zero => exact id
  | succ d ih =>
    intro h
    apply ih
    have h2 : filtrTrans M (m + d) (x.1 (m + d + 1)) = x.1 (m + d) := x.2 (m + d)
    have h' : toQuot (M.ideal (m + d + 1)) a = x.1 (m + d + 1) := h
    rw [← h2, ← h']
    rfl

theorem lim_desc352' {R : Type} [CommRing R] {M : IdealFiltration R}
    (x : InvLimit (filtrInvSystem M)) (a : R) (m m' : ℕ) (hm : m ≤ m')
    (h : toQuot (M.ideal m') a = x.1 m') : toQuot (M.ideal m) a = x.1 m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact lim_desc352 x a m d h

theorem filt_le352 {R : Type} [CommRing R] (M : IdealFiltration R) (m : ℕ) :
    ∀ d x, (M.ideal (m + d)).mem x → (M.ideal m).mem x := by
  intro d
  induction d with
  | zero => intro x h; exact h
  | succ d ih => intro x h; exact ih x (M.antitone _ x h)

theorem filt_le352' {R : Type} [CommRing R] (M : IdealFiltration R) (m m' : ℕ) (hm : m ≤ m')
    (x : R) (h : (M.ideal m').mem x) : (M.ideal m).mem x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact filt_le352 M m d x h

noncomputable def cmapSeq352 {R : Type} [CommRing R] {M I : IdealFiltration R}
    (h : ∀ n, ∃ k, ∀ x, (M.ideal k).mem x → (I.ideal n).mem x)
    (x : InvLimit (filtrInvSystem M)) (n : ℕ) : RingQuot (I.ideal n) :=
  toQuot (I.ideal n) (Quot.out (x.1 (Classical.choose (h n))))

theorem cmap_agree352 {R : Type} [CommRing R] {M I : IdealFiltration R}
    (h : ∀ n, ∃ k, ∀ x, (M.ideal k).mem x → (I.ideal n).mem x)
    (x : InvLimit (filtrInvSystem M)) (n j : ℕ)
    (hj : ∀ x, (M.ideal j).mem x → (I.ideal n).mem x) (a : R)
    (ha : toQuot (M.ideal j) a = x.1 j) : toQuot (I.ideal n) a = cmapSeq352 h x n := by
  unfold cmapSeq352
  set k := Classical.choose (h n) with hk
  have hk' : ∀ x, (M.ideal k).mem x → (I.ideal n).mem x := Classical.choose_spec (h n)
  set b := Quot.out (x.1 (max j k))
  have hb : toQuot (M.ideal (max j k)) b = x.1 (max j k) := toQuot_out352 _ _
  have h1 := lim_desc352' x b j _ (le_max_left _ _) hb
  have h2 := lim_desc352' x b k _ (le_max_right _ _) hb
  have ha' : (M.ideal j).mem (a - b) := by
    rw [← toQuot_eq_iff352, ha, h1]
  have h3 : (M.ideal k).mem (b - Quot.out (x.1 k)) := by
    rw [← toQuot_eq_iff352, h2]
    exact (toQuot_out352 _ _).symm
  rw [toQuot_eq_iff352]
  have := (I.ideal n).add_mem (hj _ ha') (hk' _ h3)
  rwa [sub_add_sub_cancel] at this

noncomputable def cmap352 {R : Type} [CommRing R] {M I : IdealFiltration R}
    (h : ∀ n, ∃ k, ∀ x, (M.ideal k).mem x → (I.ideal n).mem x)
    (x : InvLimit (filtrInvSystem M)) : InvLimit (filtrInvSystem I) :=
  ⟨cmapSeq352 h x, fun n => by
    set k := Classical.choose (h (n + 1))
    have hk' : ∀ x, (M.ideal k).mem x → (I.ideal (n + 1)).mem x := Classical.choose_spec (h (n + 1))
    show filtrTrans I n (toQuot (I.ideal (n + 1)) (Quot.out (x.1 k))) = cmapSeq352 h x n
    apply cmap_agree352 h x n k (fun y hy => I.antitone n y (hk' y hy))
    exact toQuot_out352 _ _⟩

theorem cmap_round352 {R : Type} [CommRing R] {M I : IdealFiltration R}
    (h1 : ∀ n, ∃ k, ∀ x, (M.ideal k).mem x → (I.ideal n).mem x)
    (h2 : ∀ n, ∃ k, ∀ x, (I.ideal k).mem x → (M.ideal n).mem x)
    (x : InvLimit (filtrInvSystem M)) : cmap352 h2 (cmap352 h1 x) = x := by
  apply Subtype.ext
  funext n
  show cmapSeq352 h2 (cmap352 h1 x) n = x.1 n
  set y := cmap352 h1 x
  set k' := Classical.choose (h2 n)
  have hk' : ∀ x, (I.ideal k').mem x → (M.ideal n).mem x := Classical.choose_spec (h2 n)
  set j := Classical.choose (h1 k')
  have hj : ∀ x, (M.ideal j).mem x → (I.ideal k').mem x := Classical.choose_spec (h1 k')
  set a := Quot.out (x.1 (max j n))
  have ha : toQuot (M.ideal (max j n)) a = x.1 (max j n) := toQuot_out352 _ _
  have haj := lim_desc352' x a j _ (le_max_left _ _) ha
  have han := lim_desc352' x a n _ (le_max_right _ _) ha
  have e1 := cmap_agree352 h1 x k' j hj a haj
  have e2 : (I.ideal k').mem (a - Quot.out (y.1 k')) := by
    rw [← toQuot_eq_iff352, e1]
    exact (toQuot_out352 _ _).symm
  show toQuot (M.ideal n) (Quot.out (y.1 k')) = x.1 n
  rw [← han, toQuot_eq_iff352]
  have := (M.ideal n).neg_mem (hk' _ e2)
  rwa [neg_sub] at this

noncomputable def upSeq352 (S : InvSystem) (hs : ∀ n y, ∃ z : S.obj (n + 1), S.trans n z = y)
    (y0 : S.obj 0) : ∀ k, S.obj k
  | 0 => y0
  | k + 1 => Classical.choose (hs k (upSeq352 S hs y0 k))

theorem surj_aux352 : ∀ (n : ℕ) (S : InvSystem),
    (∀ n y, ∃ z : S.obj (n + 1), S.trans n z = y) →
    ∀ y : S.obj n, ∃ x : InvLimit S, invLimProj n x = y := by
  intro n
  induction n with
  | zero =>
    intro S hs y
    refine ⟨⟨upSeq352 S hs y, fun k => ?_⟩, rfl⟩
    exact Classical.choose_spec (hs k (upSeq352 S hs y k))
  | succ n ih =>
    intro S hs y
    let S' : InvSystem := ⟨fun k => S.obj (k + 1), fun k => S.trans (k + 1)⟩
    obtain ⟨x', hx'⟩ := ih S' (fun k z => hs (k + 1) z) y
    let sq : ∀ k, S.obj k := fun k => match k with
      | 0 => S.trans 0 (x'.1 0)
      | k + 1 => x'.1 k
    refine ⟨⟨sq, fun k => ?_⟩, hx'⟩
    cases k with
    | zero => rfl
    | succ k => exact x'.2 k

theorem sol352188 : type_of% @OMA.S_mo_352188.main := by
  have part2 : ∀ (S : InvSystem),
        (∀ n y, ∃ x : InvLimit S, invLimProj n x = y) ↔
        (∀ n y, ∃ z : S.obj (n + 1), S.trans n z = y) := by
    intro S
    constructor
    · intro h n y
      obtain ⟨x, hx⟩ := h n y
      exact ⟨x.1 (n + 1), (x.2 n).trans hx⟩
    · intro h n y
      exact surj_aux352 n S h y
  refine ⟨?_, ⟨part2, ?_⟩, ?_, ?_⟩
  · intro R _ M I hc
    exact ⟨cmap352 hc.1, cmap352 hc.2, fun x => cmap_round352 hc.1 hc.2 x,
      fun y => cmap_round352 hc.2 hc.1 y⟩
  · intro h
    obtain ⟨x, hx⟩ := h true
    have h2 : x.1 0 = false := (x.2 0).symm
    exact Bool.false_ne_true (h2.symm.trans hx)
  · intro A _ M S Φ hφ ht n y
    obtain ⟨x, hx⟩ := (part2 S).2 ht n y
    obtain ⟨x', hx'⟩ := hφ x
    refine ⟨x'.1 n, ?_⟩
    rw [← hx, ← hx']
    rfl
  · intro KA A1 A0 KH H1 H0 _ _ _ _ _ _ iA qA iH qH a b c hqA hb hqH hcomm1 hcomm2
    have hb0 : b 0 = 0 := by
      have := hb 0 0
      rwa [sub_self, sub_self] at this
    constructor
    · intro sqA exH sa sc h
      obtain ⟨y, hy⟩ := sc (qH h)
      obtain ⟨x, rfl⟩ := sqA y
      have hk : qH (h - b x) = 0 := by rw [hqH, ← hcomm2, hy, sub_self]
      obtain ⟨k, hk⟩ := exH _ hk
      obtain ⟨x', rfl⟩ := sa k
      refine ⟨x - (0 - iA x'), ?_⟩
      rw [hb, hb, hb0, hcomm1, hk]
      abel
    · intro exA injH hqi sb hker k
      obtain ⟨x, hx⟩ := sb (iH k)
      have hc0 : c (qA x) = 0 := by rw [hcomm2, hx, hqi]
      obtain ⟨x', hx'0, hx'⟩ := hker _ hc0
      have hq : qA (x - x') = 0 := by rw [hqA, hx', sub_self]
      obtain ⟨k0, hk0⟩ := exA _ hq
      refine ⟨k0, injH _ _ ?_⟩
      rw [← hcomm1, hk0, hb, hx, hx'0, sub_zero]

end OMA.S_mo_352188

theorem OMA.solution : type_of% @OMA.S_mo_352188.main := OMA.S_mo_352188.sol352188
