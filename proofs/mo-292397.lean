import OMAStatements.S_mo_292397
import Mathlib.Tactic

open OMA.S_mo_292397

namespace OMA.P_mo_292397

lemma full {B : StableHomotopyCat} {X Y Z : B.Obj} {f : B.Hom X Y} {g : B.Hom Y Z}
    (h : B.IsCofiberTriangle f g) : HasFullLES B f g :=
  ⟨fun n => B.exact_at_Y n h, fun n => ⟨B.bdry n h, B.exact_at_Z n h, B.exact_at_X n h⟩,
    B.pi0_epi h⟩

lemma transportY {A B C D : AbGroup} {f : AbHom A B} {p : AbHom B C}
    {q : AbHom C D} {g : AbHom B D} (hg : ∀ x, g.toFun x = q.toFun (p.toFun x))
    (he : IsExactAt f p) (hi : IsAbIso q) : IsExactAt f g := by
  rcases hi with ⟨i, hleft, hright⟩
  constructor
  · intro x
    rw [hg, he.1, q.map_zero]
  · intro y hy
    apply he.2
    apply_fun i.toFun at hy
    rw [hg, hleft, ← q.map_zero, hleft] at hy
    exact hy

lemma transportXZ {A B C D : AbGroup} {p : AbHom A B}
    {q : AbHom B C} {g : AbHom A C} {d : AbHom B D} {E : AbGroup}
    {f : AbHom D E} (hg : ∀ x, g.toFun x = q.toFun (p.toFun x))
    (hz : IsExactAt p d) (hx : IsExactAt d f) (hi : IsAbIso q) :
    ∃ δ : AbHom C D, IsExactAt g δ ∧ IsExactAt δ f := by
  rcases hi with ⟨i, hl, hr⟩
  refine ⟨AbHom.comp d i, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x
    change d.toFun (i.toFun (g.toFun x)) = _
    rw [hg, hl, hz.1]
  · intro y hy
    change d.toFun (i.toFun y) = _ at hy
    obtain ⟨x, hx⟩ := hz.2 _ hy
    exact ⟨x, by rw [hg, hx, hr]⟩
  · intro x
    exact hx.1 (i.toFun x)
  · intro x h
    obtain ⟨y, hy⟩ := hx.2 x h
    refine ⟨q.toFun y, ?_⟩
    change d.toFun (i.toFun (q.toFun y)) = x
    rw [hl, hy]

lemma add_zero (G : AbGroup) (x : G.Carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

lemma neg_add (G : AbGroup) (x : G.Carrier) : G.add (G.neg x) x = G.zero := by
  rw [G.add_comm, G.add_neg]

def diff (G : AbGroup) (x y : G.Carrier) : G.Carrier := G.add x (G.neg y)

lemma diff_add (G : AbGroup) (x y : G.Carrier) :
    G.add (diff G x y) y = x := by
  rw [diff, G.add_assoc, neg_add, add_zero]

lemma diff_eq_zero (G : AbGroup) {x y : G.Carrier} (h : x = y) : diff G x y = G.zero := by
  rw [h, diff, G.add_neg]

lemma eq_of_diff (G : AbGroup) {x y : G.Carrier} (h : diff G x y = G.zero) : x = y := by
  have he := diff_add G x y
  rw [h, G.zero_add] at he
  exact he.symm

lemma map_neg {G H : AbGroup} (f : AbHom G H) (x : G.Carrier) :
    f.toFun (G.neg x) = H.neg (f.toFun x) := by
  have h : H.add (f.toFun x) (f.toFun (G.neg x)) = H.zero := by
    rw [← f.map_add, G.add_neg, f.map_zero]
  calc
    f.toFun (G.neg x) = H.add H.zero (f.toFun (G.neg x)) := (H.zero_add _).symm
    _ = H.add (H.add (H.neg (f.toFun x)) (f.toFun x)) (f.toFun (G.neg x)) := by rw [neg_add]
    _ = H.neg (f.toFun x) := by rw [H.add_assoc, h, add_zero]

lemma map_diff {G H : AbGroup} (f : AbHom G H) (x y : G.Carrier) :
    f.toFun (diff G x y) = diff H (f.toFun x) (f.toFun y) := by
  rw [diff, f.map_add, map_neg, diff]

lemma five {A B C D E K : AbGroup} {f : AbHom A B} {p : AbHom B C}
    {q : AbHom C D} {g : AbHom B D} {d : AbHom C E} {δ : AbHom D E} {r : AbHom E K}
    (hg : ∀ x, g.toFun x = q.toFun (p.toFun x))
    (hd : ∀ x, δ.toFun (q.toFun x) = d.toFun x)
    (hfp : IsExactAt f p) (hfg : IsExactAt f g) (hpd : IsExactAt p d)
    (hgδ : IsExactAt g δ) (hdr : IsExactAt d r) (hδr : IsExactAt δ r) :
    IsBijectiveAbHom q := by
  constructor
  · intro x y h
    apply eq_of_diff C
    have hq : q.toFun (diff C x y) = D.zero := by rw [map_diff, diff_eq_zero D h]
    have hk : d.toFun (diff C x y) = E.zero := by rw [← hd, hq, δ.map_zero]
    obtain ⟨b, hb⟩ := hpd.2 _ hk
    obtain ⟨a, ha⟩ := hfg.2 b (by rw [hg, hb, hq])
    rw [← hb, ← ha, hfp.1]
  · intro z
    obtain ⟨c, hc⟩ := hdr.2 _ (hδr.1 z)
    have hk : δ.toFun (diff D z (q.toFun c)) = E.zero := by rw [map_diff, hd, hc, diff_eq_zero E rfl]
    obtain ⟨b, hb⟩ := hgδ.2 _ hk
    refine ⟨C.add (p.toFun b) c, ?_⟩
    rw [q.map_add, ← hg, hb, diff_add]

def back : GradedF2Hom s2Obj suspOmegaS2Obj :=
  ⟨mapSuspToS2.fn, fun n h => ⟨(mapSuspToS2.valid n h).2, (mapSuspToS2.valid n h).1⟩⟩

lemma small_iso (n : Nat) (hn : n < 3) :
    IsAbIso (gradedPiMap n mapSuspToS2) := by
  refine ⟨gradedPiMap n back, ?_, ?_⟩
  all_goals
    intro x
    apply Subtype.ext
    change (x.val && decide (n = 2) && decide (n = 2)) = x.val
    cases hv : x.val with
    | false => rfl
    | true =>
      have ht := x.property hv
      have h2 : n = 2 := by
        first
        | change decide (n ≥ 2) = true at ht
          have := of_decide_eq_true ht
          omega
        | exact of_decide_eq_true ht
      simp [h2]

end OMA.P_mo_292397

open OMA.P_mo_292397

theorem OMA.solution : type_of% @OMA.S_mo_292397.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B F X Y Z f g h
    exact full (F.map_cofiber h)
  · intro A B F hs X Y Z f g h
    exact full (F.map_cofiber (hs h))
  · intro A B F X Y Z Q f g p q k hp he
    have ht := F.map_cofiber hp
    have hg (n : Nat) (x : (B.pi n (F.obj Y)).Carrier) :
        (B.piMap n (F.map g)).toFun x = (B.piMap n (F.map q)).toFun ((B.piMap n (F.map p)).toFun x) := by
      rw [← he, F.map_comp, B.piMap_comp]
    have hY n := fun hi => transportY (hg n) (B.exact_at_Y n ht) hi
    have hXZ n := fun hi => transportXZ (hg (n+1)) (B.exact_at_Z n ht) (B.exact_at_X n ht) hi
    refine ⟨fun hi => ⟨fun n hn => hY n (hi n hn), fun n hn => hXZ n (hi _ hn)⟩, ?_⟩
    intro hi
    refine ⟨fun n => hY n (hi n), fun n => hXZ n (hi _), ?_⟩
    intro z
    obtain ⟨i, _, hr⟩ := hi 0
    obtain ⟨y, hy⟩ := B.pi0_epi ht (i.toFun z)
    exact ⟨y, by rw [hg, hy, hr]⟩
  · intro A B F X Y Z Q f g p q hp he δ hd hY hZ hX n
    have ht := F.map_cofiber hp
    have hg (m : Nat) (x : (B.pi m (F.obj Y)).Carrier) :
        (B.piMap m (F.map g)).toFun x = (B.piMap m (F.map q)).toFun ((B.piMap m (F.map p)).toFun x) := by
      rw [← he, F.map_comp, B.piMap_comp]
    exact five (hg (n+1)) (hd n) (B.exact_at_Y (n+1) ht) (hY (n+1))
      (B.exact_at_Z n ht) (hZ n) (B.exact_at_X n ht) (hX n)
  · have hp : GradedF2Stable.IsCofiberTriangle mapOmegaToPt mapPtToSusp := by
      change GradedF2Cofiber mapOmegaToPt mapPtToSusp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro n; rfl
      · intro n h; cases h
      · intro n h _
        exact ⟨decide_eq_true (Nat.le_of_succ_le_succ (of_decide_eq_true h)), rfl⟩
      · intro n h _
        exact ⟨decide_eq_true (Nat.succ_le_succ (of_decide_eq_true h)), rfl⟩
      · intro h; cases h
    have hg (n : Nat) (y : (gradedPi n ptObj).Carrier) :
        (gradedPiMap n mapPtToS2).toFun y =
        (gradedPiMap n mapSuspToS2).toFun ((gradedPiMap n mapPtToSusp).toFun y) := by
      apply Subtype.ext
      change (y.val && false) = ((y.val && false) && decide (n = 2))
      cases y.val <;> rfl
    refine ⟨fun h => h, Or.inr ⟨rfl, rfl, rfl, fun n => rfl, fun n => rfl⟩, small_iso, ?_, ?_, ?_⟩
    · exact ⟨fun n hn => transportY (hg n) (GradedF2Stable.exact_at_Y n hp) (small_iso n hn),
        fun n hn => transportXZ (hg (n+1)) (GradedF2Stable.exact_at_Z n hp)
          (GradedF2Stable.exact_at_X n hp) (small_iso _ hn)⟩
    · change ¬ IsAbIso (gradedPiMap 3 mapSuspToS2)
      intro h
      obtain ⟨i, hl, hr⟩ := h
      let t : (gradedPi 3 suspOmegaS2Obj).Carrier := ⟨true, fun _ => rfl⟩
      have he : (gradedPiMap 3 mapSuspToS2).toFun t = (gradedPi 3 s2Obj).zero := rfl
      have hf := hl t
      change i.toFun ((gradedPiMap 3 mapSuspToS2).toFun t) = t at hf
      rw [he, i.map_zero] at hf
      exact Bool.noConfusion (congrArg Subtype.val hf)
    · change ∀ δ : AbHom (gradedPi 3 s2Obj) (gradedPi 2 omegaS2Obj),
          ¬ IsExactAt δ (gradedPiMap 2 mapOmegaToPt)
      intro δ h
      let t : (gradedPi 2 omegaS2Obj).Carrier := ⟨true, fun _ => rfl⟩
      obtain ⟨z, hz⟩ := h.2 t rfl
      have hz0 : z = (gradedPi 3 s2Obj).zero := by
        apply Subtype.ext
        cases hv : z.val with
        | false => rfl
        | true => exact False.elim (Bool.noConfusion (z.property hv))
      change δ.toFun z = t at hz
      rw [hz0, δ.map_zero] at hz
      exact Bool.noConfusion (congrArg Subtype.val hz)
