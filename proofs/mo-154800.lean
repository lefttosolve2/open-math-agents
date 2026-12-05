import OMAStatements.S_mo_154800
import Mathlib

open OMA.S_mo_154800

private theorem anti {H : Type*} [Order.Frame H] {a b : H}
    (h : a ⊔ (b ⇨ ⊥) = ⊤) : b ≤ a := by
  calc
    b = b ⊓ (a ⊔ (b ⇨ ⊥)) := by rw [h, inf_top_eq]
    _ = (b ⊓ a) ⊔ (b ⊓ (b ⇨ ⊥)) := inf_sup_left ..
    _ ≤ a := by rw [inf_himp, inf_bot_eq, sup_bot_eq]; exact inf_le_right

private theorem roundEq {H : Type*} [Order.Frame H] (a : ℚ → H) (x : ℚ) :
    (⨆ r : {r : ℚ // x < r}, a r) =
    ⨆ y : {y : ℚ // x < y}, (⨆ r : {r : ℚ // y.val < r}, a r) := by
  apply le_antisymm
  · apply iSup_le
    intro r
    obtain ⟨y, hxy, hyr⟩ := exists_between r.property
    exact (le_iSup (fun r : {r : ℚ // y < r} => a r) ⟨r, hyr⟩).trans
      (le_iSup (fun y : {y : ℚ // x < y} => ⨆ r : {r : ℚ // y.val < r}, a r) ⟨y, hxy⟩)
  · exact iSup_le fun y => iSup_le fun r => le_iSup (fun r : {r : ℚ // x < r} => a r) ⟨r, y.property.trans r.property⟩

private theorem regularize {H : Type*} [Order.Frame H] (a : ℚ → H)
    (ha : ∀ p q : ℚ, p < q → a p ⊔ (a q ⇨ ⊥) = ⊤)
    (hb : ∃ x, a x = ⊤) (hc : ∃ x, a x = ⊥) :
    IsCut (fun x => ⨆ r : {r : ℚ // x < r}, a r) := by
  have hm : Antitone a := fun p q h => h.eq_or_lt.elim (fun e => by subst q; rfl) (fun e => anti (ha p q e))
  have hu (x : ℚ) : (⨆ r : {r : ℚ // x < r}, a r) ≤ a x := iSup_le fun r => hm r.property.le
  constructor
  · obtain ⟨x, hx⟩ := hb
    obtain ⟨y, hy⟩ := exists_lt x
    apply top_unique
    rw [← hx]
    exact (le_iSup (fun r : {r : ℚ // y < r} => a r) ⟨x, hy⟩).trans
      (le_iSup (fun z : ℚ => ⨆ r : {r : ℚ // z < r}, a r) y)
  · obtain ⟨x, hx⟩ := hc
    have he := hu x
    rw [hx] at he
    have hzero := le_antisymm he bot_le
    apply top_unique
    simpa [hzero] using (le_iSup (fun x : ℚ => (⨆ r : {r : ℚ // x < r}, a r) ⇨ ⊥) x)
  · exact roundEq a
  · intro p q hpq
    obtain ⟨y, hpy, hyq⟩ := exists_between hpq
    apply top_unique
    rw [← ha y q hyq]
    exact sup_le_sup (le_iSup (fun r : {r : ℚ // p < r} => a r) ⟨y, hpy⟩)
      (himp_le_himp_right (hu q))

private theorem eqtop {H : Type*} [Order.Frame H] (u v : ℚ → H) :
    (⨅ q, (u q ⇨ v q) ⊓ (v q ⇨ u q)) = ⊤ ↔ u = v := by
  simp only [iInf_eq_top, inf_eq_top_iff, himp_eq_top_iff, ← le_antisymm_iff, funext_iff]

theorem OMA.solution : type_of% @OMA.S_mo_154800.main := by
  intro H _
  constructor
  · intro hs u v hu hv hn
    have crisp (a : ℚ → H) (ha : IsCut a) (p : ℚ) : a p = ⊤ ∨ a p = ⊥ := by
      by_cases hp : a p = ⊤
      · exact Or.inl hp
      · right
        rw [ha.rounded p]
        exact le_antisymm (iSup_le fun r => le_of_eq ((hs a ha.located p r r.property).resolve_left hp)) bot_le
    by_contra h
    apply hn
    apply (eqtop u v).2
    funext q
    have hq : u q = ⊤ ↔ v q = ⊤ := by
      constructor
      · intro e; by_contra ne; exact h ⟨q, Or.inl ⟨e, ne⟩⟩
      · intro e; by_contra ne; exact h ⟨q, Or.inr ⟨e, ne⟩⟩
    rcases crisp u hu q with e | e
    · rw [e, hq.mp e]
    rcases crisp v hv q with f | f
    · rw [hq.mpr f, f]
    · rw [e, f]
  · intro hs a ha p q hpq
    by_contra! hn
    obtain ⟨l, hl⟩ := exists_lt p
    obtain ⟨r, hr⟩ := exists_gt q
    let b : ℚ → H := fun x => if x < l then ⊤ else if x < r then a x else ⊥
    let c : ℚ → H := fun x => if x < l then ⊤ else if x < p then a x else ⊥
    have loc (t : ℚ) (x y : ℚ) (hxy : x < y) :
        (if x < l then ⊤ else if x < t then a x else ⊥) ⊔
          ((if y < l then ⊤ else if y < t then a y else ⊥) ⇨ ⊥) = ⊤ := by
      by_cases hx : x < l
      · simp [hx]
      have hy : ¬y < l := fun h => hx (hxy.trans h)
      by_cases hyt : y < t
      · simpa only [if_neg hx, if_neg hy, if_pos hyt, if_pos (hxy.trans hyt)] using ha x y hxy
      · simp [hy, hyt]
    let u : ℚ → H := fun x => ⨆ y : {y : ℚ // x < y}, b y
    let v : ℚ → H := fun x => ⨆ y : {y : ℚ // x < y}, c y
    obtain ⟨k, hk⟩ := exists_lt l
    have hu : IsCut u := regularize b (loc r) ⟨k, by simp [b, hk]⟩ ⟨r, by simp [b, not_lt_of_ge (hl.trans (hpq.trans hr)).le]⟩
    have hv : IsCut v := regularize c (loc p) ⟨k, by simp [c, hk]⟩ ⟨p, by simp [c, hl.le.not_gt]⟩
    have hmono : Antitone a := fun x y h => h.eq_or_lt.elim (fun e => by subst y; rfl) (fun e => anti (ha x y e))
    have hbound (x : ℚ) (hx : p ≤ x) : u x ≤ a p := by
      apply iSup_le
      intro y
      have hpy := hx.trans y.property.le
      simp only [b, if_neg (not_lt_of_ge (hl.le.trans hpy))]
      split
      · exact hmono hpy
      · exact bot_le
    have hvzero (x : ℚ) (hx : p ≤ x) : v x = ⊥ := by
      apply le_antisymm ?_ bot_le
      apply iSup_le
      intro y
      have hpy := hx.trans y.property.le
      simp [c, not_lt_of_ge hpy, not_lt_of_ge (hl.le.trans hpy)]
    have hne : u ≠ v := by
      intro e
      have hle : a q ≤ u p := by
        have hbq : b q = a q := by simp [b, hr, not_lt_of_ge (hl.trans hpq).le]
        rw [← hbq]
        exact le_iSup (fun y : {y : ℚ // p < y} => b y) ⟨q, hpq⟩
      rw [e, hvzero p le_rfl] at hle
      exact hn.2 (le_antisymm hle bot_le)
    obtain ⟨x, hx⟩ := hs u v hu hv (fun e => hne ((eqtop u v).1 e))
    have huv (x : ℚ) : v x ≤ u x := by
      apply iSup_mono
      intro y
      by_cases hyl : y.val < l
      · simp [b, c, hyl]
      by_cases hyp : y.val < p
      · simp [b, c, hyl, hyp, hyp.trans (hpq.trans hr)]
      · simp [c, hyl, hyp]
    rcases hx with ⟨ht, hf⟩ | ⟨ht, hf⟩
    · have hxp : x < p := by
        by_contra! e
        exact hn.1 (top_unique (ht ▸ hbound x e))
      apply hf
      apply top_unique
      rw [← ht]
      apply iSup_le
      intro y
      by_cases hyp : y.val < p
      · have he : b y = c y := by simp [b, c, hyp, hyp.trans (hpq.trans hr)]
        rw [he]
        exact le_iSup (fun z : {z : ℚ // x < z} => c z) y
      · obtain ⟨z, hxz, hzp⟩ := exists_between hxp
        apply le_trans ?_ (le_iSup (fun z : {z : ℚ // x < z} => c z) ⟨z, hxz⟩)
        have hyl : ¬ y.val < l := not_lt_of_ge (hl.le.trans (le_of_not_gt hyp))
        by_cases hzl : z < l
        · simp [c, hzl]
        simp only [b, c, if_neg hyl, if_neg hzl, if_pos hzp]
        split
        · exact hmono (hzp.le.trans (le_of_not_gt hyp))
        · exact bot_le
    · exact hf (top_unique (ht ▸ huv x))
