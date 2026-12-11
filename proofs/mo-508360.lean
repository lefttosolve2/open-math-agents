import OMAStatements.S_mo_508360

/-
Crux. For every ladder system L, every family F of real-valued functions on
OmegaOne indexed by OmegaOne, and every c,d in OmegaOne, assume both:
  For every u < v ≤ d and every limit δ ≤ u, there is e < δ such that
  for every e < x ≤ δ, F(v,x) - F(u,x) = F(v,δ) - F(u,δ).
  For every limit γ ≤ d, every limit β < γ and every t < β which is
  either zero or a rung of Lγ, there is k in ℕ with t < Lβ(k) and
  F(γ,β) - F(β,β) - (F(γ,Lβ(k)) - F(β,Lβ(k))) = 1.
Then there exists f : OmegaOne → ℝ such that:
  For every limit δ with c < δ ≤ d, there is e < δ such that for every
  e < x ≤ δ, f(x) - F(d,x) = f(δ) - F(d,δ).
  For every limit β with c < β ≤ d, there is k in ℕ with c < Lβ(k) and
  f(β) - F(β,β) - (f(Lβ(k)) - F(β,Lβ(k))) = 1.
-/

namespace OMA.Nyikos508360
open OMA.S_mo_508360 Set Order

private def start : OmegaOne := ⟨0, Ordinal.omega_pos 1⟩

private theorem start_le (x : OmegaOne) : start ≤ x :=
  show (0 : Ordinal) ≤ x.val from bot_le

private def Agrees (f g : OmegaOne → ℝ) (δ : LimitOrdinal) : Prop :=
  ∃ e : OmegaOne, e < δ.val ∧
    ∀ x : OmegaOne, e < x → x ≤ δ.val → f x - g x = f δ.val - g δ.val

private theorem start_lt (δ : LimitOrdinal) : start < δ.val := by
  refine lt_of_le_of_ne (start_le _) (fun he => δ.property.not_isMin ?_)
  have he' : (0 : Ordinal) = δ.val.val := congrArg Subtype.val he
  rw [← he']
  exact isMin_bot

private theorem Agrees.refl (f : OmegaOne → ℝ) (δ : LimitOrdinal) :
    Agrees f f δ :=
  ⟨start, start_lt δ, fun _ _ _ => by simp⟩

private theorem Agrees.trans {f g h : OmegaOne → ℝ} {δ : LimitOrdinal}
    (hfg : Agrees f g δ) (hgh : Agrees g h δ) : Agrees f h δ := by
  obtain ⟨e, he, h₁⟩ := hfg
  obtain ⟨b, hb, h₂⟩ := hgh
  refine ⟨max e b, max_lt he hb, ?_⟩
  intro x hx hxd
  have h₁' := h₁ x ((le_max_left _ _).trans_lt hx) hxd
  have h₂' := h₂ x ((le_max_right _ _).trans_lt hx) hxd
  linarith

private def RealJolt (f g : OmegaOne → ℝ) (β x : OmegaOne) : Prop :=
  f β - g β - (f x - g x) = 1

private def HasJolt (L : LadderSystem) (f : OmegaOne → ℝ)
    (F : OmegaOne → OmegaOne → ℝ) (β : LimitOrdinal) (c : OmegaOne) : Prop :=
  ∃ k : ℕ, c < L.rung β k ∧ RealJolt f (F β.val) β.val (L.rung β k)

private def PriorAgrees (F : OmegaOne → OmegaOne → ℝ) (d : OmegaOne) : Prop :=
  ∀ v u : OmegaOne, u < v → v ≤ d → ∀ δ : LimitOrdinal, δ.val ≤ u →
    Agrees (F v) (F u) δ

private def HasJolts (L : LadderSystem) (f : OmegaOne → ℝ)
    (F : OmegaOne → OmegaOne → ℝ) (γ : LimitOrdinal) : Prop :=
  ∀ (β : LimitOrdinal) (c : OmegaOne), β.val < γ.val →
    (c = start ∨ c ∈ range (L.rung γ)) → c < β.val → HasJolt L f F β c

private theorem agrees_le {F : OmegaOne → OmegaOne → ℝ} {d u : OmegaOne}
    (hF : PriorAgrees F d) (hu : u ≤ d) (δ : LimitOrdinal) (hδ : δ.val ≤ u) :
    Agrees (F d) (F u) δ := by
  rcases hu.lt_or_eq with h | rfl
  · exact hF d u h le_rfl δ hδ
  · exact Agrees.refl _ _

private theorem Agrees.symm {f g : OmegaOne → ℝ} {δ : LimitOrdinal}
    (hfg : Agrees f g δ) : Agrees g f δ := by
  obtain ⟨e, he, h⟩ := hfg
  exact ⟨e, he, fun x hx hxδ => by linarith [h x hx hxδ]⟩

private theorem limit_or_cover (d : OmegaOne) :
    IsMin d ∨ (∃ b : OmegaOne, b ⋖ d) ∨ IsSuccLimit d.val := by
  by_cases h : IsSuccLimit d.val
  · exact Or.inr (Or.inr h)
  · rcases Order.not_isSuccLimit_iff.mp h with hm | hp
    · exact Or.inl (fun _ hx => hm hx)
    · obtain ⟨b, hb⟩ := Order.not_isSuccPrelimit_iff.mp hp
      exact Or.inr (Or.inl ⟨⟨b, hb.1.trans d.property⟩, hb.1, fun _ hx hy => hb.2 hx hy⟩)

private theorem le_of_lt_cover {b d x : OmegaOne} (hb : b ⋖ d) (hx : x < d) :
    x ≤ b := le_of_not_gt (fun h => hb.2 h hx)

private theorem limit_le_of_le_cover {b d : OmegaOne} (hb : b ⋖ d)
    (δ : LimitOrdinal) (hδ : δ.val ≤ d) : δ.val ≤ b := by
  rcases hδ.lt_or_eq with h | h
  · exact le_of_lt_cover hb h
  · rw [← h] at hb
    have hb' : b.val ⋖ δ.val.val := ⟨hb.1, fun x hbx hxδ =>
      let y : OmegaOne := ⟨x, hxδ.trans δ.val.property⟩
      hb.2 (show b < y from hbx) (show y < δ.val from hxδ)⟩
    exact (Order.not_isSuccPrelimit_iff.mpr ⟨b.val, hb'⟩ δ.property.isSuccPrelimit).elim

private theorem chartBlock (L : LadderSystem) (F : OmegaOne → OmegaOne → ℝ)
    (c d : OmegaOne) (hF : PriorAgrees F d)
    (hJ : ∀ γ : LimitOrdinal, γ.val ≤ d → HasJolts L (F γ.val) F γ) :
    ∃ f : OmegaOne → ℝ,
      (∀ δ : LimitOrdinal, c < δ.val → δ.val ≤ d → Agrees f (F d) δ) ∧
      (∀ β : LimitOrdinal, c < β.val → β.val ≤ d → HasJolt L f F β c) := by
  classical
  revert hF hJ
  refine (wellFounded_lt (α := OmegaOne)).induction
    (C := fun d => PriorAgrees F d →
      (∀ γ : LimitOrdinal, γ.val ≤ d → HasJolts L (F γ.val) F γ) →
      ∃ f : OmegaOne → ℝ,
        (∀ δ : LimitOrdinal, c < δ.val → δ.val ≤ d → Agrees f (F d) δ) ∧
        (∀ β : LimitOrdinal, c < β.val → β.val ≤ d → HasJolt L f F β c)) d ?_
  intro d ih hF hJ
  ·
    by_cases hcd : c < d
    · rcases limit_or_cover d with hd | ⟨b, hb⟩ | hd
      · exact (hcd.not_ge (hd hcd.le)).elim
      · have hbd : b < d := hb.1
        obtain ⟨f, hA, hB⟩ := ih b hbd
          (fun v u huv hv => hF v u huv (hv.trans hbd.le))
          (fun γ hγ => hJ γ (hγ.trans hbd.le))
        have hle := limit_le_of_le_cover hb
        exact ⟨f, fun δ hc hδ => (hA δ hc (hle δ hδ)).trans
          (agrees_le hF hbd.le δ (hle δ hδ)).symm,
          fun β hc hβ => hB β hc (hle β hβ)⟩
      · let γ : LimitOrdinal := ⟨d, hd⟩
        obtain ⟨i, hi⟩ := L.cofinal γ c hcd
        let b := L.rung γ i
        have hbd : b < d := L.below γ i
        obtain ⟨g, hA, hB⟩ := ih b hbd
          (fun v u huv hv => hF v u huv (hv.trans hbd.le))
          (fun η hη => hJ η (hη.trans hbd.le))
        let offset := 1 + g b - F d b
        let f (x : OmegaOne) := if x ≤ b then g x else F d x + offset
        refine ⟨f, ?_, ?_⟩
        · intro δ hc hδ
          by_cases h : δ.val ≤ b
          · obtain ⟨e, he, hE⟩ := (hA δ hc h).trans (agrees_le hF hbd.le δ h).symm
            refine ⟨e, he, fun x hx hxδ => ?_⟩
            simpa [f, h, hxδ.trans h] using hE x hx hxδ
          · refine ⟨b, lt_of_not_ge h, fun x hx _ => ?_⟩
            simp only [f, if_neg hx.not_ge, if_neg h]
            ring
        · intro β hc hβ
          by_cases h : β.val ≤ b
          · obtain ⟨k, hk, hj⟩ := hB β hc h
            exact ⟨k, hk, by simpa [RealJolt, f, h, (L.below β k).le.trans h] using hj⟩
          · rcases hβ.lt_or_eq with hβ | hβ
            · obtain ⟨k, hk, hj⟩ := hJ γ le_rfl β b hβ (Or.inr ⟨i, rfl⟩) (lt_of_not_ge h)
              refine ⟨k, hi.trans hk, ?_⟩
              simp only [RealJolt, f, if_neg h, if_neg hk.not_ge] at *
              linarith
            · refine ⟨i, ?_, ?_⟩
              · have he : β = γ := Subtype.ext hβ
                simpa [he] using hi
              · have he : β = γ := Subtype.ext hβ
                subst β
                change RealJolt f (F d) d b
                simp only [RealJolt, f, if_neg hbd.not_ge, if_pos le_rfl, offset]
                ring
    · exact ⟨F d, fun δ hc hδ => False.elim (hcd (hc.trans_le hδ)),
        fun β hc hβ => False.elim (hcd (hc.trans_le hβ))⟩


private def LowerEdge (L : LadderSystem) (γ : LimitOrdinal) : ℕ → OmegaOne
  | 0 => start
  | n + 1 => L.rung γ n

private theorem rung_le_lowerEdge {L : LadderSystem} {γ : LimitOrdinal}
    {i n : ℕ} (h : i < n) : L.rung γ i ≤ LowerEdge L γ n := by
  cases n with
  | zero => omega
  | succ n => exact (L.increasing γ).monotone (by omega)

private def GoodStage (L : LadderSystem) (F : OmegaOne → OmegaOne → ℝ)
    (d : OmegaOne) (f : OmegaOne → ℝ) : Prop :=
  (∀ u : OmegaOne, u < d → ∀ δ : LimitOrdinal, δ.val ≤ u → Agrees f (F u) δ) ∧
  ∀ hd : IsSuccLimit d.val, HasJolts L f F ⟨d, hd⟩

private theorem constructStage (L : LadderSystem) (F : OmegaOne → OmegaOne → ℝ)
    (d : OmegaOne) (hF : ∀ v u : OmegaOne, u < v → v < d →
      ∀ δ : LimitOrdinal, δ.val ≤ u → Agrees (F v) (F u) δ)
    (hJ : ∀ γ : LimitOrdinal, γ.val < d → HasJolts L (F γ.val) F γ) :
    ∃ f, GoodStage L F d f := by
  classical
  rcases limit_or_cover d with hm | ⟨b, hb⟩ | hd
  · exact ⟨F d, fun u hu => (hu.not_ge (hm hu.le)).elim,
      fun hd => (by
        have he : d = start := le_antisymm (hm (start_le d)) (start_le d)
        exact ((start_lt (⟨d, hd⟩ : LimitOrdinal)).ne he.symm).elim)⟩
  · refine ⟨F b, fun u hu δ hδ => ?_, fun hd => ?_⟩
    · rcases (le_of_lt_cover hb hu).lt_or_eq with h | rfl
      · exact hF b u h hb.1 δ hδ
      · exact Agrees.refl _ _
    · have h := limit_le_of_le_cover hb (⟨d, hd⟩ : LimitOrdinal) le_rfl
      exact (hb.1.not_ge h).elim
  · let γ : LimitOrdinal := ⟨d, hd⟩
    have blocks (n : ℕ) := chartBlock L F (LowerEdge L γ n) (L.rung γ n)
      (fun v u hu hv => hF v u hu (hv.trans_lt (L.below γ n)))
      (fun η hη => hJ η (hη.trans_lt (L.below γ n)))
    choose g hgAgree hgJolt using blocks
    have hex (x : OmegaOne) (hx : x < d) : ∃ n, x ≤ L.rung γ n := by
      obtain ⟨n, hn⟩ := L.cofinal γ x hx
      exact ⟨n, hn.le⟩
    let f (x : OmegaOne) := if hx : x < d then g (Nat.find (hex x hx)) x else 0
    have f_eq {x : OmegaOne} {n : ℕ}
        (hx : LowerEdge L γ n < x) (hn : x ≤ L.rung γ n) : f x = g n x := by
      have hxd : x < d := hn.trans_lt (L.below γ n)
      have hfind : Nat.find (hex x hxd) = n := by
        apply le_antisymm (Nat.find_min' _ hn)
        apply le_of_not_gt
        intro hsmall
        exact (hx.not_ge ((Nat.find_spec (hex x hxd)).trans (rung_le_lowerEdge hsmall)))
      simp [f, hxd, hfind]
    have inBlock (x : OmegaOne) (h0 : start < x) (hx : x < d) :
        ∃ n, LowerEdge L γ n < x ∧ x ≤ L.rung γ n := by
      refine ⟨Nat.find (hex x hx), ?_, Nat.find_spec (hex x hx)⟩
      generalize he : Nat.find (hex x hx) = n
      cases n with
      | zero => exact h0
      | succ m =>
        exact lt_of_not_ge (Nat.find_min (hex x hx) (by omega))
    refine ⟨f, ?_, ?_⟩
    · intro u hu δ hδ
      obtain ⟨n, hlo, hhi⟩ := inBlock δ.val (start_lt δ) (hδ.trans_lt hu)
      have hrel : Agrees (F (L.rung γ n)) (F u) δ := by
        rcases lt_trichotomy (L.rung γ n) u with h | h | h
        · exact (hF u _ h hu δ hhi).symm
        · rw [h]
          exact Agrees.refl _ _
        · exact hF _ u h (L.below γ n) δ hδ
      obtain ⟨e, he, hE⟩ := (hgAgree n δ hlo hhi).trans hrel
      refine ⟨max e (LowerEdge L γ n), max_lt he hlo, fun x hx hxδ => ?_⟩
      rw [f_eq ((le_max_right _ _).trans_lt hx) (hxδ.trans hhi), f_eq hlo hhi]
      exact hE x ((le_max_left _ _).trans_lt hx) hxδ
    · intro hd' β c hβ hc hcb
      obtain ⟨n, hlo, hhi⟩ := inBlock β.val (start_lt β) hβ
      have hc' : c ≤ LowerEdge L γ n := by
        rcases hc with rfl | ⟨i, rfl⟩
        · exact start_le _
        · apply rung_le_lowerEdge
          exact lt_of_not_ge (fun hn => hcb.not_ge (hhi.trans ((L.increasing γ).monotone hn)))
      obtain ⟨k, hk, hj⟩ := hgJolt n β hlo hhi
      refine ⟨k, hc'.trans_lt hk, ?_⟩
      simpa only [RealJolt, f_eq hlo hhi, f_eq hk ((L.below β k).le.trans hhi)] using hj

private noncomputable def extendFamily (d : OmegaOne)
    (g : ∀ x : OmegaOne, x < d → OmegaOne → ℝ) (x : OmegaOne) : OmegaOne → ℝ :=
  if h : x < d then g x h else fun _ => 0

private noncomputable def selectStage (L : LadderSystem) (d : OmegaOne)
    (g : ∀ x : OmegaOne, x < d → OmegaOne → ℝ) : OmegaOne → ℝ := by
  classical
  exact if h : ∃ f, GoodStage L (extendFamily d g) d f then Classical.choose h else fun _ => 0

private noncomputable def realCharts (L : LadderSystem) : OmegaOne → OmegaOne → ℝ :=
  (wellFounded_lt (α := OmegaOne)).fix (selectStage L)

private theorem realCharts_good (L : LadderSystem) (d : OmegaOne) :
    GoodStage L (realCharts L) d (realCharts L d) := by
  classical
  refine (wellFounded_lt (α := OmegaOne)).induction
    (C := fun d => GoodStage L (realCharts L) d (realCharts L d)) d ?_
  intro d ih
  let F := extendFamily d (fun x _ => realCharts L x)
  have hEq (x : OmegaOne) (hx : x < d) : F x = realCharts L x := by
    simp [F, extendFamily, hx]
  have hPrior : ∃ f, GoodStage L F d f := by
    apply constructStage
    · intro v u hu hv δ hδ
      rw [hEq v hv, hEq u (hu.trans hv)]
      exact (ih v hv).1 u hu δ hδ
    · intro γ hγ β c hβ hc hcb
      rw [hEq γ.val hγ]
      obtain ⟨k, hk, hj⟩ := (ih γ.val hγ).2 γ.property β c hβ hc hcb
      exact ⟨k, hk, by simpa only [RealJolt, hEq β.val (hβ.trans hγ)] using hj⟩
  have hs : realCharts L d = Classical.choose hPrior := by
    unfold realCharts
    rw [WellFounded.fix_eq]
    change selectStage L d (fun x _ => realCharts L x) = _
    change (if h : ∃ f, GoodStage L F d f then Classical.choose h else fun _ => 0) = _
    rw [dif_pos hPrior]
  have hg : GoodStage L F d (realCharts L d) := hs.symm ▸ Classical.choose_spec hPrior
  refine ⟨fun u hu δ hδ => ?_, fun hd β c hβ hc hcb => ?_⟩
  · simpa only [hEq u hu] using hg.1 u hu δ hδ
  · obtain ⟨k, hk, hj⟩ := hg.2 hd β c hβ hc hcb
    exact ⟨k, hk, by simpa only [RealJolt, hEq β.val hβ] using hj⟩

private def next (x : OmegaOne) : OmegaOne :=
  ⟨Order.succ x.val, (Cardinal.isSuccLimit_omega 1).succ_lt x.property⟩

private theorem lt_next (x : OmegaOne) : x < next x :=
  Order.lt_succ x.val

private theorem next_le_of_lt {x y : OmegaOne} (h : x < y) : next x ≤ y :=
  Order.succ_le_of_lt (show x.val < y.val from h)

private theorem next_eq_of_cover {x y : OmegaOne} (h : x ⋖ y) : next x = y :=
  le_antisymm (next_le_of_lt h.1) (le_of_not_gt (h.2 (lt_next x)))

private theorem next_lt_limit {x y : OmegaOne} (h : x < y) (hy : IsSuccLimit y.val) :
    next x < y :=
  hy.succ_lt (show x.val < y.val from h)

local instance : OrderTopology LongRayWithZero := ⟨rfl⟩

private abbrev rayIndex (p : LongRayWithZero) : OmegaOne := (ofLex p).1
private abbrev rayCoord (p : LongRayWithZero) : ℝ := (ofLex p).2.val

private theorem point_strictMono : StrictMono ordinalPoint :=
  fun _ _ h => Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

private theorem point_le_iff (x : OmegaOne) (p : LongRayWithZero) :
    ordinalPoint x ≤ p ↔ x ≤ rayIndex p := by
  change toLex (x, (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1)) ≤ toLex (ofLex p) ↔ _
  rw [Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, (ofLex p).2.property.1⟩

private theorem lt_point_iff (p : LongRayWithZero) (x : OmegaOne) :
    p < ordinalPoint x ↔ rayIndex p < x := by
  rw [lt_iff_not_ge, point_le_iff, not_le]

private noncomputable def segment (x : OmegaOne) (p : LongRayWithZero) : Set.Icc (0 : ℝ) 1 :=
  if rayIndex p < x then ⟨0, le_rfl, zero_le_one⟩
  else if x < rayIndex p then ⟨1, zero_le_one, le_rfl⟩
  else ⟨rayCoord p, (ofLex p).2.property.1, (ofLex p).2.property.2.le⟩

private theorem segment_left {x : OmegaOne} {p : LongRayWithZero} (h : rayIndex p < x) :
    (segment x p).val = 0 := by simp [segment, h]

private theorem segment_right {x : OmegaOne} {p : LongRayWithZero} (h : x < rayIndex p) :
    (segment x p).val = 1 := by simp [segment, h, h.not_gt]

private theorem segment_inside {x : OmegaOne} {p : LongRayWithZero} (h : rayIndex p = x) :
    (segment x p).val = rayCoord p := by simp [segment, h]

private theorem segment_continuous (x : OmegaOne) :
    Continuous (fun p => (segment x p).val) := by
  classical
  have hm : Monotone (segment x) := by
    intro p q hpq
    change toLex (ofLex p) ≤ toLex (ofLex q) at hpq
    have h := Prod.Lex.toLex_le_toLex.mp hpq
    have hidx : rayIndex p ≤ rayIndex q := h.elim LT.lt.le (fun h => h.1.le)
    change (segment x p).val ≤ (segment x q).val
    by_cases hp : rayIndex p < x
    · rw [segment_left hp]
      exact (segment x q).property.1
    by_cases hq : x < rayIndex q
    · rw [segment_right hq]
      exact (segment x p).property.2
    have hp' : rayIndex p = x := le_antisymm (hidx.trans (le_of_not_gt hq)) (le_of_not_gt hp)
    have hq' : rayIndex q = x := le_antisymm (le_of_not_gt hq) (hp'.ge.trans hidx)
    rw [segment_inside hp', segment_inside hq']
    rcases h with h | h
    · change rayIndex p < rayIndex q at h
      rw [hp', hq'] at h
      exact (lt_irrefl x h).elim
    · exact h.2
  have hs : Function.Surjective (segment x) := by
    intro r
    by_cases h : r.val < 1
    · let p : LongRayWithZero := toLex (x, ⟨r.val, r.property.1, h⟩)
      exact ⟨p, Subtype.ext (segment_inside (show rayIndex p = x from rfl))⟩
    · have he : (1 : ℝ) = r.val := le_antisymm (le_of_not_gt h) r.property.2
      exact ⟨ordinalPoint (next x), Subtype.ext ((segment_right (lt_next x)).trans he)⟩
  exact continuous_subtype_val.comp (hm.continuous_of_surjective hs)

private def interpolate (f : OmegaOne → ℝ) (p : LongRayWithZero) : ℝ :=
  f (rayIndex p) + rayCoord p * (f (next (rayIndex p)) - f (rayIndex p))

private theorem interpolate_at_point (f : OmegaOne → ℝ) (x : OmegaOne) :
    interpolate f (ordinalPoint x) = f x := by
  change f x + 0 * (f (next x) - f x) = f x
  ring

private theorem interpolate_inside (f : OmegaOne → ℝ) {p : LongRayWithZero} {x : OmegaOne}
    (hx : rayIndex p = x) :
    interpolate f p = f x + (segment x p).val * (f (next x) - f x) := by
  rw [segment_inside hx, interpolate, hx]

private theorem interpolate_continuousAt (f : OmegaOne → ℝ) (p : LongRayWithZero)
    (hLeft : ∀ hd : IsSuccLimit (rayIndex p).val,
      ∃ e : OmegaOne, e < rayIndex p ∧
        ∀ y : OmegaOne, e < y → y ≤ rayIndex p → f y = f (rayIndex p)) :
    ContinuousAt (interpolate f) p := by
  let x := rayIndex p
  have hpx : p < ordinalPoint (next x) := (lt_point_iff _ _).mpr (lt_next x)
  have hseg : Continuous (fun q => f x + (segment x q).val * (f (next x) - f x)) :=
    continuous_const.add ((segment_continuous x).mul continuous_const)
  rcases limit_or_cover x with hmin | ⟨b, hb⟩ | hlim
  · apply hseg.continuousAt.congr
    filter_upwards [Iio_mem_nhds hpx] with q hq
    have hle : rayIndex q ≤ x :=
      le_of_not_gt (fun h => ((lt_point_iff _ _).mp hq).not_ge (next_le_of_lt h))
    exact (interpolate_inside f (le_antisymm hle (hmin hle))).symm
  · have he := next_eq_of_cover hb
    have hcont : Continuous (fun q => f x + (1 - (segment b q).val) * (f b - f x) +
        (segment x q).val * (f (next x) - f x)) :=
      (continuous_const.add ((continuous_const.sub (segment_continuous b)).mul continuous_const)).add
        ((segment_continuous x).mul continuous_const)
    apply hcont.continuousAt.congr
    have hbp := (point_strictMono hb.1).trans_le ((point_le_iff _ _).mpr le_rfl)
    filter_upwards [Ioo_mem_nhds hbp hpx] with q hq
    have hlo := (point_le_iff b q).mp hq.1.le
    have hhi : rayIndex q ≤ x :=
      le_of_not_gt (fun h => ((lt_point_iff _ _).mp hq.2).not_ge (next_le_of_lt h))
    rcases hhi.lt_or_eq with h | h
    · have hqb := le_antisymm (le_of_lt_cover hb h) hlo
      rw [interpolate_inside f hqb, segment_left h, he]
      ring
    · rw [interpolate_inside f h, segment_right (show b < rayIndex q by rw [h]; exact hb.1)]
      ring
  · obtain ⟨e, he, hE⟩ := hLeft hlim
    have hep : ordinalPoint (next e) < p :=
      (point_strictMono (next_lt_limit he hlim)).trans_le ((point_le_iff _ _).mpr le_rfl)
    apply hseg.continuousAt.congr
    filter_upwards [Ioo_mem_nhds hep hpx] with q hq
    have heq : e < rayIndex q := (lt_next e).trans_le ((point_le_iff _ _).mp hq.1.le)
    have hhi : rayIndex q ≤ x :=
      le_of_not_gt (fun h => ((lt_point_iff _ _).mp hq.2).not_ge (next_le_of_lt h))
    rcases hhi.lt_or_eq with h | h
    · rw [segment_left h, interpolate, hE _ heq h.le,
        hE _ (heq.trans (lt_next _)) (next_le_of_lt h)]
      ring
    · exact (interpolate_inside f h).symm

private noncomputable def circleCharts (L : LadderSystem) (d : OmegaOne)
    (p : LongRayWithZero) : OMA.S_mo_508360.Circle :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) (interpolate (realCharts L d) p)

private theorem circleCharts_compatible (L : LadderSystem) : CompatibleArcs (circleCharts L) := by
  intro α β hβα
  let f (x : OmegaOne) := realCharts L α x - realCharts L β x
  have hEq (p : LongRayWithZero) : circleCharts L α p - circleCharts L β p =
      QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) (interpolate f p) := by
    unfold circleCharts
    rw [← map_sub]
    congr 1
    unfold interpolate f
    ring
  simp only [hEq]
  apply (AddCircle.continuous_mk' _).comp_continuousOn
  apply continuousOn_of_forall_continuousAt
  intro p hp
  apply interpolate_continuousAt
  intro hd
  let δ : LimitOrdinal := ⟨rayIndex p, hd⟩
  exact (realCharts_good L α).1 β hβα δ hp.2

private theorem jolt_at_point (L : LadderSystem) {α β x : OmegaOne}
    (hβα : β < α) (hx0 : start < x) (hxβ : x ≤ β)
    (hj : RealJolt (realCharts L α) (realCharts L β) β x) :
    Jolts (circleCharts L) α β (ordinalPoint x) := by
  refine ⟨hβα, point_strictMono hx0, point_strictMono.monotone hxβ, ?_⟩
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))
  simp only [circleCharts, interpolate_at_point]
  change q (realCharts L β x) + (q (realCharts L α β) - q (realCharts L β β)) =
    q (realCharts L α x) + q 1
  rw [← map_sub, ← map_add, ← map_add]
  congr 1
  unfold RealJolt at hj
  linarith

private theorem jolt_above_rungs (L : LadderSystem) (α β : LimitOrdinal) (hβα : β.val < α.val) :
    ∃ k : ℕ, start < L.rung β k ∧
      (∀ i : ℕ, L.rung α i < β.val → L.rung α i < L.rung β k) ∧
      RealJolt (realCharts L α.val) (realCharts L β.val) β.val (L.rung β k) := by
  classical
  have ex : ∃ n : ℕ, β.val ≤ L.rung α n := by
    obtain ⟨i, hi⟩ := L.cofinal α β.val hβα
    exact ⟨i, hi.le⟩
  let n := Nat.find ex
  have hn : β.val ≤ L.rung α n := Nat.find_spec ex
  have hcut : LowerEdge L α n < β.val := by
    dsimp [n]
    generalize he : Nat.find ex = m
    cases m with
    | zero => exact start_lt β
    | succ m => exact lt_of_not_ge (Nat.find_min ex (by omega))
  have hc : LowerEdge L α n = start ∨ LowerEdge L α n ∈ range (L.rung α) := by
    cases n with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr ⟨m, rfl⟩
  obtain ⟨k, hk, hj⟩ := (realCharts_good L α.val).2 α.property β _ hβα hc hcut
  refine ⟨k, (start_le _).trans_lt hk, fun i hi => ?_, hj⟩
  have hin : i < n := lt_of_not_ge (fun h => hi.not_ge (hn.trans ((L.increasing α).monotone h)))
  exact (rung_le_lowerEdge hin).trans_lt hk

private theorem circleCharts_jolts (L : LadderSystem) : NyikosJolts L (circleCharts L) := by
  classical
  constructor
  · intro α _ β hβ
    choose k hk0 hkR hkJ using fun n => jolt_above_rungs L α (β n) (hβ.1 n)
    refine ⟨k, ⟨fun n => (L.below _ _).trans (hβ.1 n), ?_⟩, ?_⟩
    · intro δ hδ
      obtain ⟨i, hi⟩ := L.cofinal α δ hδ
      obtain ⟨N, hN⟩ := hβ.2 (L.rung α i) (L.below α i)
      exact ⟨N, fun n hn => hi.trans (hkR n i (hN n hn))⟩
    · intro n
      exact jolt_at_point L (hβ.1 n) (hk0 n) (L.below _ _).le (hkJ n)
  · intro β γ k _ hlo hhi
    have hγ : γ.val < β.val := hhi.trans_lt (L.below β _)
    obtain ⟨i, hi, hj⟩ := (realCharts_good L β.val).2 β.property γ (L.rung β k)
      hγ (Or.inr ⟨k, rfl⟩) hlo
    exact ⟨ordinalPoint (L.rung γ i), point_strictMono hi, point_strictMono (L.below γ i),
      jolt_at_point L hγ ((start_le _).trans_lt hi) (L.below γ i).le hj⟩

private noncomputable def omegaSquare : OmegaOne := by
  refine ⟨Ordinal.omega0 * Ordinal.omega0, ?_⟩
  change Ordinal.omega0 * Ordinal.omega0 < Ordinal.omega 1
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord, Ordinal.card_mul, Ordinal.card_omega0,
    Cardinal.aleph0_mul_aleph0]
  exact Cardinal.aleph0_lt_aleph_one

private noncomputable def omegaRung (n : ℕ) : OmegaOne :=
  ⟨Ordinal.omega0 * (↑(n + 1) : Ordinal),
    ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono
      (Ordinal.natCast_lt_omega0 (n + 1))).trans omegaSquare.property⟩

private theorem omegaRung_lt_square (n : ℕ) : omegaRung n < omegaSquare :=
  (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (Ordinal.natCast_lt_omega0 (n + 1))

private theorem omegaRung_increasing : StrictMono omegaRung := by
  intro n m h
  apply (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono
  exact_mod_cast Nat.succ_lt_succ h

private theorem omegaRung_cofinal (x : OmegaOne) (hx : x < omegaSquare) :
    ∃ n, x < omegaRung n := by
  have hx' : x.val < Ordinal.omega0 * Ordinal.omega0 := hx
  obtain ⟨t, ht, hxt⟩ :=
    ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp hx'
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ht
  have hn : (n : Ordinal) ≤ (↑(n + 1) : Ordinal) := by exact_mod_cast Nat.le_succ n
  exact ⟨n, hxt.trans_le ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone hn)⟩

private theorem omegaRung_limit (n : ℕ) : IsSuccLimit (omegaRung n).val := by
  change IsSuccLimit (Ordinal.omega0 * (↑n.succ : Ordinal))
  rw [Ordinal.natCast_succ, Ordinal.mul_succ]
  exact (Ordinal.isNormal_add_right _).map_isSuccLimit Ordinal.isSuccLimit_omega0

private theorem isLimitOfLimits_of_square {α : LimitOrdinal} (h : α.val = omegaSquare) :
    IsLimitOfLimits α := by
  intro x hx
  obtain ⟨n, hn⟩ := omegaRung_cofinal x (h ▸ hx)
  have hbelow := omegaRung_lt_square n
  rw [← h] at hbelow
  exact ⟨⟨omegaRung n, omegaRung_limit n⟩, hn, hbelow⟩

private noncomputable def normalizedRung (L : LadderSystem) (α : LimitOrdinal) (n : ℕ) : OmegaOne := by
  classical
  exact if α.val = omegaSquare then omegaRung n
    else if IsLimitOfLimits α then L.rung α n else next (L.rung α n)

private noncomputable def normalize (L : LadderSystem) : LadderSystem where
  rung := normalizedRung L
  increasing := by
    classical
    intro α n m h
    by_cases he : α.val = omegaSquare
    · simpa only [normalizedRung, if_pos he] using omegaRung_increasing h
    by_cases hl : IsLimitOfLimits α
    · simpa only [normalizedRung, if_neg he, if_pos hl] using L.increasing α h
    simp only [normalizedRung, if_neg he, if_neg hl]
    exact Order.succ_lt_succ (show (L.rung α n).val < (L.rung α m).val from L.increasing α h)
  below := by
    classical
    intro α n
    by_cases he : α.val = omegaSquare
    · rw [normalizedRung, if_pos he, he]
      exact omegaRung_lt_square n
    by_cases hl : IsLimitOfLimits α
    · simpa only [normalizedRung, if_neg he, if_pos hl] using L.below α n
    simpa only [normalizedRung, if_neg he, if_neg hl] using next_lt_limit (L.below α n) α.property
  cofinal := by
    classical
    intro α x hx
    by_cases he : α.val = omegaSquare
    · simpa only [normalizedRung, if_pos he] using omegaRung_cofinal x (he ▸ hx)
    obtain ⟨n, hn⟩ := L.cofinal α x hx
    refine ⟨n, ?_⟩
    by_cases hl : IsLimitOfLimits α
    · simpa only [normalizedRung, if_neg he, if_pos hl] using hn
    simpa only [normalizedRung, if_neg he, if_neg hl] using hn.trans (lt_next (L.rung α n))

private theorem normalize_conventions (L : LadderSystem) : NyikosLadderConventions (normalize L) := by
  classical
  constructor
  · intro α n he
    have h : α.val = omegaSquare := Subtype.ext he
    change (normalizedRung L α n).val = _
    rw [normalizedRung, if_pos h]
    rfl
  · intro α n hn
    have he : α.val ≠ omegaSquare := fun h => hn (isLimitOfLimits_of_square h)
    change ∃ β : Ordinal, (normalizedRung L α n).val = Order.succ β
    exact ⟨(L.rung α n).val, by rw [normalizedRung, if_neg he, if_neg hn]; rfl⟩

private def tailLimits : Set OmegaOne := {x | omegaSquare < x ∧ IsSuccLimit x.val}

private theorem tailLimits_club : IsClub tailLimits := by
  constructor
  · intro s hs hne _ x hsup
    obtain ⟨y, hy⟩ := hne
    refine ⟨(hs hy).1.trans_le (hsup.1 hy), ?_⟩
    rcases limit_or_cover x with hm | ⟨b, hb⟩ | hl
    · have hxy : x = y := le_antisymm (hm (hsup.1 hy)) (hsup.1 hy)
      exact hxy.symm ▸ (hs hy).2
    · by_cases hx : x ∈ s
      · exact (hs hx).2
      · have hub : b ∈ upperBounds s := fun z hz =>
          le_of_lt_cover hb ((hsup.1 hz).lt_of_ne (fun h => hx (h ▸ hz)))
        exact (hb.1.not_ge (hsup.2 hub)).elim
    · exact hl
  · intro x
    let b := max x (next omegaSquare)
    have hb : b.val < Ordinal.omega 1 := b.property
    have hsum : b.val + Ordinal.omega0 < Ordinal.omega 1 := by
      rw [← Cardinal.ord_aleph, Cardinal.lt_ord, Ordinal.card_add, Ordinal.card_omega0]
      rw [← Cardinal.ord_aleph, Cardinal.lt_ord] at hb
      exact Cardinal.add_lt_of_lt Cardinal.aleph0_lt_aleph_one.le hb Cardinal.aleph0_lt_aleph_one
    let y : OmegaOne := ⟨b.val + Ordinal.omega0, hsum⟩
    have hby : b ≤ y := by
      change b.val ≤ b.val + Ordinal.omega0
      simpa only [add_zero] using (Ordinal.isNormal_add_right b.val).monotone Ordinal.omega0_pos.le
    refine ⟨y, ⟨(lt_next omegaSquare).trans_le ((le_max_right _ _).trans hby), ?_⟩,
      (le_max_left _ _).trans hby⟩
    exact (Ordinal.isNormal_add_right _).map_isSuccLimit Ordinal.isSuccLimit_omega0

private theorem omegaOne_cof_ne : Order.cof OmegaOne ≠ Cardinal.aleph0 := by
  rw [← Ordinal.cof_type, Ordinal.type_lt_Iio, Ordinal.lift_omega, Ordinal.lift_one, Cardinal.cof_omega_one]
  exact Cardinal.aleph0_lt_aleph_one.ne'

private theorem normalize_guesses (L : LadderSystem) (hL : GuessesClubs L) :
    GuessesClubs (normalize L) := by
  classical
  intro C hC
  obtain ⟨α, hα⟩ := hL (C ∩ tailLimits) (IsClub.inter omegaOne_cof_ne hC tailLimits_club)
  have hLims : IsLimitOfLimits α := by
    intro x hx
    obtain ⟨n, hn⟩ := L.cofinal α x hx
    have hmem : L.rung α n ∈ C ∩ tailLimits := hα (mem_range_self n)
    exact ⟨⟨L.rung α n, hmem.2.2⟩, hn, L.below α n⟩
  have he : α.val ≠ omegaSquare := by
    intro h
    have hmem : L.rung α 0 ∈ C ∩ tailLimits := hα (mem_range_self 0)
    have hlt : omegaSquare < L.rung α 0 := hmem.2.1
    rw [← h] at hlt
    exact hlt.not_ge (L.below α 0).le
  refine ⟨α, ?_⟩
  rintro _ ⟨n, rfl⟩
  change normalizedRung L α n ∈ C
  rw [normalizedRung, if_neg he, if_pos hLims]
  exact (hα (mem_range_self n)).1

theorem construction (h : ∃ L : LadderSystem, GuessesClubs L) :
    ∃ (L : LadderSystem) (a : OmegaOne → LongRayWithZero → OMA.S_mo_508360.Circle),
      GuessesClubs L ∧ NyikosLadderConventions L ∧ CompatibleArcs a ∧ NyikosJolts L a := by
  obtain ⟨L, hL⟩ := h
  exact ⟨normalize L, circleCharts (normalize L), normalize_guesses L hL, normalize_conventions L,
    circleCharts_compatible _, circleCharts_jolts _⟩
end OMA.Nyikos508360

theorem OMA.solution : type_of% @OMA.S_mo_508360.main := by
  exact OMA.Nyikos508360.construction
