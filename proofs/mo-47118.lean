import OMAStatements.S_mo_47118

open OMA.S_mo_47118 Set

namespace OMA.X_mo_47118

def G : TopGroupoid ℝ (ℝ × Bool) where
  src := Prod.fst
  tgt := Prod.fst
  ident x := (x, false)
  comp g f := (f.1, Bool.xor g.2 f.2)
  inv := id
  src_ident _ := rfl
  tgt_ident _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ h := h.symm
  ident_comp f := by cases f <;> simp
  comp_ident f := by cases f <;> simp
  assoc h g f _ _ := by
    apply Prod.ext
    · rfl
    · cases h.2 <;> cases g.2 <;> cases f.2 <;> rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  inv_comp f := by
    apply Prod.ext
    · rfl
    · change Bool.xor f.2 f.2 = false
      cases f.2 <;> rfl
  comp_inv f := by
    apply Prod.ext
    · rfl
    · change Bool.xor f.2 f.2 = false
      cases f.2 <;> rfl
  continuous_src := continuous_fst
  continuous_tgt := continuous_fst
  continuous_ident := continuous_id.prodMk continuous_const
  continuous_inv := continuous_id
  continuousOn_comp := by
    apply Continuous.continuousOn
    have h : Continuous (fun p : Bool × Bool => Bool.xor p.1 p.2) := continuous_of_discreteTopology
    exact (continuous_fst.comp continuous_snd).prodMk
      (h.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))

def N : TDNormalSubgroupoid G where
  carrier := {g | g.1 = 0 ∨ g.2 = false}
  ident_mem _ := Or.inr rfl
  comp_mem m n hm hn h := by
    change m.1 = n.1 at h
    change n.1 = 0 ∨ Bool.xor m.2 n.2 = false
    by_cases hz : n.1 = 0
    · exact Or.inl hz
    · exact Or.inr (by rw [hm.resolve_left (by rwa [h]), hn.resolve_left hz]; rfl)
  inv_mem _ hn := hn
  totallyDisconnected _ _ := rfl
  normal g n hn h := by
    change n.1 = g.1 at h
    change g.1 = 0 ∨ Bool.xor (Bool.xor g.2 n.2) g.2 = false
    rcases hn with hn | hn
    · exact Or.inl (h.symm.trans hn)
    · exact Or.inr (by rw [hn]; cases g.2 <;> rfl)

noncomputable def label (g : ℝ × Bool) : Bool := if g.1 = 0 then false else g.2

lemma label_compat : ∀ g h, cosetRel G N g h → label g = label h := by
  rintro g _ ⟨n, hn, he, rfl⟩
  change n.1 = g.1 at he
  change (n.1 = 0 ∨ n.2 = false) at hn
  change label g = label (n.1, Bool.xor g.2 n.2)
  by_cases hz : n.1 = 0
  · simp [label, hz, ← he]
  · simp [label, hz, ← he, hn.resolve_left hz]

end OMA.X_mo_47118

open OMA.X_mo_47118

theorem OMA.solution : type_of% @OMA.S_mo_47118.main := by
  refine ⟨ℝ, ℝ × Bool, inferInstance, inferInstance, G, N, ?_⟩
  intro hOpen
  let q : ℝ × Bool → Quot (cosetRel G N) := Quot.mk _
  let U : Set (ℝ × Bool) := Prod.snd ⁻¹' {false}
  have hU : IsOpen U := (isOpen_discrete _).preimage continuous_snd
  let s (x : ℝ) : ℝ × Bool := (x, true)
  have hs : Continuous s := continuous_id.prodMk continuous_const
  have hq : Continuous q := continuous_quot_mk
  have h := ((hOpen U hU).preimage hq).preimage hs
  let labelQ : Quot (cosetRel G N) → Bool := Quot.lift label label_compat
  have he : s ⁻¹' (q ⁻¹' (q '' U)) = ({0} : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨g, hg, he⟩
      have he := congrArg labelQ he
      change label g = label (x, true) at he
      have hg' : g.2 = false := hg
      by_contra hn
      have hx : x ≠ 0 := hn
      simp [label, hx, hg'] at he
    · intro hx
      have hx' : x = 0 := hx
      subst x
      refine ⟨(0, false), rfl, Quot.sound ?_⟩
      exact ⟨(0, true), Or.inl rfl, rfl, rfl⟩
  rw [he] at h
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 h 0 (mem_singleton 0)
  have hp : 0 < ε / 2 := by positivity
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp]
    linarith
  exact hp.ne' (hsub hmem)
