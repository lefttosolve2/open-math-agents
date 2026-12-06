import OMAStatements.S_mo_483588
import Mathlib

namespace OMA.X_mo_483588

open MeasureTheory

/-- Letters of the free group on two generators. -/
abbrev Lt := Fin 2 × Bool
abbrev G := FreeGroup (Fin 2)
/-- Vertices: tree vertices `(g, none)`, darts `(g, some (false, l))`,
gadgets `(g, some (true, l))`. -/
abbrev V := G × Option (Bool × Lt)

def inv (l : Lt) : Lt := (l.1, !l.2)
def L (l : Lt) : G := FreeGroup.mk [l]

theorem L_inv (l : Lt) : L (inv l) = (L l)⁻¹ := by
  simp [L, inv, FreeGroup.inv_mk, FreeGroup.invRev]

theorem L_ne_one (l : Lt) : L l ≠ 1 := by
  intro h
  have h2 := congrArg FreeGroup.toWord h
  simp [L, FreeGroup.toWord_mk, FreeGroup.toWord_one] at h2

theorem L_mul_ne (l : Lt) (g : G) : L l * g ≠ g := by
  intro h
  exact L_ne_one l (by simpa using h)

theorem inv_ne (l : Lt) : inv l ≠ l := by
  rcases l with ⟨x, b⟩
  cases b <;> simp [inv]

theorem L_inv_mul (l : Lt) (g : G) : L (inv l) * (L l * g) = g := by
  rw [L_inv, inv_mul_cancel_left]

/-- The generating relation of the graph. -/
def rel : V → V → Prop
  | (g, none), (h, none) => ∃ l, h = L l * g
  | (g, some (false, l)), (h, some (false, l')) =>
      (h = g ∧ l ≠ l') ∨ (h = L l * g ∧ l' = inv l)
  | (g, some (false, l)), (h, none) => h = L l * g
  | (g, some (true, l)), (h, none) => h = g ∨ h = L l * g
  | (g, some (true, l)), (h, some (false, l')) =>
      (h = g ∧ l' = l) ∨ (h = L l * g ∧ l' = inv l)
  | _, _ => False

def Gr : SimpleGraph V := SimpleGraph.fromRel rel

theorem adj_of_rel {a b : V} (hne : a ≠ b) (h : rel a b) : Gr.Adj a b := by
  rw [Gr, SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl h⟩

theorem rel_mul (k : G) (g h : G) (s t : Option (Bool × Lt)) :
    rel (g * k, s) (h * k, t) ↔ rel (g, s) (h, t) := by
  rcases s with _ | ⟨b, l⟩ <;> rcases t with _ | ⟨b', l'⟩
  · simp [rel, ← mul_assoc]
  · simp [rel]
  · cases b <;> simp [rel, ← mul_assoc]
  · cases b <;> cases b' <;> simp [rel, ← mul_assoc]

/-- Right multiplication is an automorphism. -/
def rho (k : G) : Gr ≃g Gr where
  toEquiv := (Equiv.mulRight k).prodCongr (Equiv.refl _)
  map_rel_iff' := by
    rintro ⟨g, s⟩ ⟨h, t⟩
    simp only [Gr, SimpleGraph.fromRel_adj, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.coe_mulRight, Equiv.refl_apply, rel_mul, ne_eq, Prod.mk.injEq, mul_left_inj]

theorem rho_apply (k g : G) (s : Option (Bool × Lt)) : rho k (g, s) = (g * k, s) := rfl

/-! ### The direction field and the colouring -/

def dir (g : G) : Lt :=
  match g.toWord with
  | [] => (0, true)
  | l :: _ => inv l

theorem toWord_L_mul (l : Lt) (g : G) :
    (L l * g).toWord = FreeGroup.reduce (l :: g.toWord) := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := g)]
  rw [L, FreeGroup.mul_mk, FreeGroup.toWord_mk]
  rfl

theorem dir_or (g : G) (l : Lt) : dir g = l ∨ dir (L l * g) = inv l := by
  unfold dir
  rw [toWord_L_mul, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  generalize g.toWord = w
  rcases w with _ | ⟨m, tl⟩
  · right; rfl
  · by_cases hc : l.1 = m.1 ∧ l.2 = !m.2
    · left
      rcases l with ⟨x, b⟩
      rcases m with ⟨y, c⟩
      simp only at hc
      simp [inv, hc.1, hc.2]
    · right
      simp [hc]

def phi : G →* Multiplicative (ZMod 4) :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ZMod 4))

def ph (g : G) : ZMod 4 := Multiplicative.toAdd (phi g)

def phL (l : Lt) : ZMod 4 := if l.2 then 1 else 3

theorem ph_L_mul (l : Lt) (g : G) : ph (L l * g) = phL l + ph g := by
  rcases l with ⟨x, b⟩
  cases b
  · have hL : L (x, false) = (FreeGroup.of x)⁻¹ := rfl
    have h3 : (-1 : ZMod 4) = 3 := by decide
    simp [ph, phL, hL, phi, h3]
  · have hL : L (x, true) = FreeGroup.of x := rfl
    simp [ph, phL, hL, phi]

def f (l d : Lt) : ZMod 4 :=
  if l = d then 0 else if l = inv d then 2 else if l.2 then 3 else 1

def pick (x y : ZMod 4) : ZMod 4 :=
  if 1 ≠ x ∧ 1 ≠ y then 1 else if 2 ≠ x ∧ 2 ≠ y then 2 else 3

def P (l d d' : Lt) : ZMod 4 :=
  if d = l then pick (phL l) (phL l + f (inv l) d') else pick (phL l) (f l d)

theorem phL_ne : ∀ l : Lt, phL l ≠ 0 := by decide

theorem f_inj : ∀ l l' d : Lt, l ≠ l' → f l d ≠ f l' d := by decide

theorem f_ne : ∀ l d : Lt, f l d ≠ phL l := by decide

theorem f_cross : ∀ l d d' : Lt, (d = l ∨ d' = inv l) → f l d ≠ phL l + f (inv l) d' := by
  decide

theorem P_ok : ∀ l d d' : Lt, (d = l ∨ d' = inv l) →
    P l d d' ≠ 0 ∧ P l d d' ≠ phL l ∧ P l d d' ≠ f l d ∧ P l d d' ≠ phL l + f (inv l) d' := by
  decide

def col : V → ZMod 4
  | (g, none) => ph g
  | (g, some (false, l)) => ph g + f l (dir g)
  | (g, some (true, l)) => ph g + P l (dir g) (dir (L l * g))

theorem col_ne : ∀ a b : V, rel a b → col a ≠ col b := by
  rintro ⟨g, s⟩ ⟨h, t⟩ hr
  rcases s with _ | ⟨b, l⟩ <;> rcases t with _ | ⟨b', l'⟩
  · obtain ⟨l, rfl⟩ := hr
    simp only [col, ph_L_mul]
    intro heq
    exact phL_ne l (by linear_combination -heq)
  · exact hr.elim
  · cases b
    · have hr' : h = L l * g := hr
      subst hr'
      simp only [col, ph_L_mul]
      intro heq
      exact f_ne l (dir g) (by linear_combination heq)
    · have hr' : h = g ∨ h = L l * g := hr
      have hP := P_ok l (dir g) (dir (L l * g)) (dir_or g l)
      rcases hr' with rfl | rfl
      · simp only [col]
        intro heq
        exact hP.1 (by linear_combination heq)
      · simp only [col, ph_L_mul]
        intro heq
        exact hP.2.1 (by linear_combination heq)
  · cases b <;> cases b'
    · have hr' : (h = g ∧ l ≠ l') ∨ (h = L l * g ∧ l' = inv l) := hr
      rcases hr' with ⟨rfl, hne⟩ | ⟨rfl, rfl⟩
      · simp only [col]
        intro heq
        exact f_inj l l' (dir h) hne (by linear_combination heq)
      · simp only [col, ph_L_mul]
        intro heq
        exact f_cross l (dir g) (dir (L l * g)) (dir_or g l) (by linear_combination heq)
    · exact hr.elim
    · have hr' : (h = g ∧ l' = l) ∨ (h = L l * g ∧ l' = inv l) := hr
      have hP := P_ok l (dir g) (dir (L l * g)) (dir_or g l)
      rcases hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [col]
        intro heq
        exact hP.2.2.1 (by linear_combination heq)
      · simp only [col, ph_L_mul]
        intro heq
        exact hP.2.2.2 (by linear_combination heq)
    · exact hr.elim

theorem colorable4 : Gr.Colorable 4 := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => (col v : Fin 4)) ?_⟩
  intro a b hab
  rw [Gr, SimpleGraph.fromRel_adj] at hab
  rcases hab with ⟨_, h | h⟩
  · exact col_ne a b h
  · exact (col_ne b a h).symm

theorem chrom : Gr.chromaticNumber = ((4 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · exact colorable4.chromaticNumber_le
  · refine SimpleGraph.le_chromaticNumber_of_pairwise_adj (ι := Lt) (by simp)
      (fun l => ((1 : G), some (false, l))) ?_
    intro l l' hne
    refine adj_of_rel ?_ ?_
    · intro h
      simp only [Prod.mk.injEq, Option.some.injEq, true_and] at h
      exact hne h
    · exact Or.inl ⟨rfl, hne⟩

/-! ### Connectedness, bounded valence, cocompactness -/

theorem reach_tree (g : G) : ∀ h : G, Gr.Reachable (h, none) (g * h, none) := by
  induction g using FreeGroup.induction_on with
  | C1 => intro h; rw [one_mul]
  | of x =>
    intro h
    refine (adj_of_rel ?_ ?_).reachable
    · intro heq
      simp only [Prod.mk.injEq, and_true] at heq
      exact L_mul_ne (x, true) h heq.symm
    · exact ⟨(x, true), rfl⟩
  | inv_of x ih =>
    intro h
    have := ih ((FreeGroup.of x)⁻¹ * h)
    rw [mul_inv_cancel_left] at this
    exact this.symm
  | mul x y ihx ihy =>
    intro h
    rw [mul_assoc]
    exact (ihy h).trans (ihx (y * h))

theorem reach_base : ∀ v : V, Gr.Reachable ((1 : G), none) v := by
  rintro ⟨g, s⟩
  have h0 : Gr.Reachable ((1 : G), none) (g, none) := by
    simpa using reach_tree g 1
  rcases s with _ | ⟨b, l⟩
  · exact h0
  · cases b
    · have h1 : Gr.Reachable ((1 : G), none) (L l * g, none) := by
        simpa using reach_tree (L l * g) 1
      refine h1.trans (SimpleGraph.Adj.reachable ?_).symm
      exact adj_of_rel (by simp) (show (L l * g) = L l * g from rfl)
    · refine h0.trans (SimpleGraph.Adj.reachable ?_).symm
      exact adj_of_rel (by simp) (show g = g ∨ g = L l * g from Or.inl rfl)

theorem connected : Gr.Connected := by
  have : Nonempty V := ⟨((1 : G), none)⟩
  exact (SimpleGraph.connected_iff _).2
    ⟨fun u v => (reach_base u).symm.trans (reach_base v), inferInstance⟩

theorem rel_fst : ∀ a b : V, rel a b → b.1 = a.1 ∨ ∃ l, b.1 = L l * a.1 := by
  rintro ⟨g, s⟩ ⟨h, t⟩ hr
  rcases s with _ | ⟨b, l⟩ <;> rcases t with _ | ⟨b', l'⟩
  · exact Or.inr hr
  · exact hr.elim
  · cases b
    · exact Or.inr ⟨l, hr⟩
    · have hr' : h = g ∨ h = L l * g := hr
      rcases hr' with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨l, h1⟩
  · cases b <;> cases b'
    · have hr' : (h = g ∧ l ≠ l') ∨ (h = L l * g ∧ l' = inv l) := hr
      rcases hr' with h1 | h1
      · exact Or.inl h1.1
      · exact Or.inr ⟨l, h1.1⟩
    · exact hr.elim
    · have hr' : (h = g ∧ l' = l) ∨ (h = L l * g ∧ l' = inv l) := hr
      rcases hr' with h1 | h1
      · exact Or.inl h1.1
      · exact Or.inr ⟨l, h1.1⟩
    · exact hr.elim

def nb (v : V) (p : Option Lt × Option (Bool × Lt)) : V :=
  ((match p.1 with
    | none => 1
    | some l => L l) * v.1, p.2)

theorem bounded : ∀ v : V, (Gr.neighborSet v).encard ≤ ((45 : ℕ) : ℕ∞) := by
  intro v
  have hsub : Gr.neighborSet v ⊆ Set.range (nb v) := by
    rintro ⟨h, t⟩ hw
    rw [SimpleGraph.mem_neighborSet, Gr, SimpleGraph.fromRel_adj] at hw
    rcases hw with ⟨_, hr | hr⟩
    · rcases rel_fst _ _ hr with h1 | ⟨l, h1⟩
      · exact ⟨(none, t), by simp only [nb, one_mul]; rw [← h1]⟩
      · exact ⟨(some l, t), by simp only [nb]; rw [← h1]⟩
    · rcases rel_fst _ _ hr with h1 | ⟨l, h1⟩
      · exact ⟨(none, t), by simp only [nb, one_mul]; rw [h1]⟩
      · refine ⟨(some (inv l), t), ?_⟩
        simp only [nb]
        rw [h1, L_inv_mul]
  calc (Gr.neighborSet v).encard ≤ (Set.range (nb v)).encard := Set.encard_le_encard hsub
    _ = (nb v '' Set.univ).encard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Option Lt × Option (Bool × Lt))).encard := Set.encard_image_le _ _
    _ = ((45 : ℕ) : ℕ∞) := by
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
      rfl

theorem cocompact : ∃ S : Finset V, ∀ v, ∃ φ : Gr ≃g Gr, ∃ s ∈ S, φ s = v := by
  classical
  refine ⟨Finset.univ.image (fun t : Option (Bool × Lt) => ((1 : G), t)), ?_⟩
  rintro ⟨g, t⟩
  refine ⟨rho g, ((1 : G), t), ?_, ?_⟩
  · exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩
  · rw [rho_apply, one_mul]

/-! ### No invariant measure -/

theorem five : ∀ a b c d e : Fin 4, a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e →
    c ≠ d → c ≠ e → d ≠ e → False := by
  intro a b c d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [ne_eq, Fin.ext_iff] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have he := e.isLt
  omega

/-- In a proper colouring, along every tree edge at least one endpoint points to the other. -/
theorem key (c : V → Fin 4) (hc : ∀ u v, Gr.Adj u v → c u ≠ c v) (g : G) (l : Lt) :
    c (g, some (false, l)) = c (g, none) ∨
      c (L l * g, some (false, inv l)) = c (L l * g, none) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hAB, hCD⟩ := hcon
  have hBD : c (g, none) ≠ c (L l * g, none) :=
    hc _ _ (adj_of_rel (by
      intro heq
      simp only [Prod.mk.injEq, and_true] at heq
      exact L_mul_ne l g heq.symm) ⟨l, rfl⟩)
  have hAC : c (g, some (false, l)) ≠ c (L l * g, some (false, inv l)) :=
    hc _ _ (adj_of_rel (by
      intro heq
      simp only [Prod.mk.injEq] at heq
      exact L_mul_ne l g heq.1.symm) (Or.inr ⟨rfl, rfl⟩))
  have hAD : c (g, some (false, l)) ≠ c (L l * g, none) :=
    hc _ _ (adj_of_rel (by simp) (show L l * g = L l * g from rfl))
  have hCB : c (L l * g, some (false, inv l)) ≠ c (g, none) :=
    hc _ _ (adj_of_rel (by simp) (show g = L (inv l) * (L l * g) from (L_inv_mul l g).symm))
  have hPB : c (g, some (true, l)) ≠ c (g, none) :=
    hc _ _ (adj_of_rel (by simp) (show g = g ∨ g = L l * g from Or.inl rfl))
  have hPD : c (g, some (true, l)) ≠ c (L l * g, none) :=
    hc _ _ (adj_of_rel (by simp) (show L l * g = g ∨ L l * g = L l * g from Or.inr rfl))
  have hPA : c (g, some (true, l)) ≠ c (g, some (false, l)) :=
    hc _ _ (adj_of_rel (by simp)
      (show (g = g ∧ l = l) ∨ (g = L l * g ∧ l = inv l) from Or.inl ⟨rfl, rfl⟩))
  have hPC : c (g, some (true, l)) ≠ c (L l * g, some (false, inv l)) :=
    hc _ _ (adj_of_rel (by simp)
      (show (L l * g = g ∧ inv l = l) ∨ (L l * g = L l * g ∧ inv l = inv l) from
        Or.inr ⟨rfl, rfl⟩))
  exact five _ _ _ _ _ hPA hPB hPC hPD hAB hAC hAD hCB.symm hBD hCD

/-- The event that the tree vertex `k` points in direction `l`. -/
def E (k : G) (l : Lt) : Set (V → Fin 4) :=
  {c | c (k, some (false, l)) = c (k, none)}

def Bad : Set (V → Fin 4) := {c | ∃ u v, Gr.Adj u v ∧ c u = c v}

theorem cover (l : Lt) : (Set.univ : Set (V → Fin 4)) ⊆ Bad ∪ (E 1 l ∪ E (L l) (inv l)) := by
  intro c _
  by_cases hb : c ∈ Bad
  · exact Or.inl hb
  · right
    have hc : ∀ u v, Gr.Adj u v → c u ≠ c v := fun u v huv heq => hb ⟨u, v, huv, heq⟩
    have := key c hc 1 l
    rw [mul_one] at this
    exact this

theorem disj (l l' : Lt) (hne : l ≠ l') : E 1 l ∩ E 1 l' ⊆ Bad := by
  rintro c ⟨h1, h2⟩
  refine ⟨((1 : G), some (false, l)), ((1 : G), some (false, l')), ?_, ?_⟩
  · refine adj_of_rel ?_ (Or.inl ⟨rfl, hne⟩)
    intro heq
    simp only [Prod.mk.injEq, Option.some.injEq, true_and] at heq
    exact hne heq
  · exact h1.trans h2.symm

theorem no_measure (μ : @Measure (V → Fin 4) (borel (V → Fin 4)))
    (h1 : μ Set.univ = 1) (h0 : μ Bad = 0)
    (hinv : ∀ φ : Gr ≃g Gr,
      @Measure.map _ _ (borel _) (borel _) (fun c : V → Fin 4 => c ∘ φ) μ = μ) : False := by
  let _inst : MeasurableSpace (V → Fin 4) := borel (V → Fin 4)
  have _inst2 : BorelSpace (V → Fin 4) := ⟨rfl⟩
  have hmeas : ∀ k l, MeasurableSet (E k l) := by
    intro k l
    show MeasurableSet {c : V → Fin 4 | c (k, some (false, l)) = c (k, none)}
    have hA : Continuous fun c : V → Fin 4 => c (k, some (false, l)) := continuous_apply _
    have hB : Continuous fun c : V → Fin 4 => c (k, none) := continuous_apply _
    exact (isClosed_eq hA hB).measurableSet
  have htrans : ∀ k l, μ (E k l) = μ (E 1 l) := by
    intro k l
    have hcont : Continuous (fun c : V → Fin 4 => c ∘ rho k) :=
      continuous_pi fun v : V =>
        (continuous_apply (rho k v) : Continuous fun c : V → Fin 4 => c (rho k v))
    have hf : Measurable (fun c : V → Fin 4 => c ∘ rho k) := hcont.measurable
    have h : (Measure.map (fun c : V → Fin 4 => c ∘ rho k) μ) (E 1 l) = μ (E 1 l) := by
      rw [hinv (rho k)]
    rw [Measure.map_apply hf (hmeas 1 l)] at h
    rw [← h]
    congr 1
    ext c
    simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, rho_apply, one_mul]
  have hpair : ∀ l, 1 ≤ μ (E 1 l) + μ (E 1 (inv l)) := by
    intro l
    calc (1 : ENNReal) = μ Set.univ := h1.symm
      _ ≤ μ (Bad ∪ (E 1 l ∪ E (L l) (inv l))) := measure_mono (cover l)
      _ ≤ μ Bad + (μ (E 1 l) + μ (E (L l) (inv l))) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = μ (E 1 l) + μ (E 1 (inv l)) := by rw [h0, zero_add, htrans (L l) (inv l)]
  have hsum : ∑ l : Lt, μ (E 1 l) ≤ 1 := by
    have hU : μ (⋃ l ∈ (Finset.univ : Finset Lt), E 1 l) = ∑ l : Lt, μ (E 1 l) := by
      apply measure_biUnion_finset₀
      · intro l _ l' _ hne
        exact measure_mono_null (disj l l' hne) h0
      · intro l _
        exact (hmeas 1 l).nullMeasurableSet
    rw [← hU, ← h1]
    exact measure_mono (Set.subset_univ _)
  have ha := hpair (0, true)
  have hb := hpair (1, true)
  have hexp : ∑ l : Lt, μ (E 1 l) =
      (μ (E 1 (0, true)) + μ (E 1 (inv (0, true)))) +
        (μ (E 1 (1, true)) + μ (E 1 (inv (1, true)))) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]
    rfl
  rw [hexp] at hsum
  have h2 : (1 : ENNReal) + 1 ≤ 1 := (add_le_add ha hb).trans hsum
  have h3 : (1 : ENNReal) < 1 + 1 := by
    rw [one_add_one_eq_two]
    exact ENNReal.one_lt_two
  exact absurd h2 (not_le.2 h3)

end OMA.X_mo_483588

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483588.main) := by
  intro h
  obtain ⟨μ, h1, h0, hinv⟩ := h OMA.X_mo_483588.V OMA.X_mo_483588.Gr 4
    OMA.X_mo_483588.connected OMA.X_mo_483588.chrom ⟨45, OMA.X_mo_483588.bounded⟩
    OMA.X_mo_483588.cocompact
  exact OMA.X_mo_483588.no_measure μ h1 h0 hinv
