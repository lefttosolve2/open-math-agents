import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H2_R1

-- Credit: @NathanNT
open Finset
namespace MarkedGrid

private abbrev V3 := Fin 3 → ℝ
private noncomputable def pair (p x : V3) : ℝ := p 0 * x 0 + p 1 * x 1 + p 2 * x 2

private lemma coords {p q : V3} (a : p 0 = q 0) (b : p 1 = q 1) (c : p 2 = q 2) : p = q := by
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c

private lemma linear_coords (g : V3 → ℝ)
    (add : ∀ a b, g (a + b) = g a + g b)
    (smul : ∀ (t : ℝ) a, g (t • a) = t * g a) :
    ∃ p, ∀ x, pair p x = g x := by
  let a : V3 := ![1,0,0]
  let b : V3 := ![0,1,0]
  let c : V3 := ![0,0,1]
  refine ⟨![g a,g b,g c],?_⟩
  intro x
  have hx : x 0 • a + x 1 • b + x 2 • c = x := by
    apply coords <;> simp [a,b,c]
  conv_rhs => rw [← hx,add,add,smul,smul,smul]
  change g a * x 0 + g b * x 1 + g c * x 2 = _
  ring

private lemma proportional (p q : V3) (t : ℝ)
    (h : ∀ v, pair p v = t * pair q v) : p = t • q := by
  apply coords
  · simpa [pair] using h ![1,0,0]
  · simpa [pair] using h ![0,1,0]
  · simpa [pair] using h ![0,0,1]

private noncomputable def point (x : V3) : ℝ × ℝ := (x 0 / x 2, x 1 / x 2)

private lemma same_point {v w : V3} (hv : v 2 ≠ 0) (hw : w 2 ≠ 0)
    (h : point v = point w) : v = (v 2 / w 2) • w := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj h
  apply coords
  · change v 0 = v 2 / w 2 * w 0
    rw [div_mul_eq_mul_div,eq_div_iff hw,mul_comm (v 2)]
    exact (div_eq_div_iff hv hw).mp ha
  · change v 1 = v 2 / w 2 * w 1
    rw [div_mul_eq_mul_div,eq_div_iff hw,mul_comm (v 2)]
    exact (div_eq_div_iff hv hw).mp hb
  · exact (div_mul_cancel₀ _ hw).symm

-- Extend the prescribed map on the two-dimensional span to the ambient space.
private lemma chart (a b : V3) (ha : a ≠ 0) (hab : ∀ t : ℝ, b ≠ t • a) :
    ∃ e : V3 ≃ₗ[ℝ] V3, e a = ![1,0,0] ∧ e b = ![0,1,0] := by
  let i : V3 := ![1,0,0]
  let j : V3 := ![0,1,0]
  have hi : i ≠ 0 := fun h => one_ne_zero (show (1 : ℝ) = 0 from congrFun h 0)
  have h : LinearIndependent ℝ ![a,b] := (LinearIndependent.pair_iff' ha).mpr fun t => (hab t).symm
  have g : LinearIndependent ℝ ![i,j] := by
    apply (LinearIndependent.pair_iff' hi).mpr
    intro t ht
    simpa [i,j] using congrFun ht 1
  let F := h.linearCombinationEquiv.symm.trans g.linearCombinationEquiv
  obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq F
  have hh (n : Fin 2) := he (h.linearCombinationEquiv (Finsupp.single n 1))
  refine ⟨e,?_,?_⟩
  · simpa [F,i] using (hh 0).symm
  · simpa [F,j] using (hh 1).symm

-- A fiber in the chart is the corresponding plane section minus one anchor.
open scoped Classical in
private lemma section_count (V : Finset V3) (e : V3 ≃ₗ[ℝ] V3) (u : V3)
    (hu : u ∈ V) (hu' : e u 2 = 0) (x : V3 → ℝ) (hx : x u = 0)
    (unique : ∀ v ∈ V, e v 2 = 0 → x v = 0 → v = u)
    (f : V3 → ℝ × ℝ) (inj : Set.InjOn f (V.filter fun v => e v 2 ≠ 0))
    (φ : ℝ × ℝ → ℝ) (hf : ∀ v, φ (f v) = x v / e v 2) (c : ℝ) :
    ((((V.filter fun v => e v 2 ≠ 0).image f).filter fun q => φ q = c).card + 1) =
      (V.filter fun v => x v = c * e v 2).card := by
  classical
  let A := V.filter fun v => e v 2 ≠ 0
  let B := A.filter fun v => φ (f v) = c
  have eq : (V.filter fun v => x v = c * e v 2) = insert u B := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv,he⟩ := mem_filter.mp hv
      by_cases h : e v 2 = 0
      · exact mem_insert.mpr (.inl (unique v hv h (by simpa [h] using he)))
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hv,h⟩,
        by rw [hf,div_eq_iff h]; exact he⟩))
    intro hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_filter.mpr ⟨hu,by rw [hx,hu',mul_zero]⟩
    obtain ⟨ha,hv'⟩ := mem_filter.mp hv
    obtain ⟨hv,hn⟩ := mem_filter.mp ha
    rw [hf] at hv'
    exact mem_filter.mpr ⟨hv,(div_eq_iff hn).mp hv'⟩
  have hnot : u ∉ B := fun h => (mem_filter.mp (mem_filter.mp h).1).2 hu'
  rw [eq,card_insert_of_notMem hnot,filter_image]
  exact congrArg (· + 1) (card_image_of_injOn (inj.mono (filter_subset _ _)))

private lemma axis_eq {a b s t : ℝ} (ht : t ≠ 0) (hn : a ≠ 0 ∨ b ≠ 0)
    (h : a * s + b * t = 0) (x y : ℝ) : x = s / t * y ↔ a * x + b * y = 0 := by
  have ha : a ≠ 0 := by
    intro e
    rw [e,zero_mul,zero_add] at h
    exact hn.elim (fun h => h e) (fun hb => (mul_ne_zero hb ht) h)
  rw [div_mul_eq_mul_div,eq_div_iff ht]
  constructor
  · intro hx
    apply mul_right_cancel₀ ht
    linear_combination a * hx + y * h
  · intro hx
    apply mul_left_cancel₀ ha
    linear_combination t * hx - y * h

end MarkedGrid
open MarkedGrid

set_option maxHeartbeats 2300000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H2_R1.H1
  intro I J V W S hv sep cap hw distinct sub a ha b hb hab stars
  obtain ⟨e,ea,eb⟩ := chart a b (hv a ha) (sep b hb a ha hab.symm)
  refine ⟨e,?_⟩
  intro f P
  let A := V.filter fun v => e v 2 ≠ 0
  let H := V.filter fun v => e v 2 = 0
  have plane (g : V3 → ℝ) (add : ∀ a b, g (a + b) = g a + g b)
      (smul : ∀ (t : ℝ) a, g (t • a) = t * g a) (w : V3) (ne : g w ≠ 0) :
      (V.filter fun v => g (e v) = 0).card ≤ 4 := by
    obtain ⟨p,hp⟩ := linear_coords (fun v => g (e v))
      (by intros; rw [map_add,add]) (by intros; rw [map_smul,smul])
    have hne : p ≠ 0 := by
      intro h
      have hh := hp (e.symm w)
      apply ne
      simpa [h,pair] using hh.symm
    apply le_trans _ (cap p hne)
    apply card_le_card
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,(hp x).trans he⟩
  have inj : Set.InjOn f A := by
    intro u hu v h' he
    by_contra hn
    apply sep u (mem_filter.mp hu).1 v (mem_filter.mp h').1 hn (e u 2 / e v 2)
    apply e.injective
    rw [map_smul]
    exact same_point (mem_filter.mp hu).2 (mem_filter.mp h').2 he
  have axisA (v : V3) (h : v ∈ V) (hz : e v 2 = 0) (hh : e v 1 = 0) : v = a := by
    by_contra hn
    apply sep v h a ha hn (e v 0)
    apply e.injective
    rw [map_smul,ea]
    apply coords <;> simp [hz,hh]
  have axisB (v : V3) (h : v ∈ V) (hz : e v 2 = 0) (hh : e v 0 = 0) : v = b := by
    by_contra hn
    apply sep v h b hb hn (e v 1)
    apply e.injective
    rw [map_smul,eb]
    apply coords <;> simp [hz,hh]
  have xcount := section_count V e b hb (by rw [eb]; rfl) (fun v => e v 0)
    (by rw [eb]; rfl) axisB f inj Prod.fst (fun _ => rfl)
  have ycount := section_count V e a ha (by rw [ea]; rfl) (fun v => e v 1)
    (by rw [ea]; rfl) axisA f inj Prod.snd (fun _ => rfl)
  have rep (w : V3) : ∃ p, ∀ v, pair p (e v) = pair w v := by
    obtain ⟨p,hp⟩ := linear_coords (fun u => pair w (e.symm u))
      (by intro a b; rw [map_add]; simp [pair]; ring)
      (by intro t a; rw [map_smul]; simp [pair]; ring)
    exact ⟨p,fun v => by simpa using hp (e v)⟩
  choose r hr using rep
  have rne (w : V3) (h : w ∈ W) : r w ≠ 0 := by
    intro he
    apply (hw w h).1
    have h₀ : ∀ v, pair w v = 0 * pair (0 : V3) v := by
      intro v
      rw [← hr,he]
      simp [pair]
    simpa using proportional w 0 0 h₀
  have unique {w z : V3} (hw' : w ∈ W) (hz : z ∈ W) (t : ℝ)
      (he : r w = t • r z) : w = z := by
    by_contra hn
    apply distinct w hw' z hz hn t
    apply proportional
    intro v
    rw [← hr,← hr z,he]
    simp [pair]
    ring
  have marked (s : V3) (hs : s ∈ S) : e s 2 ≠ 0 ∧
      (P.filter fun q => q.1 = (f s).1).card = 3 ∧
      (P.filter fun q => q.2 = (f s).2).card = 3 := by
    obtain ⟨hna,hnb,w,hw',z,hz',hne,hws,hwa,hzs,hzb⟩ := stars s hs
    have rw0 : r w 0 = 0 := by
      have hh := (hr w a).trans hwa
      simpa [ea,pair] using hh
    have rz1 : r z 1 = 0 := by
      have hh := (hr z b).trans hzb
      simpa [eb,pair] using hh
    have ws : r w 1 * e s 1 + r w 2 * e s 2 = 0 := by
      simpa [pair,rw0] using (hr w s).trans hws
    have zs : r z 0 * e s 0 + r z 2 * e s 2 = 0 := by
      simpa [pair,rz1] using (hr z s).trans hzs
    have nw : r w 1 ≠ 0 ∨ r w 2 ≠ 0 := by
      by_contra! h
      exact rne _ hw' (coords rw0 h.1 h.2)
    have nz : r z 0 ≠ 0 ∨ r z 2 ≠ 0 := by
      by_contra! h
      exact rne _ hz' (coords h.1 rz1 h.2)
    have hn : e s 2 ≠ 0 := by
      intro h
      have h₁ : e s 1 ≠ 0 := fun hh => hna (axisA s (sub hs) h hh)
      have h₀ : e s 0 ≠ 0 := fun hh => hnb (axisB s (sub hs) h hh)
      have rw1 : r w 1 = 0 := by simpa [h,h₁] using ws
      have rz0 : r z 0 = 0 := by simpa [h,h₀] using zs
      have rz2 : r z 2 ≠ 0 := nz.resolve_left (not_not.mpr rz0)
      apply hne (unique hw' hz' (r w 2 / r z 2) ?_)
      apply coords
      · simp [rw0,rz0]
      · simp [rw1,rz1]
      · exact (div_mul_cancel₀ _ rz2).symm
    have xsection : (V.filter fun v => e v 0 = (f s).1 * e v 2) = V.filter (I z) := by
      ext v
      simp only [mem_filter]
      change _ ∧ e v 0 = e s 0 / e s 2 * e v 2 ↔ _ ∧ pair z v = 0
      rw [axis_eq hn nz zs,← hr z v]
      simp [pair,rz1]
    have ysection : (V.filter fun v => e v 1 = (f s).2 * e v 2) = V.filter (I w) := by
      ext v
      simp only [mem_filter]
      change _ ∧ e v 1 = e s 1 / e s 2 * e v 2 ↔ _ ∧ pair w v = 0
      rw [axis_eq hn nw ws,← hr w v]
      simp [pair,rw0]
    refine ⟨hn,Nat.succ.inj ?_,Nat.succ.inj ?_⟩
    · exact (xcount (f s).1).trans ((congrArg card xsection).trans (hw z hz').2)
    · exact (ycount (f s).2).trans ((congrArg card ysection).trans (hw w hw').2)
  have ss : S ⊆ A := fun _ h => mem_filter.mpr ⟨sub h,(marked _ h).1⟩
  have eq : P.card = A.card := card_image_of_injOn inj
  refine ⟨by rw [eb]; rfl,by rw [eb]; rfl,eq.le.trans (card_le_card (filter_subset _ _)),?_,
    image_mono f ss,card_image_of_injOn (inj.mono ss),?_,?_,?_,marked⟩
  · have hbnd : H.card ≤ 4 := plane (fun v => v 2) (fun _ _ => rfl)
      (fun _ _ => rfl) ![0,0,1] one_ne_zero
    have ht : H.card + A.card = V.card := card_filter_add_card_filter_not (fun v => e v 2 = 0)
    omega
  · intro c
    have h := plane (fun v => v 0 - c * v 2) (by intros; simp; ring)
      (by intros; simp; ring) ![1,0,0] (by simp)
    simp only [sub_eq_zero] at h
    exact Nat.le_of_succ_le_succ ((xcount c).le.trans h)
  · intro c
    have h := plane (fun v => v 1 - c * v 2) (by intros; simp; ring)
      (by intros; simp; ring) ![0,1,0] (by simp)
    simp only [sub_eq_zero] at h
    exact Nat.le_of_succ_le_succ ((ycount c).le.trans h)
  intro l
  have h := plane (fun v => v 1 - (l.1 * v 0 + l.2 * v 2)) (by intros; simp; ring)
    (by intros; simp; ring) ![0,1,0] (by simp)
  change ((A.image f).filter (J l)).card ≤ 4
  rw [filter_image]
  refine card_image_le.trans ((card_le_card ?_).trans h)
  intro v hv'
  obtain ⟨ha',hj⟩ := mem_filter.mp hv'
  obtain ⟨hV,hne⟩ := mem_filter.mp ha'
  refine mem_filter.mpr ⟨hV,?_⟩
  change e v 1 / e v 2 = l.1 * (e v 0 / e v 2) + l.2 at hj
  field_simp at hj
  linarith
