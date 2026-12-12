import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H2_R1

-- Credit: @NathanNT
open Finset
namespace ChartIncidences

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

-- Two forms through a finite point and a common point at infinity are proportional.
private lemma through_two {p q v y : V3} (hq : q ≠ 0) (hv : v 2 ≠ 0)
    (hy : y ≠ 0) (hy' : y 2 = 0)
    (h₁ : pair p v = 0) (h₂ : pair q v = 0) (h₃ : pair p y = 0) (h₄ : pair q y = 0) :
    ∃ t : ℝ, p = t • q := by
  unfold pair at *
  rw [hy',mul_zero,add_zero] at h₃ h₄
  have det : p 0 * q 1 = p 1 * q 0 := by
    by_cases h : y 0 = 0
    · have h' : y 1 ≠ 0 := fun hh => hy (coords h hh hy')
      apply mul_right_cancel₀ h'
      linear_combination p 0 * h₄ - q 0 * h₃
    apply mul_right_cancel₀ h
    linear_combination q 1 * h₃ - p 1 * h₄
  have ex : ∃ t : ℝ, p 0 = t * q 0 ∧ p 1 = t * q 1 := by
    by_cases h : q 0 = 0
    · have h' : q 1 ≠ 0 := by
        intro hh
        rw [h,hh,zero_mul,zero_mul,zero_add,zero_add] at h₂
        exact hq (coords h hh ((mul_eq_zero.mp h₂).resolve_right hv))
      refine ⟨p 1 / q 1,?_,div_mul_cancel₀ _ h' |>.symm⟩
      rw [div_mul_eq_mul_div,eq_div_iff h']
      exact det
    refine ⟨p 0 / q 0,(div_mul_cancel₀ _ h).symm,?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff h]
    exact det.symm
  obtain ⟨t,ha,hb⟩ := ex
  refine ⟨t,coords ha hb ?_⟩
  change p 2 = t * q 2
  apply mul_right_cancel₀ hv
  rw [ha,hb] at h₁
  linear_combination h₁ - t * h₂

private noncomputable def point (x : V3) : ℝ × ℝ := (x 0 / x 2, x 1 / x 2)
private noncomputable def graph (p : V3) : ℝ × ℝ := (-p 0 / p 1, -p 2 / p 1)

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

private lemma same_graph {p q : V3} (hp : p 1 ≠ 0) (hq : q 1 ≠ 0)
    (h : graph p = graph q) : p = (p 1 / q 1) • q := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj h
  apply coords
  · change p 0 = p 1 / q 1 * q 0
    rw [div_mul_eq_mul_div,eq_div_iff hq,mul_comm (p 1)]
    simpa using (div_eq_div_iff hp hq).mp ha
  · exact (div_mul_cancel₀ _ hq).symm
  · change p 2 = p 1 / q 1 * q 2
    rw [div_mul_eq_mul_div,eq_div_iff hq,mul_comm (p 1)]
    simpa using (div_eq_div_iff hp hq).mp hb

private lemma incidence {p x : V3} (hp : p 1 ≠ 0) (hx : x 2 ≠ 0) :
    (point x).2 = (graph p).1 * (point x).1 + (graph p).2 ↔ pair p x = 0 := by
  change x 1 / x 2 = -p 0 / p 1 * (x 0 / x 2) + -p 2 / p 1 ↔ _
  unfold pair
  field_simp
  constructor <;> intro h <;> linarith

end ChartIncidences
open ChartIncidences

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H2_R1.H2 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H2_R1.H2
  intro I J V W hv sep cap hw distinct e hb f P
  obtain ⟨b,hb,hb₀,hb₂⟩ := hb
  let H := V.filter fun v => e v 2 = 0
  have bound : H.card ≤ 4 := by
    obtain ⟨p,hp⟩ := linear_coords (fun v => e v 2)
      (by intros; rw [map_add]; rfl) (by intros; rw [map_smul]; rfl)
    have hne : p ≠ 0 := by
      intro h
      have hh := hp (e.symm ![0,0,1])
      simp [h,pair] at hh
    apply le_trans _ (cap p hne)
    apply card_le_card
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,(hp x).trans he⟩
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
  let G := W.filter fun w => ∀ y ∈ H, ¬ I w y
  let g (w : V3) := graph (r w)
  have hy (w : V3) (h : w ∈ G) : r w 1 ≠ 0 := by
    intro he
    apply (mem_filter.mp h).2 b (mem_filter.mpr ⟨hb,hb₂⟩)
    change pair w b = 0
    rw [← hr]
    simp [pair,hb₀,hb₂,he]
  have hg : Set.InjOn g G := by
    intro w h z hz he
    exact unique (mem_filter.mp h).1 (mem_filter.mp hz).1 _ (same_graph (hy w h) (hy z hz) he)
  have iff_inc (w : V3) (h : w ∈ G) (v : V3) (he : e v 2 ≠ 0) :
      J (g w) (f v) ↔ I w v := by
    change (point (e v)).2 = (graph (r w)).1 * (point (e v)).1 + (graph (r w)).2 ↔ pair w v = 0
    rw [incidence (hy w h) he,hr]
  let L := G.image g
  refine ⟨L,?_,?_⟩
  · intro l hl
    obtain ⟨w,h,rfl⟩ := mem_image.mp hl
    have ha (v : V3) (h' : v ∈ V.filter (I w)) : e v 2 ≠ 0 := by
      intro he
      obtain ⟨hv',hi⟩ := mem_filter.mp h'
      exact (mem_filter.mp h).2 v (mem_filter.mpr ⟨hv',he⟩) hi
    have inj : Set.InjOn f (V.filter (I w)) := by
      intro u hu v h' he
      by_contra hn
      apply sep u (mem_filter.mp hu).1 v (mem_filter.mp h').1 hn (e u 2 / e v 2)
      apply e.injective
      rw [map_smul]
      exact same_point (ha u hu) (ha v h') he
    have eq : P.filter (J (g w)) = (V.filter (I w)).image f := by
      ext q
      constructor
      · intro hq
        obtain ⟨hp,hj⟩ := mem_filter.mp hq
        obtain ⟨v,hv',rfl⟩ := mem_image.mp hp
        obtain ⟨hV,he⟩ := mem_filter.mp hv'
        exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hV,(iff_inc w h v he).mp hj⟩,rfl⟩
      intro hq
      obtain ⟨v,hv',rfl⟩ := mem_image.mp hq
      obtain ⟨hV,hi⟩ := mem_filter.mp hv'
      exact mem_filter.mpr ⟨mem_image_of_mem f (mem_filter.mpr ⟨hV,ha v hv'⟩),
        (iff_inc w h v (ha v hv')).mpr hi⟩
    rw [eq,card_image_of_injOn inj]
    exact (hw w (mem_filter.mp h).1).2
  intro s _ hs
  let A := W.filter fun w => I w s
  have good : (A ∩ G).card ≤ (L.filter fun l => J l (f s)).card := by
    apply card_le_card_of_injOn g
    · intro w h
      obtain ⟨ha,hg'⟩ := mem_inter.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem g hg',(iff_inc w hg' s hs).mpr (mem_filter.mp ha).2⟩
    intro w h z hz he
    exact hg (mem_inter.mp h).2 (mem_inter.mp hz).2 he
  have bad : (A \ G).card ≤ H.card := by
    have hit (w : ↥(A \ G)) : ∃ y ∈ H, I w y := by
      obtain ⟨ha,hg'⟩ := mem_sdiff.mp w.property
      by_contra! h
      exact hg' (mem_filter.mpr ⟨(mem_filter.mp ha).1,h⟩)
    choose y hym hyi using hit
    have facts (w : ↥(A \ G)) : w.val ∈ W ∧ pair (r w) (e s) = 0 ∧ pair (r w) (e (y w)) = 0 := by
      obtain ⟨hW,hi⟩ := mem_filter.mp (mem_sdiff.mp w.property).1
      rw [hr,hr]
      exact ⟨hW,hi,hyi w⟩
    rw [← card_attach]
    apply card_le_card_of_injOn y (fun w _ => hym w)
    intro w _ z _ he
    obtain ⟨hw',h₁,h₃⟩ := facts w
    obtain ⟨hz,h₂,h₄⟩ := facts z
    rw [he] at h₃
    obtain ⟨hzV,hz₂⟩ := mem_filter.mp (hym z)
    have hn : e (y z) ≠ 0 := by simpa using hv _ hzV
    obtain ⟨t,ht⟩ := through_two (rne _ hz) hs hn hz₂ h₁ h₂ h₃ h₄
    exact Subtype.ext (unique hw' hz t ht)
  change A.card ≤ _
  rw [← card_sdiff_add_card_inter A G,add_comm]
  exact Nat.add_le_add good (bad.trans bound)
