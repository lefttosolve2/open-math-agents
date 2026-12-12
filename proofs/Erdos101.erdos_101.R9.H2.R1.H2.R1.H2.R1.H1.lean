import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H2_R1

-- Credit: @NathanNT
open Finset
namespace PinnedSide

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

private lemma in_chart {x : V3} (v : V3) (h : x 2 ≠ 0) :
    v 0 * (point x).1 + v 1 * (point x).2 = -v 2 ↔ pair v x = 0 := by
  change v 0 * (x 0 / x 2) + v 1 * (x 1 / x 2) = -v 2 ↔ _
  unfold pair
  field_simp
  constructor <;> intro H <;> linarith

end PinnedSide
open PinnedSide

set_option maxHeartbeats 4800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H2_R1.H1
  intro V I hv sep cap Q hQ
  by_cases h : Q.Nonempty
  swap
  · have he := not_nonempty_iff_eq_empty.mp h
    exact ⟨∅,by simp,by simp,by simp [he]⟩
  let π (q : Fin 4 → ↥V) : V3 × V3 := (q 0, q 1)
  obtain ⟨q₀,h₀,hm⟩ := Q.exists_max_image (fun q => (Q.filter fun r => π r = π q).card) h
  let B := Q.filter fun q => π q = π q₀
  let a : V3 := q₀ 0
  let b : V3 := q₀ 1
  have ha : a ∈ V := (q₀ 0).property
  have hb : b ∈ V := (q₀ 1).property
  have hab : a ≠ b := fun he => (by decide : (0 : Fin 4) ≠ 1) ((hQ _ h₀).1 (Subtype.ext he))
  have pinned : Q.card ≤ V.card ^ 2 * B.card := by
    have hh : Q.card ≤ B.card * (Q.image π).card := by
      apply card_le_mul_card_image
      intro c hc
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hc
      exact hm q hq
    have ht : Q.image π ⊆ V ×ˢ V := by
      intro c hc
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hc
      exact mem_product.mpr ⟨(q 0).property,(q 1).property⟩
    rw [sq, mul_comm,← card_product]
    exact hh.trans (Nat.mul_le_mul_left _ (card_le_card ht))
  have ends (q : Fin 4 → ↥V) (hq : q ∈ B) :
      (q 0 : V3) = a ∧ (q 1 : V3) = b := Prod.mk.inj (mem_filter.mp hq).2
  have det {q p : Fin 4 → ↥V} (hq : q ∈ B) (hp : p ∈ B)
      (h2 : (q 2 : V3) = p 2) (h3 : (q 3 : V3) = p 3) : q = p := by
    funext j
    fin_cases j
    · exact Subtype.ext ((ends q hq).1.trans (ends p hp).1.symm)
    · exact Subtype.ext ((ends q hq).2.trans (ends p hp).2.symm)
    · exact Subtype.ext h2
    · exact Subtype.ext h3
  obtain ⟨e,ea,eb⟩ := chart a b (hv a ha) (sep b hb a ha hab.symm)
  let f (v : V3) := point (e v)
  let A := V.filter fun v => e v 2 ≠ 0
  let P := A.image f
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
  have rne (w : V3) (h : w ≠ 0) : r w ≠ 0 := by
    intro he
    apply h
    have h₀ : ∀ v, pair w v = 0 * pair (0 : V3) v := by
      intro v
      rw [← hr,he]
      simp [pair]
    simpa using proportional w 0 0 h₀
  have unique {w z : V3} (t : ℝ) (he : r w = t • r z) : w = t • z := by
    apply proportional
    intro v
    rw [← hr,← hr z,he]
    simp [pair]
    ring
  have line_unique {w z u y : V3} (hz : z ≠ 0) (hu : e u 2 ≠ 0)
      (hy : y ∈ H) (h₁ : I w u) (h₂ : I z u) (h₃ : I w y) (h₄ : I z y) :
      ∃ t : ℝ, w = t • z := by
    have hn : e y ≠ 0 := by simpa using hv _ (mem_filter.mp hy).1
    obtain ⟨t,ht⟩ := through_two (rne _ hz) hu hn (mem_filter.mp hy).2
      ((hr w u).trans h₁) ((hr z u).trans h₂) ((hr w y).trans h₃) ((hr z y).trans h₄)
    exact ⟨t,unique t ht⟩
  refine ⟨P,card_image_le.trans (card_le_card (filter_subset _ _)),?_,?_⟩
  · intro l m c nh
    have hw : ∃ w : V3, l * w 0 + m * w 1 - c * w 2 ≠ 0 := by
      rcases nh with hl | hm'
      · exact ⟨![1,0,0],by simp [hl]⟩
      exact ⟨![0,1,0],by simp [hm']⟩
    obtain ⟨w,hw⟩ := hw
    have hcap := plane (fun v => l * v 0 + m * v 1 - c * v 2) (by intros; simp; ring)
      (by intros; simp; ring) w hw
    unfold P
    rw [filter_image]
    refine card_image_le.trans ((card_le_card ?_).trans hcap)
    intro v hx
    obtain ⟨hA,he⟩ := mem_filter.mp hx
    obtain ⟨hV,hne⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨hV,?_⟩
    change l * (e v 0 / e v 2) + m * (e v 1 / e v 2) = c at he
    field_simp at he
    linarith
  intro G D
  have marked (s : V3) (hs : s ∈ V) (hna : s ≠ a) (hnb : s ≠ b)
      (w z : V3) (hw' : w ≠ 0) (hz' : z ≠ 0)
      (mw : (V.filter (I w)).card = 4) (mz : (V.filter (I z)).card = 4)
      (hne : ∀ t : ℝ, w ≠ t • z)
      (hws : I w s) (hwa : I w a) (hzs : I z s) (hzb : I z b) :
      e s 2 ≠ 0 ∧ f s ∈ G := by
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
      have h₁ : e s 1 ≠ 0 := fun hh => hna (axisA s hs h hh)
      have h₀ : e s 0 ≠ 0 := fun hh => hnb (axisB s hs h hh)
      have rw1 : r w 1 = 0 := by simpa [h,h₁] using ws
      have rz0 : r z 0 = 0 := by simpa [h,h₀] using zs
      have rz2 : r z 2 ≠ 0 := nz.resolve_left (not_not.mpr rz0)
      apply hne _ (unique (r w 2 / r z 2) ?_)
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
    refine ⟨hn,mem_filter.mpr ⟨mem_image_of_mem f (mem_filter.mpr ⟨hs,hn⟩),Nat.succ.inj ?_,Nat.succ.inj ?_⟩⟩
    · exact (xcount (f s).1).trans ((congrArg card xsection).trans mz)
    · exact (ycount (f s).2).trans ((congrArg card ysection).trans mw)
  let edge (q : Fin 4 → ↥V) := (f (q 2), f (q 3))
  have core (q : Fin 4 → ↥V) (hq : q ∈ B) :
      e (q 2) 2 ≠ 0 ∧ e (q 3) 2 ≠ 0 ∧ edge q ∈ G ×ˢ G ∧ (edge q).1 ≠ (edge q).2 ∧
      ∃ w : V3, w ≠ 0 ∧ (V.filter (I w)).card = 4 ∧ I w (q 2) ∧ I w (q 3) ∧
        ¬ I w a ∧ ¬ I w b := by
    obtain ⟨hi,s,hij,hdis⟩ := hQ q (mem_filter.mp hq).1
    have nd (i j : Fin 4) (hij' : i ≠ j) : (q i : V3) ≠ q j := fun hh => hij' (hi (Subtype.ext hh))
    obtain ⟨h0,h1⟩ := ends q hq
    have stable (j : Fin 4) (hj : 1 < j) : e (q j) 2 ≠ 0 ∧ f (q j) ∈ G := by
      have hh : (0 : Fin 4) < j := lt_trans (by decide : (0 : Fin 4) < 1) hj
      obtain ⟨n₀,m₀,hw,hv₀⟩ := hij 0 j hh
      obtain ⟨n₁,m₁,hz,hv₁⟩ := hij 1 j hj
      rw [h0] at hw
      rw [h1] at hz
      exact marked _ (q j).property (by rw [← h0]; exact nd j 0 hh.ne')
        (by rw [← h1]; exact nd j 1 hj.ne') _ _ n₀ n₁ m₀ m₁
        (hdis 0 j 1 j hh hj (by simp)) hv₀ hw hv₁ hz
    obtain ⟨u₂,g₂⟩ := stable 2 (by decide)
    obtain ⟨u₃,g₃⟩ := stable 3 (by decide)
    obtain ⟨nw,mw,hx,hy⟩ := hij 2 3 (by decide)
    refine ⟨u₂,u₃,mem_product.mpr ⟨g₂,g₃⟩,?_,s 2 3,nw,mw,hx,hy,?_,?_⟩
    · exact fun he => nd 2 3 (by decide) (inj (mem_filter.mpr ⟨(q 2).property,u₂⟩)
        (mem_filter.mpr ⟨(q 3).property,u₃⟩) he)
    · intro he
      obtain ⟨nz,_,hz,hz'⟩ := hij 0 2 (by decide)
      rw [h0] at hz
      obtain ⟨t,ht⟩ := line_unique nz u₂ (mem_filter.mpr ⟨ha,by rw [ea]; rfl⟩) hx hz' he hz
      exact hdis 2 3 0 2 (by decide) (by decide) (by decide) t ht
    · intro he
      obtain ⟨nz,_,hz,hz'⟩ := hij 1 2 (by decide)
      rw [h1] at hz
      obtain ⟨t,ht⟩ := line_unique nz u₂ (mem_filter.mpr ⟨hb,by rw [eb]; rfl⟩) hx hz' he hz
      exact hdis 2 3 1 2 (by decide) (by decide) (by decide) t ht
  let T := B.filter fun q => edge q ∈ D
  have good : T.card ≤ D.card := by
    apply card_le_card_of_injOn edge (fun _ hq => (mem_filter.mp hq).2)
    intro q hq p hp he
    have hq' := (mem_filter.mp hq).1
    have hp' := (mem_filter.mp hp).1
    obtain ⟨u₂,u₃,_⟩ := core q hq'
    obtain ⟨v₂,v₃,_⟩ := core p hp'
    exact det hq' hp' (inj (mem_filter.mpr ⟨(q 2).property,u₂⟩)
      (mem_filter.mpr ⟨(p 2).property,v₂⟩) (Prod.mk.inj he).1)
      (inj (mem_filter.mpr ⟨(q 3).property,u₃⟩)
        (mem_filter.mpr ⟨(p 3).property,v₃⟩) (Prod.mk.inj he).2)
  let E := H \ {a,b}
  have small : E.card ≤ 2 := by
    have hH : H.card ≤ 4 := plane (fun v => v 2) (fun _ _ => rfl)
      (fun _ _ => rfl) ![0,0,1] one_ne_zero
    have hsub : ({a,b} : Finset V3) ⊆ H := by
      intro v h'
      simp only [mem_insert,mem_singleton] at h'
      rcases h' with rfl | rfl
      · exact mem_filter.mpr ⟨ha,by rw [ea]; rfl⟩
      exact mem_filter.mpr ⟨hb,by rw [eb]; rfl⟩
    unfold E
    rw [card_sdiff_of_subset hsub,card_pair hab]
    omega
  let U := B \ T
  have bmem (q : ↥U) : q.val ∈ B := (mem_sdiff.mp q.property).1
  -- A missing affine edge must use one of the two remaining directions.
  have missing (q : ↥U) : ∃ y w : V3, y ∈ E ∧ w ≠ 0 ∧ (V.filter (I w)).card = 4 ∧
      I w (q.val 2) ∧ I w (q.val 3) ∧ I w y := by
    obtain ⟨ux,uy,hg,hd,w,nw,mw,hx,hy,hwa,hwb⟩ := core q.val (bmem q)
    by_cases hit : ∃ y ∈ H, I w y
    · obtain ⟨y,hH,hi⟩ := hit
      refine ⟨y,w,mem_sdiff.mpr ⟨hH,?_⟩,nw,mw,hx,hy,hi⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl | rfl)
      · exact hwa hi
      · exact hwb hi
    have finite (v : V3) (hV : v ∈ V) (hi : I w v) : v ∈ A :=
      mem_filter.mpr ⟨hV,fun he => hit ⟨v,mem_filter.mpr ⟨hV,he⟩,hi⟩⟩
    let L (p : ℝ × ℝ) := r w 0 * p.1 + r w 1 * p.2 = -r w 2
    have iffL (v : V3) (he : e v 2 ≠ 0) : L (f v) ↔ I w v := by
      change _ ↔ pair w v = 0
      rw [← hr]
      exact in_chart _ he
    have eqL : P.filter L = (V.filter (I w)).image f := by
      ext p
      constructor
      · intro hp
        obtain ⟨hp,hl⟩ := mem_filter.mp hp
        obtain ⟨v,hv',rfl⟩ := mem_image.mp hp
        obtain ⟨hV,he⟩ := mem_filter.mp hv'
        exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hV,(iffL _ he).mp hl⟩,rfl⟩
      intro hp
      obtain ⟨v,hv',rfl⟩ := mem_image.mp hp
      obtain ⟨hV,hi⟩ := mem_filter.mp hv'
      have hA := finite v hV hi
      exact mem_filter.mpr ⟨mem_image_of_mem f hA,(iffL _ (mem_filter.mp hA).2).mpr hi⟩
    have mob : V.filter (I w) ⊆ A := fun _ h' => finite _ (mem_filter.mp h').1 (mem_filter.mp h').2
    exfalso
    apply (mem_sdiff.mp q.property).2
    refine mem_filter.mpr ⟨bmem q,mem_filter.mpr ⟨hg,hd,r w 0,r w 1,-r w 2,?_,
      (iffL _ ux).mpr hx,(iffL _ uy).mpr hy,?_⟩⟩
    · by_contra! h'
      have hh := (hr w _).trans hx
      simp [pair,h'.1,h'.2,ux] at hh
      exact rne _ nw (coords h'.1 h'.2 hh)
    change (P.filter L).card = 4
    rw [eqL,card_image_of_injOn (inj.mono mob),mw]
  choose y w hy hn hm' h2 h3 hw using missing
  let key (q : ↥U) : V3 × V3 := (q.val 2, y q)
  have fsize (p : V3 × V3) : (U.attach.filter fun q => key q = p).card ≤ 3 := by
    let C := U.attach.filter fun q => key q = p
    by_cases hc : C.Nonempty
    swap
    · change C.card ≤ _
      rw [not_nonempty_iff_eq_empty.mp hc]
      simp
    obtain ⟨z,hz⟩ := hc
    have same (q : ↥U) (hq : q ∈ C) : (q.val 2 : V3) = z.val 2 ∧ y q = y z :=
      Prod.mk.inj (((mem_filter.mp hq).2).trans (mem_filter.mp hz).2.symm)
    let L := (V.filter (I (w z))).erase (z.val 2)
    have hL : L.card = 3 := by
      unfold L
      rw [card_erase_of_mem (mem_filter.mpr ⟨(z.val 2).property,h2 z⟩),hm']
    refine le_trans (b := L.card) ?_ hL.le
    apply card_le_card_of_injOn (fun q : ↥U => (q.val 3 : V3))
    · intro q hq
      obtain ⟨hX,hY⟩ := same q hq
      have hh := h2 q
      have hh' := hw q
      rw [hX] at hh
      rw [hY] at hh'
      obtain ⟨t,ht⟩ := line_unique (hn q) (core _ (bmem z)).1
        (mem_sdiff.mp (hy z)).1 (h2 z) hh (hw z) hh'
      refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨(q.val 3).property,?_⟩⟩
      · rw [← hX]
        intro he
        exact (by decide : (3 : Fin 4) ≠ 2) ((hQ _ (mem_filter.mp (bmem q)).1).1 (Subtype.ext he))
      change pair (w z) (q.val 3) = 0
      have hi : pair (w q) (q.val 3) = 0 := h3 q
      rw [ht]
      unfold pair at hi ⊢
      simp only [Pi.smul_apply,smul_eq_mul]
      linear_combination t * hi
    intro q hq s hs he
    exact Subtype.ext (det (bmem q) (bmem s) ((same q hq).1.trans (same s hs).1.symm) he)
  have lost : U.card ≤ 6 * V.card := by
    rw [← card_attach]
    have hkey : ∀ q ∈ U.attach, key q ∈ V ×ˢ E := fun q _ =>
      mem_product.mpr ⟨(q.val 2).property,hy q⟩
    refine (card_le_mul_card_image_of_maps_to hkey 3 (fun p _ => fsize p)).trans ?_
    rw [card_product]
    exact (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left V.card small)).trans (by ring_nf; exact le_rfl)
  refine pinned.trans (Nat.mul_le_mul_left _ ?_)
  have eq : U.card + T.card = B.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega
