import OMAReductions.R_arxiv_2212_13719_R1

/- Interval construction of Bright, Milans and Porter, arXiv 2212.13719, Section 4.
   We use integral layers and encode the exceptional triples. SPDX-License-Identifier: Apache-2.0. -/

open OMA.S_arxiv_2212_13719

namespace IntervalLabels

/-- The common refinement of the partitions into slots of widths a and b. -/
private def groupNo (a b s : ℕ) := s / a + s / b

private lemma coords {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hba : b ≤ a+1)
    (s : Fin (a*b)) : s.val / b ≤ s.val / a ∧ s.val / a ≤ s.val / b + 1 := by
  have hb : 0 < b := by omega
  have hj : s.val / b < a := (Nat.div_lt_iff_lt_mul hb).2 s.isLt
  have hlo := Nat.mul_div_le s.val a
  have hhi : s.val < (s.val / b + 1) * b := (Nat.div_lt_iff_lt_mul hb).1 (by omega)
  have H := Nat.mul_le_mul_left (s.val / b + 1) hba
  refine ⟨Nat.div_le_div_left hab ha, ?_⟩
  by_contra! hn
  have := Nat.mul_le_mul_left a hn
  nlinarith

private lemma left_bucket {au bu av bv : ℕ}
    (hu : bu ≤ au ∧ au ≤ bu+1) (hv : bv ≤ av ∧ av ≤ bv+1)
    (h₁ : au+bu ≤ av+bv) (h₂ : av+bv ≤ au+bu+1) :
    (if av = bv then au = av else bu = bv) := by
  split <;> omega

private lemma right_bucket {av bv aw bw : ℕ}
    (hv : bv ≤ av ∧ av ≤ bv+1) (hw : bw ≤ aw ∧ aw ≤ bw+1)
    (h₁ : av+bv ≤ aw+bw) (h₂ : aw+bw ≤ av+bv+1) :
    (if av = bv then bw = bv else aw = av) := by
  split <;> omega

private def pack {n : ℕ} (x y z : Fin n) (h : x < y) (h' : y < z) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![x,y,z] (Fin.strictMono_iff_lt_succ.2 (by
    intro i
    fin_cases i <;> assumption))

private lemma triple_card (n : ℕ) : Nat.card (Fin 3 ↪o Fin n) = n.choose 3 := by
  rw [Nat.card_congr Set.powersetCard.ofFinEmbEquiv, Set.powersetCard.card, Nat.card_fin]

private abbrev Pt (a b t : ℕ) := Fin (a*b) × Fin t
private abbrev Raw := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Code (a b t : ℕ) := Fin (a*b) × Fin a × Fin b × (Fin 3 ↪o Fin (t+2))

private def raw {a b t} (x : Pt a b t) : ℕ × ℕ := (x.1.val,x.2.val)

private lemma raw_inj {a b t} : Function.Injective (@raw a b t) := by
  intro x y h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

/-- Only edges between consecutive groups depend on the two layer indices. -/
private def edgeVal (t g h r s : ℕ) : ℕ :=
  if g = h then g else if h = g+1 then (if r+s < t then g else h) else g+1

private lemma edge_spec {t g h r s : ℕ} (gh : g ≤ h) :
    g ≤ edgeVal t g h r s ∧ edgeVal t g h r s ≤ h ∧
    (edgeVal t g h r s = h → h ≤ g+1 ∧ (g ≠ h → t ≤ r+s)) ∧
    (edgeVal t g h r s = g → h ≤ g+1 ∧ (g ≠ h → r+s < t)) := by
  unfold edgeVal
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

private def lowSlot (a b v i j : ℕ) :=
  if v/a = v/b then a*(v/a)+i else b*(v/b)+j

private def highSlot (a b v i j : ℕ) :=
  if v/a = v/b then b*(v/b)+j else a*(v/a)+i

/-- A bad triple uses the middle slot's width-a bucket on one side and its
width-b bucket on the other. The two remainders recover the outside slots. -/
private lemma slots {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hba : b ≤ a+1)
    (x y z : Fin (a*b))
    (hxy : groupNo a b x ≤ groupNo a b y) (hyz : groupNo a b y ≤ groupNo a b z)
    (hx : groupNo a b y ≤ groupNo a b x + 1) (hz : groupNo a b z ≤ groupNo a b y + 1) :
    ∃ i : Fin a, ∃ j : Fin b, lowSlot a b y i j = x ∧ highSlot a b y i j = z := by
  have hb : 0 < b := by omega
  have hL := left_bucket (coords ha hab hba x) (coords ha hab hba y) hxy hx
  have hR := right_bucket (coords ha hab hba y) (coords ha hab hba z) hyz hz
  by_cases e : y.val/a = y.val/b
  · simp only [if_pos e] at hL hR
    exact ⟨⟨x.val % a, Nat.mod_lt _ ha⟩, ⟨z.val % b, Nat.mod_lt _ hb⟩,
      by rw [lowSlot,if_pos e,← hL]; exact Nat.div_add_mod x.val a,
      by rw [highSlot,if_pos e,← hR]; exact Nat.div_add_mod z.val b⟩
  · simp only [if_neg e] at hL hR
    exact ⟨⟨z.val % a, Nat.mod_lt _ ha⟩, ⟨x.val % b, Nat.mod_lt _ hb⟩,
      by rw [lowSlot,if_neg e,← hL]; exact Nat.div_add_mod x.val b,
      by rw [highSlot,if_neg e,← hR]; exact Nat.div_add_mod z.val a⟩

private def foldLevel (t g h r : ℕ) := if g = h then r else t-1-r

private lemma fold_twice {t g h r : ℕ} (hr : r < t) :
    foldLevel t g h (foldLevel t g h r) = r := by
  unfold foldLevel
  split <;> omega

private def decode {a b t : ℕ} (c : Code a b t) : Raw :=
  let v := c.1.val
  let x := lowSlot a b v c.2.1 c.2.2.1
  let z := highSlot a b v c.2.1 c.2.2.1
  let f := c.2.2.2
  ((x, foldLevel t (groupNo a b x) (groupNo a b v) (f 0).val),
   (v, (f 1).val - 1),
   (z, foldLevel t (groupNo a b z) (groupNo a b v) ((f 2).val - 2)))

/-- Reflect a layer from a neighboring group. The three resulting layers are weakly
increasing, so adding offsets 0, 1, 2 encodes them as a three-element subset. -/
private lemma encode_bad {a b t : ℕ} (ha : 0 < a) (hab : a ≤ b) (hba : b ≤ a+1)
    (x y z : Pt a b t)
    (hxy : groupNo a b x.1 ≤ groupNo a b y.1) (hyz : groupNo a b y.1 ≤ groupNo a b z.1)
    (pxy : groupNo a b x.1 = groupNo a b y.1 → x.2 ≤ y.2)
    (pyz : groupNo a b y.1 = groupNo a b z.1 → y.2 ≤ z.2)
    (bad : edgeVal t (groupNo a b y.1) (groupNo a b z.1) y.2 z.2 ≤
      edgeVal t (groupNo a b x.1) (groupNo a b y.1) x.2 y.2) :
    ∃ c : Code a b t, decode c = (raw x, raw y, raw z) := by
  let gx := groupNo a b x.1
  let gy := groupNo a b y.1
  let gz := groupNo a b z.1
  change edgeVal t gy gz y.2 z.2 ≤ edgeVal t gx gy x.2 y.2 at bad
  obtain ⟨_,h₁,h₂,_⟩ := edge_spec (t := t) (r := x.2.val) (s := y.2.val) (show gx ≤ gy from hxy)
  obtain ⟨h₃,_,_,h₄⟩ := edge_spec (t := t) (r := y.2.val) (s := z.2.val) (show gy ≤ gz from hyz)
  obtain ⟨hnearL, hsL⟩ := h₂ (by omega)
  obtain ⟨hnearR, hsR⟩ := h₄ (by omega)
  obtain ⟨i,j,hx,hz⟩ := slots ha hab hba x.1 y.1 z.1 hxy hyz hnearL hnearR
  let l := foldLevel t gx gy x.2
  let r := foldLevel t gz gy z.2
  have hl : l ≤ y.2.val := by
    dsimp only [l,foldLevel]
    split
    · exact pxy ‹_›
    · have := hsL ‹_›
      omega
  have hr : y.2.val ≤ r := by
    dsimp only [r,foldLevel]
    split
    · exact pyz (Eq.symm ‹_›)
    · have := hsR (Ne.symm ‹_›)
      omega
  have hr' : r < t := by
    dsimp only [r,foldLevel]
    split <;> have := z.2.isLt <;> omega
  let u : Fin (t+2) := ⟨l, by have := y.2.isLt; omega⟩
  let v : Fin (t+2) := ⟨y.2.val+1, by have := y.2.isLt; omega⟩
  let w : Fin (t+2) := ⟨r+2, by omega⟩
  let f := pack u v w (show l < y.2.val+1 by omega) (show y.2.val+1 < r+2 by omega)
  refine ⟨(y.1,i,j,f), ?_⟩
  change ((_, foldLevel t _ _ l), (_, y.2.val+1-1), (_, foldLevel t _ _ (r+2-2))) = _
  simp only [hx,hz,Nat.add_sub_cancel]
  exact Prod.ext (Prod.ext rfl (fold_twice x.2.isLt))
    (Prod.ext rfl (Prod.ext rfl (fold_twice z.2.isLt)))

/-- Number the vertices in order of group, then layer, then slot. -/
private lemma layout (a b t : ℕ) :
    ∃ e : Fin (a*b*t) ≃ Pt a b t, ∀ u v, u < v →
      groupNo a b (e u).1 ≤ groupNo a b (e v).1 ∧
      (groupNo a b (e u).1 = groupNo a b (e v).1 → (e u).2 ≤ (e v).2) := by
  let key (p : Pt a b t) : ℕ ×ₗ (Fin t ×ₗ Fin (a*b)) :=
    toLex (groupNo a b p.1,toLex (p.2,p.1))
  have hinj : Function.Injective key := by
    intro x y h
    exact Prod.ext (congrArg (fun q ↦ (ofLex (ofLex q).2).2) h)
      (congrArg (fun q ↦ (ofLex (ofLex q).2).1) h)
  let ord : LinearOrder (Pt a b t) := LinearOrder.lift' key hinj
  let e := @Fintype.orderIsoFinOfCardEq (Pt a b t) ord _ (a*b*t) (by simp [Pt])
  refine ⟨e.toEquiv, ?_⟩
  intro u v huv
  have h := @OrderIso.strictMono _ _ _ ord.toPreorder e u v huv
  change key (e u) < key (e v) at h
  rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨h,q⟩
  · exact ⟨h.le,fun eq ↦ (h.ne eq).elim⟩
  · rcases Prod.Lex.toLex_lt_toLex.mp q with q | ⟨q,_⟩
    · exact ⟨h.le,fun _ ↦ q.le⟩
    · exact ⟨h.le,fun _ ↦ q.le⟩

private lemma count_cover {A B C R : Type} [Finite B] [Finite C]
    (f : A → R) (g : B → R) (h : C → R) (hf : Function.Injective f)
    (cover : ∀ x, (∃ y, g y = f x) ∨ ∃ z, h z = f x) :
    Nat.card A ≤ Nat.card B + Nat.card C := by
  classical
  have hex (x : A) : ∃ w : B ⊕ C, Sum.elim g h w = f x := by
    rcases cover x with ⟨y,hy⟩ | ⟨z,hz⟩
    · exact ⟨.inl y,hy⟩
    · exact ⟨.inr z,hz⟩
  choose w hw using hex
  rw [← Nat.card_sum]
  exact Nat.card_le_card_of_injective w fun {x y} eq ↦
    hf ((hw x).symm.trans ((congrArg (Sum.elim g h) eq).trans (hw y)))

/-- Every ordered triple is either good or decodes from one of the exceptional codes. -/
private lemma construction {a b k : ℕ} (ha : 0 < a) (hab : a ≤ b) (hba : b ≤ a+1)
    (hk : k+1 = a+b) (t : ℕ) :
    ∃ l : Edge (a*b*t) → Fin k, (a*b*t).choose 3 ≤
      (goodTriples l).ncard + (a*b)^2 * (t+2).choose 3 := by
  classical
  let n := a*b*t
  obtain ⟨e,he⟩ := layout a b t
  let G (u : Fin n) := groupNo a b (e u).1
  let S (u : Fin n) := (e u).2.val
  have rangeG (u : Fin n) : G u < k := by
    have hb : 0 < b := by omega
    have h₁ : (e u).1.val/a < b := (Nat.div_lt_iff_lt_mul ha).2
      ((e u).1.isLt.trans_eq (Nat.mul_comm a b))
    have h₂ : (e u).1.val/b < a := (Nat.div_lt_iff_lt_mul hb).2 (e u).1.isLt
    dsimp [G,groupNo]
    omega
  let l (p : Edge n) : Fin k := ⟨edgeVal t (G p.val.1) (G p.val.2) (S p.val.1) (S p.val.2),
    ((edge_spec (t := t) (r := S p.val.1) (s := S p.val.2) (he _ _ p.prop).1).2.1).trans_lt
      (rangeG p.val.2)⟩
  refine ⟨l, ?_⟩
  let F (u : Fin n) := raw (e u)
  have injF : Function.Injective F := raw_inj.comp e.injective
  let f (p : Fin 3 ↪o Fin n) : Raw := (F (p 0),F (p 1),F (p 2))
  let g (p : goodTriples l) : Raw := (F p.val.1,F p.val.2.1,F p.val.2.2)
  have inj : Function.Injective f := by
    intro p q h
    have h₀ := injF (congrArg Prod.fst h)
    have h₁ := injF (congrArg (fun r : Raw ↦ r.2.1) h)
    have h₂ := injF (congrArg (fun r : Raw ↦ r.2.2) h)
    ext1 i
    fin_cases i <;> assumption
  have cover (p : Fin 3 ↪o Fin n) :
      (∃ y, g y = f p) ∨ ∃ z : Code a b t, decode z = f p := by
    let x := p 0
    let y := p 1
    let z := p 2
    have xy : x < y := p.strictMono (by decide : (0 : Fin 3) < 1)
    have yz : y < z := p.strictMono (by decide : (1 : Fin 3) < 2)
    by_cases ok : edgeVal t (G x) (G y) (S x) (S y) < edgeVal t (G y) (G z) (S y) (S z)
    · exact Or.inl ⟨⟨(x,y,z),xy,yz,ok⟩,rfl⟩
    · exact Or.inr (encode_bad ha hab hba (e x) (e y) (e z)
        (he _ _ xy).1 (he _ _ yz).1 (he _ _ xy).2 (he _ _ yz).2 (le_of_not_gt ok))
  have h := count_cover f g (@decode a b t) inj cover
  rw [triple_card, Nat.card_coe_set_eq] at h
  simpa only [n,Code,Nat.card_prod,Nat.card_fin,triple_card,pow_two,mul_assoc] using h

private lemma choose_formula (n : ℕ) (hn : 2 ≤ n) :
    6 * (n.choose 3 : ℝ) = (n : ℝ) * (n-1 : ℝ) * (n-2 : ℝ) := by
  have h : 6*n.choose 3 = n*(n-1)*(n-2) := by
    have h := (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
    simpa [Nat.descFactorial_succ,Nat.factorial,mul_comm,mul_left_comm,mul_assoc] using h
  have hr := congrArg (fun m : ℕ ↦ (m : ℝ)) h
  simpa only [Nat.cast_mul,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub hn,
    Nat.cast_ofNat,Nat.cast_one] using hr

private lemma density {d t g : ℕ} (hd : 0 < d) (ht : 3 ≤ t) {ε : ℝ} (he : 0 < ε)
    (hε : 8 < (t : ℝ)*ε) (hc : (d*t).choose 3 ≤ g + d^2 * (t+2).choose 3) :
    1 - 1 / (d : ℝ) - ε < 6 * (g : ℝ) / ((d*t : ℕ) : ℝ)^3 := by
  have dn : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have tn : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hdt : 2 ≤ d*t := by nlinarith
  have h₁ := choose_formula (d*t) hdt
  have h₂ := choose_formula (t+2) (by omega)
  push_cast at h₁ h₂
  have h₃ : ((d*t).choose 3 : ℝ) ≤ g + (d : ℝ)^2 * ((t+2).choose 3 : ℝ) := by
    exact_mod_cast hc
  have h₄ := congrArg (fun x : ℝ ↦ (d : ℝ)^2*x) h₂
  have h₅ : 8 < ε * ((d : ℝ)*t) := by
    calc
      8 < (t : ℝ)*ε := hε
      _ ≤ (t*ε)*d := le_mul_of_one_le_right (by positivity) dn
      _ = _ := by ring
  have h₆ := mul_lt_mul_of_pos_right h₅ (show 0 < (d : ℝ)^2 * t^2 by positivity)
  have h₇ : 0 ≤ (d : ℝ)^2 * t * (t-1 : ℝ) :=
    mul_nonneg (by positivity) (by linarith)
  have h₈ : 0 ≤ (d : ℝ)*t := by positivity
  have h₉ : (1 / (d : ℝ)) * ((d : ℝ)*t)^3 = (d : ℝ)^2 * t^3 := by
    field_simp
  rw [Nat.cast_mul,lt_div_iff₀ (by positivity)]
  nlinarith only [h₁,h₃,h₄,h₆,h₇,h₈,h₉]

end IntervalLabels

open IntervalLabels

theorem OMA.solution : OMA.R_arxiv_2212_13719_R1.H2 := by
  intro k hk ε hε
  let a := (k+1)/2
  let b := (k+2)/2
  have ha : 0 < a := by dsimp [a]; omega
  have hab : a ≤ b := by dsimp [a,b]; omega
  have hba : b ≤ a+1 := by dsimp [a,b]; omega
  have hs : k+1 = a+b := by dsimp [a,b]; omega
  have hd : (k+1)^2 / 4 = a*b := by
    rcases (show b = a ∨ b = a+1 by omega) with e | e
    · have h : (k+1)^2 = 4*(a*b) := by rw [hs,e]; ring
      omega
    · have h : (k+1)^2 = 4*(a*b)+1 := by rw [hs,e]; ring
      omega
  obtain ⟨t,ht⟩ := exists_nat_gt (max 3 (8/ε))
  have ht₀ : (3 : ℝ) < t := lt_of_le_of_lt (le_max_left _ _) ht
  have ht₁ : 3 ≤ t := by exact_mod_cast ht₀.le
  have ht₂ := (div_lt_iff₀ hε).1 (lt_of_le_of_lt (le_max_right _ _) ht)
  obtain ⟨l,hl⟩ := construction ha hab hba hs t
  have hb : 0 < b := by omega
  have htpos : 0 < t := by omega
  refine ⟨a*b*t,by positivity,l,?_⟩
  rw [hd]
  exact density (Nat.mul_pos ha hb) ht₁ hε ht₂ hl
