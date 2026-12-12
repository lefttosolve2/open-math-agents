import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1_H2_R1

-- Step Erdos556.erdos_556.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos556.erdos_556.R1.H2.R1.H2.R1
-- Credit: @para1lel

/-
R(C₇,C₇) ≤ 13. We use a direct proof of this special case of the
classical cycle Ramsey theorem of Faudree–Schelp and Rosta. It even
allows the two graphs to overlap.

1. A monochromatic K₄,₃ would force a monochromatic C₇ (lemma no43).
2. Around any red six-cycle, each exterior vertex has one of five
   minimal blue contact patterns. Four contacts of the same parity
   would give the forbidden biclique. The other possibilities give a
   blue path of length six between any two exterior vertices. Thus the
   seven exterior vertices span a red clique (lemma no_hex).
3. A finite decision tree on eight vertices gives a monochromatic
   six-cycle, using the fact that some vertex sees six neighbours in a
   common colour. The 907 leaves include six-cycle witnesses.
-/

namespace CycleSeven
open Finset
open SimpleGraph
open scoped SimpleGraph

variable {V : Type} {R B : V → V → Prop}

private structure Safe (R : V → V → Prop) : Prop where
  sym : ∀ {a b}, R a b → R b a
  ne : ∀ {a b}, R a b → a ≠ b
  no : ∀ {a b c d e f g}, [a,b,c,d,e,f,g].Nodup →
    R a b → R b c → R c d → R d e → R e f → R f g → R g a → False

private structure Paint (R B : V → V → Prop) : Prop where
  red : Safe R
  blue : Safe B
  edge : ∀ {x y}, x ≠ y → R x y ∨ B x y

private lemma Paint.flip (p : Paint R B) : Paint B R :=
  ⟨p.blue, p.red, fun h => (p.edge h).symm⟩

private lemma Paint.get (p : Paint R B) {x y} (h : x ≠ y) (b : ¬ B x y) : R x y :=
  (p.edge h).resolve_right b

private lemma pick {s : Finset V} {n : ℕ} (h : n ≤ s.card) :
    ∃ v : Fin n → V, Function.Injective v ∧ ∀ i, v i ∈ s := by
  let f := (Finset.equivFinOfCardEq (s := s) rfl).symm
  exact ⟨fun i => (f (Fin.castLE h i)).val,
    Subtype.val_injective.comp (f.injective.comp (Fin.castLE_injective h)),
    fun i => (f (Fin.castLE h i)).property⟩

private lemma triple {s : Finset V} (h : 3 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨v,hv,mem⟩ := pick h
  exact ⟨_,mem 0,_,mem 1,_,mem 2,hv.ne (by decide),hv.ne (by decide),hv.ne (by decide)⟩

private lemma extra {s : Finset V} (h : 4 ≤ s.card) (a b : V) :
    ∃ c ∈ s, ∃ d ∈ s, c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b := by
  classical
  have hs : 2 ≤ ((s.erase a).erase b).card := by
    rw [card_erase_eq_ite, card_erase_eq_ite]
    split_ifs <;> omega
  obtain ⟨v,hv,mem⟩ := pick hs
  obtain ⟨cb,ca,hc⟩ := (show v 0 ≠ b ∧ v 0 ≠ a ∧ v 0 ∈ s by simpa using mem 0)
  obtain ⟨db,da,hd⟩ := (show v 1 ≠ b ∧ v 1 ≠ a ∧ v 1 ∈ s by simpa using mem 1)
  exact ⟨_, hc, _, hd, hv.ne (by decide), ca, cb, da, db⟩

/-- An edge inside the four-vertex shore closes a seven-cycle. -/
private lemma shore (h : Safe B) {s t : Finset V} (hs : 4 ≤ s.card) (ht : 3 ≤ t.card)
    (cross : ∀ x ∈ s, ∀ y ∈ t, B x y) {a b} (ha : a ∈ s) (hb : b ∈ s) : ¬ B a b := by
  intro ab
  obtain ⟨c,hc,d,hd,cd,ca,cb,da,db⟩ := extra hs a b
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := triple ht
  have apart : ∀ i ∈ s, ∀ j ∈ t, i ≠ j := fun i hi j hj => h.ne (cross i hi j hj)
  have ne := h.ne ab
  refine h.no ?_ ab (cross b hb x hx) (h.sym (cross c hc x hx)) (cross c hc y hy)
    (h.sym (cross d hd y hy)) (cross d hd z hz) (h.sym (cross a ha z hz))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  grind

/-- A vertex outside the biclique cannot touch both shores in its colour. -/
private lemma outside (h : Safe B) {s t : Finset V} (hs : 4 ≤ s.card) (ht : 3 ≤ t.card)
    (cross : ∀ x ∈ s, ∀ y ∈ t, B x y) {x e a} (xs : x ∉ s) (xt : x ∉ t)
    (he : e ∈ s) (ha : a ∈ t) (xe : B x e) : ¬ B x a := by
  classical
  intro xa
  obtain ⟨c,hc,d,hd,cd,ce,_,de,_⟩ := extra hs e e
  have hw : 2 ≤ (t.erase a).card := by rw [card_erase_of_mem ha]; omega
  obtain ⟨v,hv,mem⟩ := pick hw
  obtain ⟨ya,hy⟩ := mem_erase.mp (mem 0)
  obtain ⟨za,hz⟩ := mem_erase.mp (mem 1)
  have yz : v 0 ≠ v 1 := hv.ne (by decide)
  have apart : ∀ i ∈ s, ∀ j ∈ t, i ≠ j := fun i hi j hj => h.ne (cross i hi j hj)
  refine h.no ?_ xe (cross e he _ hy) (h.sym (cross c hc _ hy)) (cross c hc _ hz)
    (h.sym (cross d hd _ hz)) (cross d hd a ha) (h.sym xa)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  grind

private lemma same_contact (h : Safe B) {s t u : Finset V} (hu : 4 ≤ u.card)
    (cross : ∀ x ∈ s, ∀ y ∈ t, B x y) (cl : ∀ x ∈ u, ∀ y ∈ u, x ≠ y → B x y)
    (us : ∀ x ∈ u, x ∉ s) (ut : ∀ x ∈ u, x ∉ t) {a} (ha : a ∈ t) ⦃x y e f⦄
    (hx : x ∈ u) (hy : y ∈ u) (xy : x ≠ y) (he : e ∈ s) (hf : f ∈ s)
    (xe : B x e) (yf : B y f) : e = f := by
  by_contra ef
  obtain ⟨c,hc,d,hd,cd,cx,cy,dx,dy⟩ := extra hu x y
  have se : ∀ i ∈ u, ∀ j ∈ s, i ≠ j := by intro i hi j hj eq; exact us i hi (eq ▸ hj)
  have te : ∀ i ∈ u, ∀ j ∈ t, i ≠ j := by intro i hi j hj eq; exact ut i hi (eq ▸ hj)
  have ea := h.ne (cross e he a ha)
  have fa := h.ne (cross f hf a ha)
  refine h.no ?_ xe (cross e he a ha) (h.sym (cross f hf a ha)) (h.sym yf)
    (cl _ hy _ hc cy.symm) (cl _ hc _ hd cd) (cl _ hd _ hx dx)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  grind

/-- A monochromatic 4 by 3 biclique is impossible. At least four of
its six exterior vertices have blue contact with the long shore. They
form a blue clique, with all contacts at one vertex of the long shore. -/
private lemma no43 [Fintype V] (hv : Fintype.card V = 13) (p : Paint R B)
    {s t : Finset V} (hs : s.card = 4) (ht : t.card = 3)
    (cross : ∀ x ∈ s, ∀ y ∈ t, B x y) : False := by
  classical
  have red : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → R x y := by
    intro x hx y hy ne
    exact p.get ne (shore p.blue hs.ge ht.ge cross hx hy)
  have st : Disjoint s t := disjoint_left.mpr fun x hx hy => p.blue.ne (cross x hx x hy) rfl
  let w := (s ∪ t)ᶜ
  have hw : w.card = 6 := by
    rw [show w = (s ∪ t)ᶜ from rfl, card_compl, card_union_of_disjoint st,hv,hs,ht]
  let touches := fun x => ∃ e ∈ s, B x e
  let u := w.filter touches
  let v := w.filter fun x => ¬ touches x
  have split : u.card + v.card = 6 := (card_filter_add_card_filter_not touches).trans hw
  have nots {x} (hx : x ∈ w) : x ∉ s := fun h => mem_compl.mp hx (mem_union_left _ h)
  have nott {x} (hx : x ∈ w) : x ∉ t := fun h => mem_compl.mp hx (mem_union_right _ h)
  have vs : ∀ x ∈ s, ∀ y ∈ v, R x y := by
    intro x hx y hy
    obtain ⟨hyw,hn⟩ := mem_filter.mp hy
    exact p.red.sym (p.get (by rintro rfl; exact nots hyw hx) (fun b => hn ⟨_,hx,b⟩))
  obtain ⟨e₀,h₀,e₁,h₁,_,_,ne,_,_⟩ := triple (by omega : 3 ≤ s.card)
  have hu : 4 ≤ u.card := by
    by_contra h
    exact shore p.red hs.ge (by omega : 3 ≤ v.card) vs h₀ h₁ (red _ h₀ _ h₁ ne)
  have us : ∀ x ∈ u, x ∉ s := fun _ hx => nots (mem_filter.mp hx).1
  have ut : ∀ x ∈ u, x ∉ t := fun _ hx => nott (mem_filter.mp hx).1
  have ua : ∀ x ∈ u, ∀ a ∈ t, R x a := by
    intro x hx a ha
    obtain ⟨e,he,b⟩ := (mem_filter.mp hx).2
    exact p.get (by rintro rfl; exact ut _ hx ha)
      (outside p.blue hs.ge ht.ge cross (us _ hx) (ut _ hx) he ha b)
  have cl : ∀ x ∈ u, ∀ y ∈ u, x ≠ y → B x y := by
    intro x hx y hy ne
    exact p.flip.get ne (shore p.red hu ht.ge ua hx hy)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < t.card by omega)
  obtain ⟨x,hx,y,hy,_,_,xy,_,_⟩ := triple (by omega : 3 ≤ u.card)
  obtain ⟨e,he,xe⟩ := (mem_filter.mp hx).2
  obtain ⟨f,hf,yf⟩ := (mem_filter.mp hy).2
  have same := same_contact p.blue hu cross cl us ut ha
  have fe := same hx hy xy he hf xe yf
  subst f
  have only : ∀ z ∈ u, ∀ d ∈ s, B z d → e = d := by
    intro z hz d hd zd
    by_cases h : x = z
    · subst z
      exact same hy hx xy.symm he hd yf zd
    exact same hx hz h he hd xe zd
  have ze : ∀ z ∈ u, B z e := by
    intro z hz
    obtain ⟨d,hd,b⟩ := (mem_filter.mp hz).2
    rwa [only z hz d hd b]
  by_cases hv' : 0 < v.card
  · obtain ⟨k,hk⟩ := card_pos.mp hv'
    let q : Finset V := {k,e,x,y}
    have ku : k ∉ u := fun h => (mem_filter.mp hk).2 (mem_filter.mp h).2
    have hq : 4 ≤ q.card := by
      have ke : k ≠ e := p.red.ne (vs e he k hk) |>.symm
      have kx : k ≠ x := by grind
      have ky : k ≠ y := by grind
      have ex : e ≠ x := (p.blue.ne xe).symm
      have ey : e ≠ y := (p.blue.ne yf).symm
      simp [q,ke,kx,ky,ex,ey,xy]
    have qs : ∀ z ∈ q, ∀ d ∈ s.erase e, R z d := by
      intro z hz d hde
      obtain ⟨ne,hd⟩ := mem_erase.mp hde
      simp only [q,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact p.red.sym (vs _ hd _ hk)
      · exact red _ he _ hd ne.symm
      · exact p.get (by rintro rfl; exact us _ hx hd) (fun b => ne (only _ hx _ hd b).symm)
      · exact p.get (by rintro rfl; exact us _ hy hd) (fun b => ne (only _ hy _ hd b).symm)
    exact shore p.red hq (by rw [card_erase_of_mem he,hs] : 3 ≤ (s.erase e).card)
      qs (by simp [q] : e ∈ q) (by simp [q] : k ∈ q) (vs _ he _ hk)
  · obtain ⟨z,hz,mem⟩ := pick (by omega : 6 ≤ u.card)
    have ne (i) : z i ≠ e := p.blue.ne (ze _ (mem i))
    have adj (i j) (h : i ≠ j) := cl _ (mem i) _ (mem j) (hz.ne h)
    refine p.blue.no ?_ (adj 0 1 (by decide)) (adj 1 2 (by decide)) (adj 2 3 (by decide))
      (adj 3 4 (by decide)) (adj 4 5 (by decide)) (ze _ (mem 5)) (p.blue.sym (ze _ (mem 0)))
    simp [hz.eq_iff,ne]

/-- The first two types see an entire parity class of the six-cycle.
The other three see all vertices except an antipodal pair. -/
private def masks : Fin 5 → ℕ := ![21,42,54,45,27]
private def sees (a : Fin 5) (i : Fin 6) := (masks a).testBit i.val
private def kind (a : Fin 5) : Fin 3 := if a = 0 then 0 else if a = 1 then 1 else 2

private def fits (x y z t : Fin 3) : Bool :=
  (z == 2 && t == 2) ||
  (x != 1 && y != 1 && z != 1 && t != 1) ||
  (x != 0 && y != 0 && z != 0 && t != 0) ||
  ((x != y) && (z == 2 || t == 2))

private def links (x y z t : Fin 5) (a b c : Fin 6) : Bool :=
  a != b && b != c && a != c && sees x a && sees z a &&
    sees z b && sees t b && sees t c && sees y c

/-- Each byte gives three cycle positions in base six. Either order of
the two interior vertices is allowed. -/
private def lookup (x y z t : Fin 5) :=
  let key := ((x.val*5 + y.val)*5 + z.val)*5 + t.val
  (0x726d967291367830369c190d9d8b0d1313af8b003c7830009c725a4e72605a78c0c64b190dc18b0d131367c7008478c00060965a4eba6036c030369c4ec19dbe9da35b67c7003cc030009c72c6ba723c36783036788579c18b3072c7bdc7003c78300000965a4e1360a25a9c139c190d9d670d1313670000604c9c009c7236967293367830369c082098741a09219945003c7830009c725a4e72606e78c0c64b0820bc741a092151bd008478c00060965a4eba6036c030369c983098bca1996951bd003cc030009c72c6ba723c3678303678748cbc74307736bdbd003c78300000965a4e0960a25a9c219c082098511a0921510000929c9c009c6d6d197691266e443892190d9d8b0d1313af8b00266e3e00926d4961c7496e6e0dc84d190dc18b0d131367c7006e6ece001a914961c74926b644389298c19dbc9da35b67c70026b63e00926d6dcdc726266e44386e8579c18b3e77c78bc700266e3e000091496113499214b01392190d9d670d1313670000924c0d00926d6d991391270f334593190d9d8b0d1313af8b0091930d00006d4961c749714bc3134b190dc18b0d131367c700494b0d0000914961c749274b33454b9bc19d679da35b67c700494b9d00006d6dcdc70027b73345008579c18b0077c7bdc70000000000009149611349934b9f134b190d9d670d1313670000494b0d0000727096723c367830369c082098741a72367400003c7830009c725a4e72606e78c0c6780820bc741a72c67400008478c00060965a4eba6036c030369c98c498bc30ba36bc00003cc030009c72c6ba723c3678303678748cbc743072367400003c78300000965a4e0060a25a9c009c082098001a0000000000924c9c009c >>> (8*key)) &&& 255

private def pos (n : ℕ) : Fin 6 := ⟨n%6, by omega⟩

private lemma bridges : ∀ x y z t : Fin 5,
    fits (kind x) (kind y) (kind z) (kind t) →
    let n := lookup x y z t
    let a := pos n
    let b := pos (n/6)
    let c := pos (n/36)
    links x y z t a b c = true ∨ links x y t z a b c = true := by
  decide +kernel

private lemma row : ∀ a b c d e f : Bool, (a || b) → (b || c) → (c || d) →
    (d || e) → (e || f) → (f || a) →
    ∃ k : Fin 5, ∀ i : Fin 6, sees k i → ![a,b,c,d,e,f] i = true := by
  decide +kernel

private lemma col : ∀ a : Fin 3, a ≠ 2 →
    ∃ i j k : Fin 6, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ r : Fin 5, kind r = a → sees r i = true ∧ sees r j = true ∧ sees r k = true := by
  decide +kernel

private lemma row_fit : ∀ x y : Fin 3, (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0) ∨
    ∃ a : Fin 3, a ≠ 2 ∧ ∀ z t, z ≠ a → t ≠ a → fits x y z t = true := by
  decide +kernel

private def Hex (R : V → V → Prop) (v : Fin 6 → V) : Prop :=
  Function.Injective v ∧ R (v 0) (v 1) ∧ R (v 1) (v 2) ∧ R (v 2) (v 3) ∧
    R (v 3) (v 4) ∧ R (v 4) (v 5) ∧ R (v 5) (v 0)

private lemma contacts (p : Paint R B) {v : Fin 6 → V} (h : Hex R v) {x}
    (hx : ∀ i, x ≠ v i) : ∃ k, ∀ i, sees k i → B x (v i) := by
  classical
  obtain ⟨inj,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  have hit (i j : Fin 6) (hn : R x (v i) → R x (v j) → False) :
      (decide (B x (v i)) || decide (B x (v j))) = true := by
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    by_contra! h
    exact hn (p.get (hx i) h.1) (p.get (hx j) h.2)
  let r := fun i => decide (B x (v i))
  obtain ⟨k,hk⟩ := row (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)
    (hit 0 1 (fun a b => p.red.no (by simp [hx,inj.eq_iff]) b h₁ h₂ h₃ h₄ h₅ (p.red.sym a)))
    (hit 1 2 (fun a b => p.red.no (by simp [hx,inj.eq_iff]) b h₂ h₃ h₄ h₅ h₀ (p.red.sym a)))
    (hit 2 3 (fun a b => p.red.no (by simp [hx,inj.eq_iff]) b h₃ h₄ h₅ h₀ h₁ (p.red.sym a)))
    (hit 3 4 (fun a b => p.red.no (by simp [hx,inj.eq_iff]) b h₄ h₅ h₀ h₁ h₂ (p.red.sym a)))
    (hit 4 5 (fun a b => p.red.no (by simp [hx,inj.eq_iff]) b h₅ h₀ h₁ h₂ h₃ (p.red.sym a)))
    (hit 5 0 (fun a b => p.red.no (by simp [hx,inj.eq_iff]) b h₀ h₁ h₂ h₃ h₄ (p.red.sym a)))
  refine ⟨k, fun i hi => ?_⟩
  have h := hk i hi
  fin_cases i <;> simpa [r] using h

private lemma odd_bridge (p : Paint R B) {v : Fin 6 → V} (hv : Function.Injective v)
    {w : Finset V} {r : V → Fin 5} (sep : ∀ x ∈ w, ∀ i, x ≠ v i)
    (contact : ∀ x ∈ w, ∀ i, sees (r x) i → B x (v i))
    {x y z t} (hx : x ∈ w) (hy : y ∈ w) (hz : z ∈ w) (ht : t ∈ w)
    (xy : x ≠ y) (zt : z ≠ t) (zx : z ≠ x) (zy : z ≠ y) (tx : t ≠ x) (ty : t ≠ y)
    (fit : fits (kind (r x)) (kind (r y)) (kind (r z)) (kind (r t))) : R x y := by
  apply p.get xy
  intro b
  have bad : ∀ u ∈ w, ∀ q ∈ w, u ≠ q → u ≠ x → u ≠ y → q ≠ x → q ≠ y →
      ∀ i j k, links (r x) (r y) (r u) (r q) i j k → False := by
    intro u hu q hq uq ux uy qx qy i j k l
    simp only [links,Bool.and_eq_true,bne_iff_ne] at l
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨ij,jk⟩,ik⟩,xi⟩,ui⟩,uj⟩,qj⟩,qk⟩,yk⟩ := l
    refine p.blue.no ?_ (contact _ hx _ xi) (p.blue.sym (contact _ hu _ ui))
      (contact _ hu _ uj) (p.blue.sym (contact _ hq _ qj)) (contact _ hq _ qk)
      (p.blue.sym (contact _ hy _ yk)) (p.blue.sym b)
    have sx := sep _ hx
    have sy := sep _ hy
    have su := sep _ hu
    have sq := sep _ hq
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,hv.eq_iff]
    grind
  rcases bridges _ _ _ _ fit with h|h
  · exact bad _ hz _ ht zt zx zy tx ty _ _ _ h
  · exact bad _ ht _ hz zt.symm tx ty zx zy _ _ _ h

private lemma outside_red (p : Paint R B) {w : Finset V} (hw : w.card = 7)
    {r : V → Fin 5} (few : ∀ a : Fin 3, a ≠ 2 → (w.filter fun x => kind (r x) = a).card ≤ 3)
    (path : ∀ x ∈ w, ∀ y ∈ w, ∀ z ∈ w, ∀ t ∈ w,
      x ≠ y → z ≠ t → z ≠ x → z ≠ y → t ≠ x → t ≠ y →
      fits (kind (r x)) (kind (r y)) (kind (r z)) (kind (r t)) → R x y) : False := by
  have many (a : Fin 3) (ha : a ≠ 2) : 4 ≤ (w.filter fun x => ¬ kind (r x) = a).card := by
    have h := card_filter_add_card_filter_not (s := w) (fun x => kind (r x) = a)
    have h' := few a ha
    omega
  have clique (x : V) (hx : x ∈ w) (y : V) (hy : y ∈ w) (xy : x ≠ y) : R x y := by
    rcases row_fit (kind (r x)) (kind (r y)) with h | ⟨a,ha,h⟩
    · obtain ⟨z,hz,hz'⟩ : ∃ z ∈ w, kind (r z) = 2 := by
        by_contra! hm
        have inc : (w.filter fun x => kind (r x) ≠ 0) ⊆ (w.filter fun x => kind (r x) = 1) := by
          intro j hj
          obtain ⟨hj,hj'⟩ := mem_filter.mp hj
          exact mem_filter.mpr ⟨hj,by have := hm j hj; omega⟩
        exact (by decide : ¬ (4 : ℕ) ≤ 3) ((many 0 (by decide)).trans
          ((card_le_card inc).trans (few 1 (by decide))))
      obtain ⟨t,ht,u,hu,tu,tx,ty,ux,uy⟩ := extra (by omega : 4 ≤ w.card) x y
      have other : ∃ j ∈ w, z ≠ j ∧ j ≠ x ∧ j ≠ y := by
        by_cases e : z = t
        · exact ⟨u,hu,e ▸ tu,ux,uy⟩
        exact ⟨t,ht,e,tx,ty⟩
      obtain ⟨j,hj,zj,jx,jy⟩ := other
      apply path _ hx _ hy _ hz _ hj xy zj (by grind) (by grind) jx jy
      rcases h with ⟨h,h'⟩ | ⟨h,h'⟩ <;> simp [fits,h,h',hz']
    · obtain ⟨z,hz,t,ht,zt,zx,zy,tx,ty⟩ := extra (many a ha) x y
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      obtain ⟨ht,ht'⟩ := mem_filter.mp ht
      exact path _ hx _ hy _ hz _ ht xy zt zx zy tx ty (h _ _ hz' ht')
  obtain ⟨z,hz,mem⟩ := pick hw.ge
  have adj (i j) (h : i ≠ j) := clique _ (mem i) _ (mem j) (hz.ne h)
  refine p.red.no ?_ (adj 0 1 (by decide)) (adj 1 2 (by decide)) (adj 2 3 (by decide))
    (adj 3 4 (by decide)) (adj 4 5 (by decide)) (adj 5 6 (by decide)) (adj 6 0 (by decide))
  simp [hz.eq_iff]

private lemma no_hex [Fintype V] (hv : Fintype.card V = 13) (p : Paint R B)
    {v} (h : Hex R v) : False := by
  classical
  let w := (univ.image v)ᶜ
  have hw : w.card = 7 := by
    rw [show w = (univ.image v)ᶜ from rfl,card_compl,card_image_of_injective _ h.1,hv,card_univ]
    decide
  have sep : ∀ x ∈ w, ∀ i, x ≠ v i := by
    intro x hx i e
    exact mem_compl.mp hx (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
  have choice (x) (hx : x ∈ w) : ∃ k, ∀ i, sees k i → B x (v i) :=
    contacts p h (sep _ hx)
  choose! r hr using choice
  apply outside_red (r := r) p hw
  · intro a ha
    by_contra! hh
    obtain ⟨i,j,k,ij,ik,jk,q⟩ := col a ha
    obtain ⟨z,hz,mem⟩ := pick (show 4 ≤ (w.filter fun x => kind (r x) = a).card from hh)
    apply no43 hv p (s := univ.image z) (t := {v i,v j,v k})
    · rw [card_image_of_injective _ hz,card_univ,Fintype.card_fin]
    · simp [h.1.eq_iff,ij,ik,jk]
    intro x hx y hy
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    obtain ⟨hx',he⟩ := mem_filter.mp (mem b)
    obtain ⟨si,sj,sk⟩ := q _ he
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact hr _ hx' _ si
    · exact hr _ hx' _ sj
    · exact hr _ hx' _ sk
  · exact fun _ hx _ hy _ hz _ ht => odd_bridge p h.1 sep hr hx hy hz ht

/- A small finite starter for a monochromatic six-cycle. Pick a vertex
with six same-colour neighbours, then one more vertex. A binary decision
tree on their as yet uncoloured pairs either supplies a six-cycle or asks
for the colour of a new pair. The search is only used to produce the
certificate. Each branch and each leaf is checked in the kernel. -/
private def at8 (t k : ℕ) : Fin 8 := ⟨(t >>> (3*k)) % 8,by omega⟩
private def addr (i j : Fin 8) := 8*i.val+j.val
private def put (r : ℕ) (i j : Fin 8) := r ||| 2^addr i j ||| 2^addr j i
private def bit (r : ℕ) (i j : Fin 8) := r.testBit (addr i j)
private def stores (R : V → V → Prop) (v : Fin 8 → V) (r : ℕ) :=
  ∀ i j, bit r i j → R (v i) (v j)

private lemma put_ok (h : Safe R) {v : Fin 8 → V} {r} (hr : stores R v r) {i j}
    (e : R (v i) (v j)) : stores R v (put r i j) := by
  intro x y b
  simp only [bit,put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at b
  rcases b with (b|b)|b
  · exact hr _ _ b
  · unfold addr at b
    rwa [show x = i by omega,show y = j by omega]
  · unfold addr at b
    rw [show x = j by omega,show y = i by omega]
    exact h.sym e

private def leaf (r : ℕ) (i j k l m n : Fin 8) :=
  decide [i,j,k,l,m,n].Nodup && bit r i j && bit r j k && bit r k l &&
    bit r l m && bit r m n && bit r n i

private lemma leaf_ok [Fintype V] (hv : Fintype.card V = 13) (p : Paint R B)
    {v : Fin 8 → V} (inj : Function.Injective v) {r} (hr : stores R v r) {i j k l m n}
    (ok : leaf r i j k l m n) : False := by
  simp only [leaf,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨nd,ij⟩,jk⟩,kl⟩,lm⟩,mn⟩,ni⟩ := ok
  apply no_hex hv p (v := ![v i,v j,v k,v l,v m,v n])
  refine ⟨?_,hr i j ij,hr j k jk,hr k l kl,hr l m lm,hr m n mn,hr n i ni⟩
  rw [← List.nodup_ofFn]
  simpa [List.ofFn_succ,inj.eq_iff] using nd

private def test6 (r t : ℕ) :=
  leaf r (at8 t 0) (at8 t 1) (at8 t 2) (at8 t 3) (at8 t 4) (at8 t 5)

private def span (t : ℕ) := (t >>> 7) &&& 65535
private def branchL (t : ℕ) := (t >>> 23) &&& (2^span t - 1)
private def branchR (t : ℕ) := t >>> (23 + span t)

private def visit : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | d+1,r,b,t =>
    if t.testBit 0 then
      if t.testBit 1 then test6 b (t >>> 2) else test6 r (t >>> 2)
    else
      let i := at8 (t >>> 1) 1
      let j := at8 (t >>> 1) 0
      i != j && visit d (put r i j) b (branchL t) && visit d r (put b i j) (branchR t)

private lemma visit_ok [Fintype V] (hv : Fintype.card V = 13) (p : Paint R B)
    {v : Fin 8 → V} (inj : Function.Injective v) {d r b t : ℕ} (hr : stores R v r)
    (hb : stores B v b) (h : visit d r b t) : False := by
  induction d generalizing r b t with
  | zero => simp [visit] at h
  | succ d ih =>
    rw [visit] at h
    split at h
    · split at h
      · exact leaf_ok hv p.flip inj hb h
      · exact leaf_ok hv p inj hr h
    · simp only [Bool.and_eq_true,bne_iff_ne] at h
      rcases p.edge (inj.ne h.1.1) with e|e
      · exact ih (put_ok p.red hr e) hb h.1.2
      · exact ih hr (put_ok p.blue hb e) h.2

private def star := put (put (put (put (put (put 0 0 1) 0 2) 0 3) 0 4) 0 5) 0 6
private lemma star_ok : ∀ i j, bit star i j → (i = 0 ∧ j ≠ 0 ∧ j ≠ 7) ∨
    (j = 0 ∧ i ≠ 0 ∧ i ≠ 7) := by decide +kernel

private lemma tree : ∃ t, visit 23 star 0 t = true := by
  exact ⟨0x79533f9933fab33cf533df933df133e5eb3f8c41001339ba8420028b801a54004a6ef4a4200266b3b0840051d008a18013f7956ecff2acf3e4cfa1ac2002863b31080099c00697401286aa7e1e6f4840050d6f610800a18006adda5e820028bb4bd840051f00cb5e031799e2acf7ccd7f44cfdf904004f7001f5eecc82002732579040051e005f3af9aa7be667cfaa7b162100143966e820028bbfa208009be009499bd88200297803ab758b30800a3cca52100143402d6a009ad602e24af1aa7f32a7ed6a7f16a7f9aa7a66420026f22ec84005170034a89bb210014dc017efae8c840052e008accd3b47fa2a7b76420027b800f9f5a32100139919c8200287322e040050a65190800a2801145804d6e2f99aecf9afccd1ebfa2e565040051d66c4100135000d2525ec840051f005fcade9610014dd9bd04004d7009fdef2ac7d2f6bdec6ba77610014dc007efacddaefcc840053767e90800a3e006abd4e7020028e00458e666c0800a4aa5e41001458032ef2ef1afb571fcb9af3ba08009ae003e39376420028f802537694b0800a4a9a9610014b94bd020028f3466840051c00b5cc049a340e8e5bc4f1fc6b1f39e9fe729f78e9f295840051d001fca8af6100147dbd5020029b80302f74f43faf43fb9c3c5a90800a5cfaa420026f801a5d45e90800a5e00bf5da2a420029332a6040050c00a01a024259e5ccfee68f7768fc5484004cd72f4100135dbd8820029baf71040051f005f5ee5442002650044e56aa30800a5caa32100142c0328e010614799a3f99d3fd2b5cdeb5e37a0800a5e003f5deccd7bd44200297b754840051700356ec6a81001450022c6b156040052562ab0800a3a019729e568f63c8fd5884004d657310800a3800697559884004e54c6a0800a1aa8e810014280229300bb4e78d63fc9d3df1a3d7e210013bc007dbbc6a080099aabc420026e802f4e79723c7aa0800a5cce5410014959c5420028a00255c78d63e53b3c5eb3c7510800a3afd44200277a3e88400517004a3ece2210014519c2820028600455c54730800a1cccaa100142c032c52ce99feb19fd8d1fd510800994f5e8200277801a2e55f30800a6ecfaa100147c01d2ba559840052579521001335567020028e2acc840050b00dfac05177818eaaa5ed1e5e99fb561fe6a1fa761e2ac840051d001fa8ccaa1001478012aa80300b0075949bb479ba67f5a8795941001475622c20028a001a8b004a94bda87bd387ddaa7cd7a7ce541001478007eaaeed1e97108009dcc5c4100142dcc504004ca00499c011470027ea23dd1fdcd1f9a908009dcc6c6100143800d2e3d2908009bcd294100142801d26809aa601a0cabbb47fab47f7347ce981001478007ee801a8d7d635fba35fd533fd5c5d88b0800a28d2b2100147400d45acc8840051669510800a2a00eb98022d2bb571fea99fe6a9e5f9ae971040051458ca0800a4a006a3519c820028b00300b670a0800a3c011639518c20028a805b1c016214ddaa7deb47fa347ab8420026e2ba108009cc006875aa30200285002f9577153dc620800a28b8c610014710ea820028a80254e4bf35fce23eb0a0800a14003f95a98c20028e21b9840051e6a620800a2800eb34052f701878c5dd33ebd33cbd33fe5210013954cec200286001a4e4ee90800a3a00bf35f4acf74ec200293359d84005256afc0800a3a0095b9f4ad7ba94f8bf02002872774840050d00353ad3b210014996764200292a9d908009a801152c0584fbd8d1fead1fb3a08009bad67410014b800d32bdea3de32100132d9ce820028f2af184005150049b8dec679d16100142d8af02002872ce8840052573a21001370017e50085177b133fb1a3ded43ebd43cfa90800a5c9f14100143800d46a765040051f4e8b0800a2e00eb29bc6420028e00504b4bda3fb1a3eee20800a38003f7dbc442002850025547a9e3d9f30800a3cb3e21001439bca820028a8025657b933ef0b0800a16b78420026b2ef0840052e004a18036fddd3d0ff350f53d0f7350f3ea8200297000fd57a5479d52100145579484004e566f4100132d8de820028727a5040050a00741a0169dc0328bbeae1e6a99fdea08009aa9f32100142c00d3bb3be040051d4f730800a5cce7a1001470022af26ad1ef88840050a77c41001375af8820029700251477953dc9c3e8fd0800a38ba7610014b800d4faf9904005165f330800a3cd3d41001455a7a42002868050667d5a3f7447d2b47dec210014956f084004d60034a8bf4210014997c2c200285b7a6040050d5f8c0800a1c013fdddf084004dd5f0a0800a14d7c210014b803d4601bbef0d19ceeacc7eb4a7eecc7ee6a7b17678b561001451aa64200285801aae655c0800a3800c075ba94fa5e8ff4acfecccf9d4420028f000fdd7d1d3d5190800a388ab2100147400d45803aca553b0800a4e01415156ec20029bb2bd840052f00e13e02c459ec78fd478fe578f13a420028ea9e908009ce0069513f484004df005f5ecd5210014791aa420028e004fcd0222aad3d67eecc7fa547f2ac7cbb21001458007e52aec84005156e990800a6e00c07c01d65be951f7b11fd991fd999f3aa040051e45590800a16006a595a842002860030140075aad2f67ee5c7ef587faa878ea210014555c4420028a001a9e474a0800a1aae14100143001d6e3568840052e00a096afa2100147c032e5374e84005370177baf6667cd7810014793a64200285801aa777a53f8f53dce23df130800a289da2100142800d53af4e040051c6bda0800a5c00eb7d9af420028f35e9080099a016bbc0c3ebba971fad59f59d9e5dd9f7898400537001fcede5679bb410014dda768200293801a9f0075acd132100142da27420028e805b146eec3eb3b3fb943cc990800a2cd13210014517a6420029780254b00603afaa87fab87f94a7faa4200266a65584005160034ba99f41001479a3e820028e003a9568bb0800a2801407d374c20029bb4e98400527014c2ef2e47eee47ea5c7ad421001450007eeb5e108009ae9f8420026f802fa768530800a149e8420026f35a108009ac016831dc58fe558fa768200293800fdf75633f8ab3dd3a0800a4e003f5d32642002858025564d5a0800a3a9aa61001455746820028e2e89840051400e15c079e99d6b0fd4d4fd58cfdeb0ff58cf3f884004f7001f3e89e210014780128aa2c5840050b46b10800a380115500280b2cdd9eeee1fbd61feb11e3c5040050a44f10800a28006a793a6420029380301c007596f2e47fa547a9f81001454007f3beb108009acc5761001428017efb5f108009ee02165dd6b0fead0faf484004ef001f2ea72610014598d4c20028a802fcd7d623f7623f5ac3d6b10800a2c003f75af884004d74fe2100137c017dba629840050a4e621001371a9884004d400b44c95f478ef47fa5479cc420027327f108009ee006871fb884004ef005ebef9d47fa547ef88f13c420028a2f3108009ce0068980126f2f7108009ded7c420027b8044974ee21001375ab884004d55c5a0800a16b8a61001428057773e529ebde2fe762f5e108009ae003e9d0d6820028ea1a98400515005f9acfd8bbf1810014bd3f884004df6be2100135c0127ba1cd040051e43930800a2cc63410014718c4c20028a00900c058b1cf1667f1e47f5e8f7bc8f63e820028f800fd75cfa3cbda0800a3ee5e820026b801a6f0074b8d4a4200266b589840052e00b4a8fdc8f7bc8ff388f39484004dc6a521001351bca420029b8024cd005f5cef447ef547ee2c7be621001439ac6820028e001aae695a0800a3ad3d4100145401d732f89840051400a0deb3b4100147d674c20028b80a5a777943cf723f8f23eb190800a38003fb96764200293a5ec840052f00603eb0b410014312a6420028aac4c840051400b616eb387bf387f5e879ba21001498007fba5e8840052f59d10800a4e00c05d294c200286ac29840050c4ad10800a3ab1a21001470032e53dca1faba1e5e98400517001fdef3547eee479d8420026ea7e108009be00689d0e682002872c29840050a007498973410014b966682002933356040051566a50800a28021679ddd0fee8cfee70fd570f976420028ba54c840051558990800a280095792968200286803acb59da0800a4e97b410014bc02d8fbcd59f55d9f56108009aa9f8420026fb5e108009ae00929d61c82002872c2d040050b008998972610014b9664c2002933276040051d64e50800a38036d581a4728ab0937ec47fca8fcbd1e5dd1fb3a3f5421001374007a63551840052e0049b800bd5401cea3f323f7e47e7c8f95ecfa3a820028a800fdc766210013380126e802f667bc47b9f47bf347d626100144c007f73294840050d004aa8ef88f2bc820028eac5984005140034bc013f58047b2a7d51e7b91ee7d1eacc840051e654b0800a1a006a58012aaa7ad1e6ed1e6ac8400526001fba8fd47ab787d4b41001434007ee2e4c84005166a990800a2a00c04c028372eed1f5ed1e7d5ae6bdaf4358400526001fbad7c6ba5c41001471942c20028b2a858400515004aa801163802826b4f51eeee2f18d040051c63130800a28006a39a1682002932a6604005150075a6af747cef8bd4c410014519b904004d600349ab9981001479ab3020028e803aae01b798059e2d778d7f58d7ee8d7a544200293000fe500352abbb87d7b87fab8b9f567a5a8100142da9484004e50034a8a73410014798d6820028e803a8e008a9af1dcbfab8bfa3abbf467aa16100142d4c4c200286801a9566a10800a3c00c051ad084004e6008aacad18100147402d6600b0936f1d5ef635ee9c3f6141001331dc504004ce00344ad5a2100144c017cea7559ee45840050b5c8c0800a18ee4420026e8025165fa33cdd33ea530800a26003f35aa3020028626a884005266a8b0800a1600eb54052d72f899f7899e6f5af98a08009cc8e94100147400d2700250d7d2b5d9bb5c7510800a2a003f75a3282002932c650400525006016dd3a7a54610014358a8c2002872b88840051d004aa8d2f67d3aa7a8b81001454007e5b468840052658d10800a4ac53810014394a7020028680459301b7b809a129fb11ff2a3fe647a6e420027322dc840051600342adcc41001430017aa26bd1e5dc840052e59b90800a4cdcca1001430012b2a7b91fd732f72e840051d6e630800a38006a31772c20029726e5840052667e41001358022a5af99af72984005136e550800a2a9b941001499ee504004de005f940395ddf991f4ed1f7751e77908009bad5e420026ab5b908009ee00924d79c8200287003a167e547d67479af210014b98fa8200287001a9569790800a4ad0fa100143001d533c7aaef2e040051c667d0800a3cd79610014b99f504004d5005f96d5f8bc8fa1001459795020028a3bca08009bad79410014b8017e500efef6abb3dcbb3ebda3dee23ce721001371a9c84004d4003426ab7210014dd95e4200297803a56008a2ad2f47b1767d7c41001450007f7ae9c84005266b390800a4a00c0b962ecf8f8820028a31f2840052500351cfe88fdd11e735840051d4fa90800a5c0069dd4f8820028a34e6840052600749aef58bf5e8bd79610014bc007f7333e040051e67c4100135159f020028eb4e5840052659cb0800a4a01402ddcd57a3f57af28200297800fee647c0800a2ca8f81001455ce504004dc69ca0800a4cb3941001494028050191675e9c3ee9c3ea9c3dc9c3e5790800a2c003f559394f6bc84004d64bb90800a4ad7b2100142c0129700457700a05ed2f47d2b478ef21001474007f7b47c840052658f90800a4a00c07195f0faaf0faf68200297000fef6eac3e72a3ce7210013713dc84004de00346eb3b41001494017d3b27c840051654f90800a2a89f2100145003809ab9d1eb991ff3108009ccf9c820026b2778840051e0049cec7ba10014758f7020028e00450e47ba3c7aa3fcd41001355fd484004ee6ee90800a3a0093dd9f3420028f29ee040051c008a1af666bb334786f61001434007f7b43d8400526587b0800a4a87b4100144d9f3020028f2be6040051d00a098cef8bf1eabd79410014b8007f7be762f3aa1ff0a0800998fe28200267001a3759ca0800a4a9da2100144c01d33b23d8400516547b0800a2a88f610014519f2820028f2be5040051d47ca0800a38026c281494fb56a1e2b99f7a99ebdc840053767790800a5e006a79d5c84004d5005fbadea678af67ca56797721001495abe420028e801a9f004aeeb1667aa667d2f21001498007f2bd7908009bc0094bd72e420028b355c840051500e0dcd2a67b3267dec67e2e420026e22dc840053745790800a5e009458017eab45c840052658b90800a4a0140519df0f5ef0f9570fadc84004d66af2100135400d1b8024ef67543e52b3ef633eb7210013ddabc84004ef00342c95721001494017cab53908009a801139d9ae420028f2b5c840051d46b90800a3802694d53d0f8f4c200289b1ea84005154c7a0800a4cf1e820026f002fce4b933e5cd0800a2c94f410014954f4c200289b53d040052e00601ab3267d2a67dec6b877410014dd0de8200297801a8e004a9ae1e820026e343d0400526587a0800a4acb981001459573020028aa1e9840051300e098cef8baf78bce2a7cee8200267337a080099a0068dd7a64200289802faf57943e7543ef635e77410013dd9bd04004ef00341cbca4200272802f4d667410013313a64200289804f67667a0800a3cacf4100147519e820028e32e5840051655cb0800a2a8b961001450067e5835d171c4e1e, by decide +kernel⟩

private lemma high [Fintype V] (hv : Fintype.card V = 13) (p : Paint R B)
    {x : V} {s : Finset V} (hs : 6 ≤ s.card) (ha : ∀ y ∈ s, R x y) : False := by
  classical
  obtain ⟨z,hz,mem⟩ := pick hs
  have edges (i) := ha _ (mem i)
  have ne (i) := p.red.ne (edges i)
  let q := insert x (univ.image z)
  have size : q.card ≤ 7 := by
    unfold q
    rw [card_insert_of_notMem,card_image_of_injective _ hz,card_univ,Fintype.card_fin]
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact ne i hi.symm
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < qᶜ.card by rw [card_compl,hv]; omega)
  have xy : x ≠ y := by rintro rfl; exact mem_compl.mp hy (mem_insert_self _ _)
  have zy (i) : z i ≠ y := by
    rintro rfl
    exact mem_compl.mp hy (mem_insert_of_mem (mem_image_of_mem z (mem_univ i)))
  let v : Fin 8 → V := ![x,z 0,z 1,z 2,z 3,z 4,z 5,y]
  have inj : Function.Injective v := by
    rw [← List.nodup_ofFn]
    simp [v,List.ofFn_succ,ne,zy,xy,hz.eq_iff]
  have spoke (i : Fin 8) (h : i ≠ 0) (h' : i ≠ 7) : R (v 0) (v i) := by
    fin_cases i
    · exact (h rfl).elim
    · exact edges 0
    · exact edges 1
    · exact edges 2
    · exact edges 3
    · exact edges 4
    · exact edges 5
    · exact (h' rfl).elim
  obtain ⟨t,ht⟩ := tree
  refine visit_ok hv p inj ?_ ?_ ht
  · intro i j e
    rcases star_ok i j e with ⟨rfl,h,h'⟩|⟨rfl,h,h'⟩
    · exact spoke _ h h'
    · exact p.red.sym (spoke _ h h')
  · simp [stores,bit]

private lemma impossible [Fintype V] (hv : Fintype.card V = 13) (p : Paint R B) : False := by
  classical
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let w := univ.erase x
  have hw : w.card = 12 := by simp [w,hv]
  have split := card_filter_add_card_filter_not (s := w) (R x)
  by_cases h : 6 ≤ (w.filter (R x)).card
  · exact high hv p h (fun _ hy => (mem_filter.mp hy).2)
  apply high hv p.flip (s := w.filter (fun y => ¬ R x y)) (by omega)
  intro y hy
  obtain ⟨hyw,hn⟩ := mem_filter.mp hy
  exact p.flip.get (ne_of_mem_erase hyw).symm hn

private lemma safe_of {s : Finset (Fin 25)} {G : SimpleGraph (Fin 25)}
    (h : ¬ cycleGraph 7 ⊑ G) : Safe (fun x y : ↥s => G.Adj x.val y.val) := by
  refine ⟨fun e => e.symm, fun e h => e.ne (congrArg Subtype.val h), ?_⟩
  intro a b c d e f g nd ab bc cd de ef fg ga
  let v : Fin 7 → ↥s := ![a,b,c,d,e,f,g]
  have inj : Function.Injective v := by
    rw [← List.nodup_ofFn]
    simpa [v,List.ofFn_succ] using nd
  have next (i : Fin 7) : G.Adj (v i).val (v (i+1)).val := by
    fin_cases i <;> first | exact ab | exact bc | exact cd | exact de | exact ef | exact fg | exact ga
  apply h
  refine ⟨⟨⟨fun i => (v i).val, ?_⟩, Subtype.val_injective.comp inj⟩⟩
  intro i j hij
  have cases : ∀ i j : Fin 7, (cycleGraph 7).Adj i j → j = i+1 ∨ i = j+1 := by decide
  rcases cases i j hij with rfl|rfl
  · exact next _
  · exact (next _).symm

end CycleSeven

open CycleSeven

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H2_R1_H2_R1.H1 := by
  intro G H S hs cover
  by_contra neither
  obtain ⟨hg,hh⟩ := not_or.mp neither
  apply impossible (show Fintype.card ↥S = 13 from (Fintype.card_coe S).trans hs)
    (R := fun x y => G.Adj x.val y.val) (B := fun x y => H.Adj x.val y.val)
  exact ⟨safe_of hg,safe_of hh,
    fun {x y} h => cover _ x.property _ y.property (Subtype.val_injective.ne h)⟩
