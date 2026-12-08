import OMAStatements.S_oeis_a255517

open OMA.S_oeis_a255517 Filter SimpleGraph Sum

namespace LayerProof

structure Frame (V : Type) where
  p : V → V
  r : V
  d : V → ℕ
  dr : d r = 0
  pr : p r = r
  step : ∀ v, v ≠ r → d v = d (p v) + 1

structure Layer (V : Type) (k : ℕ) extends Frame V where
  c : V → Option (Fin k)
  cr : ∀ v, c v = none ↔ v = r

variable {V W : Type} {k m h n : ℕ}
abbrev graphOf (p : V → V) := SimpleGraph.fromRel fun v w => p v = w
abbrev Frame.g (F : Frame V) := graphOf F.p
abbrev rel {n k : ℕ} (t u : ColoredIdentityTree n k) := ∃ e : t.val.1 ≃g u.val.1, ∀ v, u.val.2 (e v) = t.val.2 v
abbrev Classes (n k : ℕ) := Quot (@rel n k)
def Matches (F : Layer V k) (H : Layer W k) (e : V ≃ W) := (∀ v, H.d (e v) = F.d v) ∧ (∀ v, H.p (e v) = e (F.p v)) ∧ ∀ v, H.c (e v) = F.c v
def Rigid (F : Layer V k) := ∀ e : V ≃ V, Matches F F e → ∀ v, e v = v
def Represents (F : Layer V k) (q : Classes n k) := ∃ t : ColoredIdentityTree n k, Quot.mk rel t = q ∧ ∃ e : F.g ≃g t.val.1, ∀ v, t.val.2 (e v) = F.c v

lemma Frame.edge_parent (F : Frame V) {v : V} (h : v ≠ F.r) : F.g.Adj v (F.p v) := by
  have hh := F.step v h
  exact ⟨fun e => by rw [← e] at hh; omega, Or.inl rfl⟩

lemma Frame.down (F : Frame V) (v : V) : ∃ w : F.g.Walk v F.r, w.length = F.d v := by
  induction hd : F.d v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : v = F.r
    · subst v; exact ⟨.nil, by simpa using F.dr.symm.trans hd⟩
    · have he := F.step v hv
      obtain ⟨w,hw⟩ := ih (F.d (F.p v)) (by omega) _ rfl
      exact ⟨.cons (F.edge_parent hv) w, by simp only [Walk.length_cons]; omega⟩

lemma Frame.edge_height (F : Frame V) {a b : V} (h : F.g.Adj a b) : F.d a ≤ F.d b + 1 := by
  obtain ⟨hab,h | h⟩ := h
  · by_cases ha : a = F.r
    · simp [ha,F.dr]
    · rw [F.step a ha, h]
  · by_cases hb : b = F.r
    · simp_all [F.pr]
    · have hh := F.step b hb; rw [h] at hh; omega

lemma Frame.walk_bound (F : Frame V) {v w : V} (p : F.g.Walk v w) : F.d v ≤ p.length + F.d w := by
  induction p with
  | nil => simp
  | cons h q ih => have := F.edge_height h; simp only [Walk.length_cons]; omega

lemma Frame.isTree [Finite V] (F : Frame V) : F.g.IsTree := by
  classical
  have hc := F.g.connected_iff_exists_forall_reachable.mpr ⟨F.r,fun v => (show F.g.Reachable v F.r from ⟨(F.down v).choose⟩).symm⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let _ := Fintype.ofFinite V
  let f : {v : V // v ≠ F.r} → F.g.edgeSet := fun v => ⟨s(v.val,F.p v),F.edge_parent v.property⟩
  have sur : Function.Surjective f := by
    rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hne,h | h⟩ := he
      · have ha : a ≠ F.r := fun h' => hne (by simpa [h',F.pr] using h)
        exact ⟨⟨a,ha⟩, Subtype.ext (by simp [f,h])⟩
      · have hb : b ≠ F.r := fun h' => hne.symm (by simpa [h',F.pr] using h)
        exact ⟨⟨b,hb⟩, Subtype.ext (by simp [f,h,Sym2.eq_swap])⟩
  have h := Nat.card_le_card_of_surjective f sur
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨F.r⟩
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype_compl] at h ⊢
  omega

lemma Frame.parent_unique (F : Frame V) {a b : V} (h : F.g.Adj a b) (hh : F.d b < F.d a) : F.p a = b := by
  obtain ⟨hn,h | h⟩ := h
  · exact h
  · by_cases hb : b = F.r
    · simp_all [F.pr]
    · have h' := F.step b hb; rw [h] at h'; omega

lemma frame_iso (F : Frame V) (H : Frame W) (e : F.g ≃g H.g) (hr : e F.r = H.r) : (∀ v, H.d (e v) = F.d v) ∧ ∀ v, H.p (e v) = e (F.p v) := by
  have le {X Y : Type} (F : Frame X) (H : Frame Y) (e : F.g ≃g H.g) (h : e F.r = H.r) (v : X) : H.d (e v) ≤ F.d v := by
    obtain ⟨q,hq⟩ := F.down v
    have j := H.walk_bound (q.map (SimpleGraph.Iso.toHom e))
    simpa [h,H.dr,hq] using j
  have hh v : H.d (e v) = F.d v := le_antisymm (le F H e hr v) (by simpa using le H F e.symm (by simp [← hr]) (e v))
  refine ⟨hh,fun v => ?_⟩
  by_cases hv : v = F.r
  · simp [hv,hr,F.pr,H.pr]
  · apply H.parent_unique (e.map_rel_iff.mpr (F.edge_parent hv))
    rw [hh,hh]; have := F.step v hv; omega

lemma exists_frame {G : SimpleGraph V} (ht : G.IsTree) (r : V) : ∃ F : Frame V, F.r = r ∧ F.g = G := by
  classical
  have step {v : V} (hv : v ≠ r) : ∃ w, G.Adj v w ∧ G.dist w r < G.dist v r := by
    obtain ⟨p,hp⟩ := ht.connected.exists_walk_length_eq_dist v r
    cases p with
    | nil => exact False.elim (hv rfl)
    | cons e p =>
      refine ⟨_,e,?_⟩
      have hle := G.dist_le p
      simp only [Walk.length_cons] at hp
      omega
  let p (v : V) := if hv : v = r then r else (step hv).choose
  have hp {v : V} (hv : v ≠ r) : G.Adj v (p v) ∧ G.dist (p v) r < G.dist v r := by simpa [p,hv] using (step hv).choose_spec
  let F : Frame V := {
    p := p, r := r, d := fun v => G.dist v r, dr := G.dist_self, pr := by simp [p]
    step := by
      intro v hv
      obtain ⟨e,hh⟩ := hp hv
      have h := ht.connected.dist_triangle (u := v) (v := p v) (w := r)
      rw [G.dist_eq_one_iff_adj.mpr e] at h; omega }
  have hle : F.g ≤ G := by
    intro a b hab
    obtain ⟨hne, h | h⟩ := hab
    · by_cases ha : a = r
      · change p a = b at h; simp_all [p]
      · exact h ▸ (hp ha).1
    · by_cases hb : b = r
      · change p b = a at h; simp_all [p]
      · exact h ▸ (hp hb).1.symm
  have hc := F.g.connected_iff_exists_forall_reachable.mpr ⟨F.r,fun v => (show F.g.Reachable v F.r from ⟨(F.down v).choose⟩).symm⟩
  exact ⟨F,rfl,le_antisymm hle ((isTree_iff_minimal_connected.mp ht).2 hc hle)⟩

lemma matchCol (F : Layer V k) (H : Layer W k) (e : F.g ≃g H.g) (col : ∀ v, H.c (e v) = F.c v) : Matches F H e.toEquiv := by
  have h := frame_iso F.toFrame H.toFrame e ((H.cr _).mp ((col _).trans ((F.cr _).mpr rfl)))
  exact ⟨h.1,h.2,col⟩

lemma rel_equiv : Equivalence (@rel n k) := by
  refine ⟨fun t => ⟨RelIso.refl _,fun _ => rfl⟩,?_,?_⟩
  · rintro a b ⟨e,h⟩; exact ⟨e.symm,fun v => by simpa using (h (e.symm v)).symm⟩
  · rintro a b c ⟨e,h⟩ ⟨f,j⟩; exact ⟨e.trans f,fun v => (j _).trans (h _)⟩

lemma compare_rep {F : Layer V k} {H : Layer W k} {q : Classes n k} (a : Represents F q) (b : Represents H q) : ∃ e, Matches F H e := by
  obtain ⟨t,ht,et,ct⟩ := a
  obtain ⟨u,hu,eu,cu⟩ := b
  obtain ⟨f,cf⟩ := Quotient.exact (s := ⟨rel,rel_equiv⟩) (ht.trans hu.symm)
  let e := (et.trans f).trans eu.symm
  refine ⟨e.toEquiv, matchCol F H e fun v => ?_⟩
  exact (cu (e v)).symm.trans (by simpa [e] using (cf _).trans (ct v))

lemma pack [Finite V] (F : Layer V k) (rig : Rigid F) (b : V ≃ Fin n) : ∃ q : Classes n k, Represents F q := by
  let G := F.g.map b.toEmbedding
  let e : F.g ≃g G := SimpleGraph.Iso.map b _
  let c := F.c ∘ b.symm
  have col v : c (e v) = F.c v := congrArg F.c (b.symm_apply_apply v)
  let t : ColoredIdentityTree n k := ⟨(G,c),(SimpleGraph.Iso.isTree_iff e).mp F.toFrame.isTree, ⟨e F.r, (col _).trans ((F.cr _).mpr rfl), by
    intro v hv; obtain ⟨u,rfl⟩ := e.surjective v; exact congrArg e ((F.cr _).mp ((col _).symm.trans hv))⟩, by
      intro f hf v
      let g : F.g ≃g F.g := (e.trans f).trans e.symm
      have hcg u : F.c (g u) = F.c u := (col _).symm.trans (by simpa [g] using (hf (e u)).trans (col _))
      have hh := rig g.toEquiv (matchCol _ _ g hcg) (e.symm v)
      simpa [g] using congrArg e hh⟩
  exact ⟨Quot.mk rel t,t,rfl,e,col⟩

lemma eq_rep {F : Layer V k} {H : Layer W k} {q q' : Classes n k} (f : Represents F q) (g : Represents H q') {e : V ≃ W} (h : Matches F H e) : q = q' := by
  obtain ⟨t,rfl,a,ha⟩ := f
  obtain ⟨u,rfl,b,hb⟩ := g
  let z : F.g ≃g H.g := {
    toEquiv := e
    map_rel_iff' := by
      intro a b
      change (e a ≠ e b ∧ (H.p (e a) = e b ∨ H.p (e b) = e a)) ↔ (a ≠ b ∧ (F.p a = b ∨ F.p b = a))
      simp [h.2.1] }
  have hc v : H.c (z v) = F.c v := h.2.2 v
  apply Quot.sound
  exact ⟨(a.symm.trans z).trans b,fun v => (hb _).trans ((hc _).trans (by simpa using (ha (a.symm v)).symm))⟩

lemma unpack (q : Classes n k) : ∃ F : Layer (Fin n) k, Rigid F ∧ Represents F q := by
  induction q using Quot.inductionOn with | h t => ?_
  obtain ⟨r,hr,hr'⟩ := t.property.2.1
  obtain ⟨B,hbr,hg⟩ := exists_frame t.property.1 r
  let F : Layer (Fin n) k := { toFrame := B, c := t.val.2, cr := fun v => by rw [hbr]; exact ⟨hr' v,fun h => h ▸ hr⟩ }
  let g : F.g ≃g t.val.1 := { toEquiv := Equiv.refl _, map_rel_iff' := by intro a b; change t.val.1.Adj a b ↔ B.g.Adj a b; rw [hg] }
  refine ⟨F,?_,t,rfl,g,fun _ => rfl⟩
  intro e hm v
  let z : t.val.1 ≃g t.val.1 := {
    toEquiv := e
    map_rel_iff' := by
      intro a b; rw [← hg]
      change (e a ≠ e b ∧ (F.p (e a) = e b ∨ F.p (e b) = e a)) ↔ (a ≠ b ∧ (F.p a = b ∨ F.p b = a))
      simp [hm.2.1] }
  exact t.property.2.2 z hm.2.2 v

lemma count_bound (n k : ℕ) : A n k * n.factorial ≤ n^n * (k+1)^n := by
  classical
  let rep (q : Classes n k) := Quot.out q
  have hrep (q : Classes n k) : Quot.mk rel (rep q) = q := Quot.out_eq q
  have hpar (q : Classes n k) : ∃ p : Fin n → Fin n, graphOf p = (rep q).val.1 := by
    obtain ⟨F,-,he⟩ := exists_frame (rep q).property.1 (rep q).property.2.1.exists.choose
    exact ⟨F.p,he⟩
  choose p hp using hpar
  let code (x : Classes n k × Equiv.Perm (Fin n)) := (fun i => x.2.symm (p x.1 (x.2 i)), fun i => (rep x.1).val.2 (x.2 i))
  have inj : Function.Injective code := by
    rintro ⟨q,e⟩ ⟨q',f⟩ h
    have he i := congrFun (congrArg Prod.fst h) i
    have hc i := congrFun (congrArg Prod.snd h) i
    let b := e.symm.trans f
    have com (i : Fin n) : b (p q i) = p q' (b i) := by simpa [code,b] using congrArg f (he (e.symm i))
    have col (i : Fin n) : (rep q').val.2 (b i) = (rep q).val.2 i := by simpa [code,b] using (hc (e.symm i)).symm
    let iso : (rep q).val.1 ≃g (rep q').val.1 := {
      toEquiv := b
      map_rel_iff' := by
        intro a z
        rw [← hp q, ← hp q']
        change (b a ≠ b z ∧ (p q' (b a) = b z ∨ p q' (b z) = b a)) ↔ (a ≠ z ∧ (p q a = z ∨ p q z = a))
        simp [← com] }
    have hq : q = q' := (hrep q).symm.trans ((Quot.sound (r := rel) ⟨iso,col⟩).trans (hrep q'))
    subst q'
    have hf := (rep q).property.2.2 iso col
    exact Prod.ext rfl (Equiv.ext fun i => by simpa [iso,b] using (hf (e i)).symm)
  have hc := Nat.card_le_card_of_injective code inj
  change Nat.card (Classes n k) * _ ≤ _
  simpa [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card,Fintype.card_perm] using hc

lemma term_bound (n k : ℕ) : (A n k : ℝ) ≤ (((k:ℝ)+1) * Real.exp 1)^n := by
  have h : (A n k : ℝ) * n.factorial ≤ (n:ℝ)^n * ((k:ℝ)+1)^n := by exact_mod_cast count_bound n k
  have hs : HasSum (fun i : ℕ => (n:ℝ)^i / i.factorial) (Real.exp n) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have hx : (n:ℝ)^n / n.factorial ≤ Real.exp n := by
    rw [← hs.tsum_eq]; exact hs.summable.le_tsum n fun i _ => by positivity
  have hr : Real.exp (n:ℝ) = Real.exp 1 ^ n := by simpa using Real.exp_nat_mul 1 n
  have hf : 0 < (n.factorial:ℝ) := by positivity
  rw [mul_pow]; apply (le_of_mul_le_mul_right _ hf)
  calc
    _ ≤ _ := h
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hf).mp (hr ▸ hx)) (show 0 ≤ ((k:ℝ)+1)^n by positivity)]

def graft [DecidableEq W] (L : Layer V k) (R : Layer W k) (tip : V) (col : Fin k) : Layer (V ⊕ W) k where
  p := Sum.elim (fun v => inl (L.p v)) (fun w => if w = R.r then inl tip else inr (R.p w))
  r := inl L.r
  d := Sum.elim L.d (fun w => L.d tip + 1 + R.d w)
  dr := L.dr
  pr := congrArg inl L.pr
  step := by
    rintro (v|w) hv
    · exact L.step v (fun h => hv (congrArg inl h))
    · by_cases hw : w = R.r
      · simp [hw,R.dr]
      · simpa [hw,Nat.add_assoc] using congrArg (fun n => L.d tip + 1 + n) (R.step w hw)
  c := Sum.elim L.c (fun w => if w = R.r then some col else R.c w)
  cr := by
    rintro (v|w)
    · simp [L.cr]
    · by_cases hw : w = R.r <;> simp [hw,R.cr]

lemma split_perm [Finite V] [Finite W] (e : Equiv.Perm (V ⊕ W)) (D D' : V ⊕ W → ℕ) (sd : ∀ a b, D (inl a) < D (inr b)) (sd' : ∀ a b, D' (inl a) < D' (inr b)) (dh : ∀ v, D' (e v) = D v) : ∃ (a : Equiv.Perm V) (b : Equiv.Perm W), e = Equiv.sumCongr a b := by
  classical
  have left (a : V) : ∃ a', e (inl a) = inl a' := by
    cases h : e (inl a) with
    | inl x => exact ⟨x,rfl⟩
    | inr x =>
      have right (b : W) : ∃ b', e (inr b) = inr b' := by
        cases h' : e (inr b) with
        | inr y => exact ⟨y,rfl⟩
        | inl y =>
          have hl := dh (inl a); have hr := dh (inr b)
          rw [h] at hl; rw [h'] at hr
          have := sd a b; have := sd' y x; omega
      choose g hg using right
      have hi : Function.Injective g := fun i j h => Sum.inr.inj (e.injective ((hg i).trans ((congrArg inr h).trans (hg j).symm)))
      obtain ⟨i,hi⟩ := (Finite.surjective_of_injective hi) x
      have hh := e.injective (h.trans ((congrArg inr hi.symm).trans (hg i).symm))
      exact nomatch hh
  choose a ha using left
  have hai : Function.Injective a := fun i j h => Sum.inl.inj (e.injective ((ha i).trans ((congrArg inl h).trans (ha j).symm)))
  have has := Finite.surjective_of_injective hai
  have right (b : W) : ∃ b', e (inr b) = inr b' := by
    cases h : e (inr b) with
    | inr y => exact ⟨y,rfl⟩
    | inl x =>
      obtain ⟨i,hi⟩ := has x
      have hh := e.injective (h.trans ((congrArg inl hi.symm).trans (ha i).symm))
      exact nomatch hh
  choose b hb using right
  have hbi : Function.Injective b := fun i j h => Sum.inr.inj (e.injective ((hb i).trans ((congrArg inr h).trans (hb j).symm)))
  exact ⟨Equiv.ofBijective a ⟨hai,has⟩,Equiv.ofBijective b ⟨hbi,Finite.surjective_of_injective hbi⟩,Equiv.ext (fun x => by cases x with | inl i => exact ha i | inr i => exact hb i)⟩

lemma split_graft [Finite V] [Finite W] [DecidableEq W] {L L' : Layer V k} {R R' : Layer W k} {t t' : V} {c c' : Fin k} (h : ∀ i, L.d i ≤ L.d t) (h' : ∀ i, L'.d i ≤ L'.d t') (e : Equiv.Perm (V ⊕ W)) (he : Matches (graft L R t c) (graft L' R' t' c') e) : ∃ a b, e = Equiv.sumCongr a b ∧ Matches L L' a ∧ Matches R R' b := by
  obtain ⟨hd,hp,hc⟩ := he
  have sd (i : V) (j : W) : (graft L R t c).d (inl i) < (graft L R t c).d (inr j) := by change L.d i < L.d t + 1 + R.d j; have := h i; omega
  have sd' (i : V) (j : W) : (graft L' R' t' c').d (inl i) < (graft L' R' t' c').d (inr j) := by change L'.d i < L'.d t' + 1 + R'.d j; have := h' i; omega
  obtain ⟨a,b,rfl⟩ := split_perm e _ _ sd sd' hd
  have br : b R.r = R'.r := by by_contra hn; simpa [graft,hn] using hp (inr R.r)
  have dt : L'.d t' = L.d t := by simpa [graft,br,R'.dr,R.dr] using hd (inr R.r)
  refine ⟨a,b,rfl,⟨fun i => hd (inl i),fun i => Sum.inl.inj (hp (inl i)),fun i => hc (inl i)⟩,fun i => ?_, fun i => ?_, fun i => ?_⟩
  · simpa [graft,dt] using hd (inr i)
  · by_cases hi : i = R.r
    · simp [hi,br,R.pr,R'.pr]
    · have hbi : b i ≠ R'.r := fun eq => hi (b.injective (eq.trans br.symm))
      simpa [graft,hi,hbi] using hp (inr i)
  · by_cases hi : i = R.r
    · simp [hi,br,(R.cr _).mpr rfl,(R'.cr _).mpr rfl]
    · have hbi : b i ≠ R'.r := fun eq => hi (b.injective (eq.trans br.symm))
      simpa [graft,hi,hbi] using hc (inr i)

lemma mulA (hk : 0 < k) (m n : ℕ) : A m k * A n k ≤ A (m+n) k := by
  classical
  choose F rig rep using fun x : Classes m k => unpack x
  choose G rig' rep' using fun x : Classes n k => unpack x
  have tips (x : Classes m k) : ∃ v, ∀ i, (F x).d i ≤ (F x).d v := by
    obtain ⟨v,-,hv⟩ := Finset.exists_max_image Finset.univ (F x).d ⟨(F x).r,Finset.mem_univ _⟩
    exact ⟨v,fun i => hv i (Finset.mem_univ _)⟩
  choose t ht using tips
  let c : Fin k := ⟨0,hk⟩
  let B (x : Classes m k × Classes n k) := graft (F x.1) (G x.2) (t x.1) c
  have rb (x : Classes m k × Classes n k) : Rigid (B x) := by
    intro e he v
    obtain ⟨a,b,rfl,ha,hb⟩ := split_graft (ht _) (ht _) e he
    cases v with
    | inl i => exact congrArg inl (rig _ a ha i)
    | inr j => exact congrArg inr (rig' _ b hb j)
  choose q hq using fun x => pack (B x) (rb x) finSumFinEquiv
  have inj : Function.Injective q := by
    intro x y hy
    obtain ⟨e,he⟩ := compare_rep (hy ▸ hq x) (hq y)
    obtain ⟨a,b,-,ha,hb⟩ := split_graft (ht _) (ht _) e he
    exact Prod.ext (eq_rep (rep _) (rep _) ha) (eq_rep (rep' _) (rep' _) hb)
  simpa [A,Nat.card_prod,Classes,rel] using Nat.card_le_card_of_injective q inj

abbrev Palette (k m : ℕ) := {s : Finset (Fin k) // s.card = m}
abbrev Cloud (h k m : ℕ) := (Fin (h+1) → Palette k m) × (Fin h → Fin m → Fin m)
abbrev Vert (h m : ℕ) := Option (Fin (h+1) × Fin m)

structure Built (X : Cloud h k m) (F : Layer (Vert h m) k) : Prop where
  root : F.r = none
  depth : ∀ i j, F.d (some (i,j)) = (i : ℕ) + 1
  color : ∀ i j, F.c (some (i,j)) = some (((X.1 i).val.orderEmbOfFin (X.1 i).property) j)
  parent : ∀ i j, F.p (some (Fin.succ i,j)) = some (i.castSucc,X.2 i j)

lemma cloud_frame (X : Cloud h k m) : ∃ F : Layer (Vert h m) k, Built X F := by
  classical
  let p : Vert h m → Vert h m
    | none => none
    | some (i,j) => Fin.cases none (fun i => some (i.castSucc,X.2 i j)) i
  let d : Vert h m → ℕ
    | none => 0
    | some (i,_) => i.val + 1
  let c : Vert h m → Option (Fin k)
    | none => none
    | some (i,j) => some ((X.1 i).val.orderEmbOfFin (X.1 i).property j)
  let F : Layer (Vert h m) k := {
    p := p, r := none, d := d, dr := rfl, pr := rfl
    step := by
      rintro (_ | ⟨i,j⟩) hv
      · exact False.elim (hv rfl)
      · cases i using Fin.cases <;> simp [p,d]
    c := c
    cr := by rintro (_ | ⟨i,j⟩) <;> simp [c] }
  exact ⟨F, rfl, fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

lemma decode_cloud {X Y : Cloud h k m} {F G : Layer (Vert h m) k} (f : Built X F) (g : Built Y G) (e : Equiv.Perm (Vert h m)) (he : Matches F G e) : X = Y ∧ ∀ v, e v = v := by
  obtain ⟨hd,hp,hc⟩ := he
  have er : e none = none := ((G.cr _).mp ((hc _).trans ((F.cr _).mpr f.root.symm))).trans g.root
  have stay i j : ∃ j', e (some (i,j)) = some (i,j') := by
    have ht := hd (some (i,j))
    cases hh : e (some (i,j)) with
    | none => exact (Option.some_ne_none _ (e.injective (hh.trans er.symm))).elim
    | some y =>
      rw [hh,g.depth,f.depth] at ht
      have eq : y.1 = i := Fin.ext (by omega)
      exact ⟨y.2, by cases y; simp_all⟩
  have eq1 : X.1 = Y.1 := by
    funext i
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le _ (by rw [(X.1 i).property,(Y.1 i).property])
    intro c hmem
    have hr : c ∈ Set.range ((X.1 i).val.orderEmbOfFin (X.1 i).property) := by simpa using hmem
    obtain ⟨j,rfl⟩ := hr
    obtain ⟨j',hh⟩ := stay i j
    have ht := hc (some (i,j))
    rw [hh,g.color,f.color] at ht
    rw [← Option.some.inj ht]
    exact Finset.orderEmbOfFin_mem _ _ _
  have eid (v : Vert h m) : e v = v := by
    cases v with
    | none => exact er
    | some y =>
      obtain ⟨i,j⟩ := y
      obtain ⟨j',hh⟩ := stay i j
      have ht := hc (some (i,j))
      rw [hh,g.color,f.color,eq1] at ht
      rw [hh, ((Y.1 i).val.orderEmbOfFin (Y.1 i).property).injective (Option.some.inj ht)]
  refine ⟨Prod.ext eq1 ?_,eid⟩
  funext i j
  have ht := hp (some (i.succ,j))
  rw [eid, g.parent, eid, f.parent] at ht
  exact congrArg Prod.snd (Option.some.inj ht.symm)

lemma cloud_bound (h k m : ℕ) : k.choose m ^ (h+1) * (m^m)^h ≤ A ((h+1)*m+1) k := by
  classical
  choose F f using fun X : Cloud h k m => cloud_frame X
  have r (X : Cloud h k m) : Rigid (F X) := fun e he => (decode_cloud (f X) (f X) e he).2
  let b : Vert h m ≃ Fin ((h+1)*m+1) := Fintype.equivFinOfCardEq (by simp [Vert,Fintype.card_prod])
  choose q hq using fun X => pack (F X) (r X) b
  have inj : Function.Injective q := fun x y he => by
    obtain ⟨e,h⟩ := compare_rep (he ▸ hq x) (hq y)
    exact (decode_cloud (f x) (f y) e h).1
  have ht := Nat.card_le_card_of_injective q inj
  change _ ≤ Nat.card (Classes _ k)
  have hcard : Nat.card (Palette k m) = k.choose m := by simp [Palette,Nat.card_eq_fintype_card,Fintype.card_finset_len]
  simpa [Cloud,Nat.card_prod,Nat.card_fun,hcard] using ht

open Real

lemma zero_tree (k : ℕ) : A 0 k = 0 := by
  have : IsEmpty (ColoredIdentityTree 0 k) := ⟨fun t => Fin.elim0 (t.property.2.1.exists.choose)⟩
  unfold A; exact Nat.card_of_isEmpty

lemma one_tree_pos (k : ℕ) : 0 < A 1 k := by
  let t : ColoredIdentityTree 1 k := ⟨(⊥, fun _ => none), SimpleGraph.IsTree.of_subsingleton, ⟨0,rfl,fun _ _ => Subsingleton.elim ..⟩,fun _ _ _ => Subsingleton.elim ..⟩
  unfold A
  apply Nat.card_pos_iff.mpr
  exact ⟨⟨Quot.mk _ t⟩,inferInstance⟩

lemma no_colors (n : ℕ) (hn : 2 ≤ n) : A n 0 = 0 := by
  have : IsEmpty (ColoredIdentityTree n 0) := ⟨by
    intro t
    obtain ⟨r, hr, h⟩ := t.property.2.1
    have hv (v : Fin n) : t.val.2 v = none := by cases h' : t.val.2 v with | none => rfl | some x => exact Fin.elim0 x
    have h0 := h (⟨0, by omega⟩ : Fin n) (hv _)
    have h1 := h (⟨1, by omega⟩ : Fin n) (hv _)
    exact Nat.zero_ne_one (congrArg Fin.val (h0.trans h1.symm))⟩
  unfold A; exact Nat.card_of_isEmpty

lemma no_colors_limit : Tendsto (fun n : ℕ => Real.rpow (A n 0 : ℝ) (1 / (n : ℝ))) atTop (nhds 0) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  simp [no_colors n hn, Real.zero_rpow (inv_ne_zero hp.ne')]

lemma growth (hk : 0 < k) : ∃ s : ℝ, Tendsto (fun n : ℕ => Real.rpow (A n k : ℝ) (1/(n:ℝ))) atTop (nhds (exp s)) ∧ (∀ n : ℕ, 0 < n → log (A n k : ℝ) ≤ n*s) ∧ s ≤ log ((k:ℝ)+1)+1 := by
  have posA (n : ℕ) (hn : 0 < n) : 0 < A n k := by
    induction n,hn using Nat.le_induction with
    | base => exact one_tree_pos k
    | succ n hn ih => exact lt_of_lt_of_le (Nat.mul_pos ih (one_tree_pos k)) (mulA hk n 1)
  let u (n : ℕ) := -log (A n k : ℝ)
  have hsub : Subadditive u := by
    intro m n
    rcases eq_or_ne m 0 with rfl|hm
    · simp [u,zero_tree]
    rcases eq_or_ne n 0 with rfl|hn
    · simp [u,zero_tree]
    have h1 : 0 < (A m k : ℝ) := by exact_mod_cast posA m (Nat.pos_of_ne_zero hm)
    have h2 : 0 < (A n k : ℝ) := by exact_mod_cast posA n (Nat.pos_of_ne_zero hn)
    have ht := Real.log_le_log (mul_pos h1 h2) (show (A m k : ℝ) * A n k ≤ A (m+n) k by exact_mod_cast mulA hk m n)
    simpa [u,Real.log_mul h1.ne' h2.ne',neg_add_rev,add_comm] using neg_le_neg ht
  let C := log ((k:ℝ)+1)+1
  have hC : 0 ≤ C := by dsimp [C]; have := Real.log_nonneg (show 1 ≤ (k:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) k]); linarith
  have bd (n : ℕ) : -C ≤ u n / n := by
    rcases eq_or_ne n 0 with rfl|hn
    · simpa using hC
    have hpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply (le_div_iff₀ hpos).mpr
    have ht := Real.log_le_log (show 0 < (A n k : ℝ) by exact_mod_cast posA n (Nat.pos_of_ne_zero hn)) (term_bound n k)
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_exp] at ht
    dsimp [C,u]; linarith
  have bdd : BddBelow (Set.range fun n : ℕ => u n / (n:ℝ)) := ⟨-C,by rintro _ ⟨n,rfl⟩; exact bd n⟩
  have ht := hsub.tendsto_lim bdd
  refine ⟨-hsub.lim,?_,?_,?_⟩
  · apply (Real.continuous_exp.continuousAt.tendsto.comp ht.neg).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change exp (-(u n / n)) = (A n k : ℝ) ^ (1/(n:ℝ))
    rw [Real.rpow_def_of_pos (by exact_mod_cast posA n hn)]; dsimp [u]; congr 1; ring
  · intro n hn; have hh := hsub.lim_le_div bdd hn.ne'
    have := (le_div_iff₀ (show 0 < (n:ℝ) by exact_mod_cast hn)).mp hh
    dsimp [u] at this; linarith
  · have hh := ge_of_tendsto' ht bd; linarith

lemma factorial_limit : Tendsto (fun n : ℕ => Real.log n - Real.log n.factorial / n) atTop (nhds 1) := by
  let f (n : ℕ) := (n:ℝ)*log n - log n.factorial
  have t := (Real.tendsto_one_add_div_pow_exp 1).log (Real.exp_pos _).ne'
  rw [Real.log_exp] at t
  have t' : Tendsto (fun n => f (n+1)-f n) atTop (nhds 1) := by
    apply t.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [Real.log_pow, show 1+1/(n:ℝ) = ((n:ℝ)+1)/n by field_simp,Real.log_div (by positivity) hp.ne']
    simp only [f,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [Real.log_mul (by positivity) (by positivity)]; ring
  apply t'.cesaro.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Finset.sum_range_sub]; simp [f]; field_simp

lemma cloud_slope {s : ℝ} (hm : 0 < m) (hmk : m ≤ k) (bound : ∀ n : ℕ, 0 < n → log (A n k : ℝ) ≤ n*s) : log (k.choose m : ℝ) + (m:ℝ)*log m ≤ m*s := by
  have hc : 0 < (k.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmk
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hh (h : ℕ) := (Real.log_le_log (by positivity : 0 < (k.choose m:ℝ)^(h+1)*((m:ℝ)^m)^h) (show (k.choose m:ℝ)^(h+1)*((m:ℝ)^m)^h ≤ (A ((h+1)*m+1) k : ℝ) by exact_mod_cast cloud_bound h k m)).trans (bound _ (by omega))
  by_contra! he
  let d := log (k.choose m : ℝ) + m*log m - m*s
  have hd : 0 < d := sub_pos.mpr he
  obtain ⟨h, hlt⟩ := exists_nat_gt (((m+1:ℝ)*s-log (k.choose m : ℝ))/d)
  have hle := hh h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at hle
  push_cast at hle
  have hgt := (div_lt_iff₀ hd).mp hlt
  dsimp [d] at hgt; linarith

lemma lower_log {s : ℝ} (hm : 0 < m) (hmk : m < k) (slope : log (k.choose m : ℝ) + (m:ℝ)*log m ≤ m*s) : log m - log m.factorial/m + log (1-(m:ℝ)/k) ≤ s-log k := by
  have hc : 0 < (k.choose m:ℝ) := by exact_mod_cast Nat.choose_pos hmk.le
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hlt : (m:ℝ) < k := by exact_mod_cast hmk
  have hk : 0 < (k:ℝ) := hp.trans hlt
  have hn : (k-m)^m ≤ m.factorial*k.choose m := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (by omega : k-m ≤ k+1-m) m).trans (Nat.pow_sub_le_descFactorial _ _)
  have hnr : ((k:ℝ)-m)^m ≤ m.factorial*(k.choose m:ℝ) := by rw [← Nat.cast_sub hmk.le]; exact_mod_cast hn
  have hh := Real.log_le_log (pow_pos (sub_pos.mpr hlt) _) hnr
  rw [Real.log_pow,Real.log_mul (by positivity) hc.ne'] at hh
  rw [show 1-(m:ℝ)/k = ((k:ℝ)-m)/k by field_simp,Real.log_div (sub_pos.mpr hlt).ne' hk.ne']
  apply (le_of_mul_le_mul_left _ hp); field_simp; nlinarith

lemma outer (s : ℕ → ℝ) (hu : ∀ k : ℕ, 0 < k → s k ≤ log ((k:ℝ)+1)+1) (hl : ∀ m k : ℕ, 0 < m → m < k → log m - log m.factorial/m + log (1-(m:ℝ)/k) ≤ s k-log k) : Tendsto (fun k : ℕ => exp (s k) / (k*exp 1)) atTop (nhds 1) := by
  have ht : Tendsto (fun k : ℕ => s k - log k) atTop (nhds 1) := by
    apply tendsto_order.mpr; constructor
    · intro a ha
      obtain ⟨m, hm, ham⟩ := ((eventually_gt_atTop 0).and (factorial_limit.eventually (lt_mem_nhds ha))).exists
      have t := ((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (m:ℝ))).log (by norm_num)
      have t' := t.const_add (log m - log m.factorial/m)
      simp only [sub_zero,log_one,add_zero] at t'
      filter_upwards [eventually_gt_atTop m,t'.eventually (lt_mem_nhds ham)] with k hk hk'
      exact hk'.trans_le (hl m k hm hk)
    · intro b hb
      have t := ((tendsto_const_nhds (x := (1:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))).log (by norm_num)
      have t' := t.add_const 1
      simp only [add_zero,log_one,zero_add] at t'
      filter_upwards [eventually_gt_atTop 0,t'.eventually (gt_mem_nhds hb)] with k hk hk'
      have hp : 0 < (k:ℝ) := by exact_mod_cast hk
      change log (1+1/(k:ℝ))+1 < b at hk'
      rw [show 1+1/(k:ℝ) = ((k:ℝ)+1)/k by field_simp,log_div (by positivity) hp.ne'] at hk'
      linarith [hu k hk]
  have t := (Real.continuous_exp.continuousAt.tendsto.comp ht).div_const (Real.exp 1)
  rw [div_self (exp_pos _).ne'] at t
  apply t.congr'; filter_upwards [eventually_gt_atTop 0] with k hk
  change exp (s k - log k) / _ = _
  rw [exp_sub,exp_log (by exact_mod_cast hk : (0:ℝ) < k)]; ring

end LayerProof

open LayerProof Real

theorem OMA.solution : type_of% @OMA.S_oeis_a255517.main := by
  have allk (k : ℕ) : ∃ s : ℝ, 0 < k → Tendsto (fun n : ℕ => Real.rpow (A n k : ℝ) (1/(n:ℝ))) atTop (nhds (exp s)) ∧ (∀ n : ℕ, 0 < n → log (A n k : ℝ) ≤ n*s) ∧ s ≤ log ((k:ℝ)+1)+1 := by
    by_cases hk : 0 < k
    · obtain ⟨s,hs⟩ := growth hk; exact ⟨s,fun _ => hs⟩
    · exact ⟨0,fun h => (hk h).elim⟩
  choose s hs using allk
  refine ⟨fun k => if k = 0 then 0 else exp (s k), ?_, ?_⟩
  · intro k
    by_cases hk : k = 0
    · subst k; exact no_colors_limit
    · simpa only [if_neg hk] using (hs k (Nat.pos_of_ne_zero hk)).1
  · have ht := outer s (fun k hk => (hs k hk).2.2) (fun m k hm hk => lower_log hm hk (cloud_slope hm hk.le (hs k (hm.trans hk)).2.1))
    apply ht.congr'; filter_upwards [eventually_gt_atTop 0] with k hk
    simp [hk.ne']